module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "Maclaurin Integration: A
   Weapon Against Infamous Integrals", arXiv:2201.12717 (v1), https://arxiv.org/abs/2201.12717.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maclaurin Integration Kernel and Series Foundations

This module defines the infinite-series integration kernels and series terms for Maclaurin
Integration and establishes their foundational convergence, differentiation, integral, and
asymptotic properties on `(0, 2)`.

## Main declarations

* `Papers.arxiv_2201_12717.maclaurinKernel`: the iterated series kernel
  `S_u(x) = ∑' n : ℕ, (1 - x) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), (n + v)`.
* `Papers.arxiv_2201_12717.maclaurinKernelTrunc`: the truncated finite kernel `S_{u, K}(x)`.
* `Papers.arxiv_2201_12717.maclaurinTerm` and `Papers.arxiv_2201_12717.maclaurinSeries`:
  the `u`-th term `-(d^u/dx^u (x f(x)) * S_u(x))` and its infinite sum.
* `Papers.arxiv_2201_12717.one_div_eq_tsum_one_sub_pow`,
  `Papers.arxiv_2201_12717.one_eq_mul_tsum_one_sub_pow`, and
  `Papers.arxiv_2201_12717.eq_mul_tsum_one_sub_pow`: shifted geometric series identities
  on `(0, 2)`.
* `Papers.arxiv_2201_12717.hasDerivAt_neg_maclaurinKernel_zero` and
  `Papers.arxiv_2201_12717.hasDerivAt_neg_maclaurinKernel_succ`: recursive antiderivative
  identities `d/dx (-S_0(x)) = 1 / x` and `d/dx (-S_{u+1}(x)) = S_u(x)` on `(0, 2)`.
* `Papers.arxiv_2201_12717.maclaurinKernel_eq_integral`: integral representation
  `S_u(x) = (u ! : ℝ)⁻¹ * ∫ t in 0..(1 - x), t ^ u / (x + t)`.
* `Papers.arxiv_2201_12717.telescoping_ratio_prod` and
  `Papers.arxiv_2201_12717.tendsto_maclaurinKernel_zero`: telescoping ratio identity and
  vanishing of `S_{N+1}(x)` as `N → ∞` on `(0, 2)`.

## Source correspondence

* `main.tex` (arXiv:2201.12717v1):
  * Section 1.1, Eq. (1.1.1) and Eq. (1.1.2) (`\label{maclaurinfx}`).
  * Section 1.2, iterated antiderivatives of `∑_{n=0}^∞ (1 - x)^n`.
  * Section 1.3, Eq. (1.3.1) (`\label{1.3.1}`) and Eq. (1.3.2) (`\label{1.3.2}`).
-/

public section

open Filter Set Topology
open scoped Nat

namespace Papers.arxiv_2201_12717

/-- The `u`-th iterated series kernel `S_u(x) = ∑_{n=0}^∞ (1 - x)^{n+u+1} / ∏_{v=1}^{u+1} (n + v)`
used in Maclaurin Integration. -/
@[expose] noncomputable def maclaurinKernel (u : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 - x) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ)

/-- The finite truncation `∑_{n=0}^K (1 - x)^{n+u+1} / ∏_{v=1}^{u+1} (n + v)` of
`maclaurinKernel u x`. -/
@[expose] noncomputable def maclaurinKernelTrunc (u K : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (K + 1),
    (1 - x) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ)

/-- The `u`-th term `-(d^u/dx^u (x f(x)) * S_u(x))` of the Maclaurin Integration series. -/
@[expose] noncomputable def maclaurinTerm (f : ℝ → ℝ) (u : ℕ) (x : ℝ) : ℝ :=
  -(iteratedDeriv u (fun t : ℝ ↦ t * f t) x * maclaurinKernel u x)

/-- The formal Maclaurin Integration series `-∑_{u=0}^∞ d^u/dx^u (x f(x)) S_u(x)`. -/
@[expose] noncomputable def maclaurinSeries (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' u : ℕ, maclaurinTerm f u x

lemma maclaurinKernel_def (u : ℕ) (x : ℝ) :
    maclaurinKernel u x =
      ∑' n : ℕ, (1 - x) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ) :=
  rfl

lemma maclaurinKernelTrunc_def (u K : ℕ) (x : ℝ) :
    maclaurinKernelTrunc u K x =
      ∑ n ∈ Finset.range (K + 1),
        (1 - x) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ) :=
  rfl

lemma maclaurinTerm_def (f : ℝ → ℝ) (u : ℕ) (x : ℝ) :
    maclaurinTerm f u x = -(iteratedDeriv u (fun t : ℝ ↦ t * f t) x * maclaurinKernel u x) :=
  rfl

lemma maclaurinSeries_def (f : ℝ → ℝ) (x : ℝ) :
    maclaurinSeries f x = ∑' u : ℕ, maclaurinTerm f u x :=
  rfl

/-- Helper bound: `|1 - x| < 1` whenever `x ∈ (0, 2)`. -/
lemma abs_one_sub_lt_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) : |1 - x| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

/-- Standard Maclaurin series `(1 - x)⁻¹ = ∑' n, x ^ n` on `(-1, 1)` (Eq. 1.1.1). -/
theorem hasSum_geometric_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ :=
  hasSum_geometric_of_abs_lt_one (abs_lt.mpr hx)

/-- Shifted geometric series `x⁻¹ = ∑' n, (1 - x) ^ n` on `(0, 2)`. -/
theorem hasSum_one_div_eq_one_sub_pow {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasSum (fun n : ℕ ↦ (1 - x) ^ n) x⁻¹ := by
  have h := hasSum_geometric_of_abs_lt_one (abs_one_sub_lt_one hx)
  rwa [sub_sub_cancel] at h

/-- Shifted geometric series in `tsum` form on `(0, 2)`. -/
theorem one_div_eq_tsum_one_sub_pow {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    x⁻¹ = ∑' n : ℕ, (1 - x) ^ n :=
  (hasSum_one_div_eq_one_sub_pow hx).tsum_eq.symm

/-- Identity `1 = x * ∑' n, (1 - x) ^ n` on `(0, 2)`. -/
theorem one_eq_mul_tsum_one_sub_pow {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    (1 : ℝ) = x * ∑' n : ℕ, (1 - x) ^ n := by
  rw [← one_div_eq_tsum_one_sub_pow hx, mul_inv_cancel₀ hx.1.ne']

/-- Integrand series decomposition `f(x) = x * f(x) * ∑' n, (1 - x) ^ n` on `(0, 2)`
(Eq. 1.1.2). -/
theorem eq_mul_tsum_one_sub_pow (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    f x = x * f x * ∑' n : ℕ, (1 - x) ^ n := by
  calc
    f x = 1 * f x := (one_mul _).symm
    _ = (x * ∑' n : ℕ, (1 - x) ^ n) * f x := by rw [← one_eq_mul_tsum_one_sub_pow hx]
    _ = x * f x * ∑' n : ℕ, (1 - x) ^ n := by ring

/-- Rising product `∏_{v=1}^{u+1} (n + v)` in `ℕ` is positive. -/
lemma risingProd_pos (n u : ℕ) :
    0 < ∏ v ∈ Finset.Icc 1 (u + 1), (n + v) := by
  refine Finset.prod_pos fun v hv ↦ ?_
  have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
  omega

/-- Rising product `∏_{v=1}^{u+1} (n + v)` is at least `(u + 1)!`. -/
lemma factorial_le_risingProd (n u : ℕ) :
    (u + 1)! ≤ ∏ v ∈ Finset.Icc 1 (u + 1), (n + v) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega)]
    calc
      (u + 2) * (u + 1)! ≤ (n + (u + 2)) * ∏ v ∈ Finset.Icc 1 (u + 1), (n + v) :=
        Nat.mul_le_mul (by omega) ih
      _ = (∏ v ∈ Finset.Icc 1 (u + 1), (n + v)) * (n + (u + 2)) := Nat.mul_comm _ _

/-- Recurrence for the rising product when incrementing `u`. -/
lemma risingProd_succ_u (n u : ℕ) :
    (∏ v ∈ Finset.Icc 1 (u + 2), ((n + v : ℕ) : ℝ)) =
      (∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ)) * ((n + u + 2 : ℕ) : ℝ) := by
  rw [Finset.prod_Icc_succ_top (by omega)]
  have h : n + (u + 1 + 1) = n + u + 2 := by omega
  rw [h]

/-- Norm-summability of the `u`-th Maclaurin kernel series for `x ∈ (0, 2)`. -/
theorem summable_norm_maclaurinKernelTerm (u : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    Summable fun n : ℕ ↦
      ‖(1 - x) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ)‖ := by
  have hr : |1 - x| < 1 := abs_one_sub_lt_one hx
  have hgeom : Summable fun n : ℕ ↦ |1 - x| ^ n := summable_geometric_of_lt_one (abs_nonneg _) hr
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  have hprod_ge_one : (1 : ℝ) ≤ ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (risingProd_pos n u)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hprod_ge_one), abs_pow]
  calc
    |1 - x| ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ) ≤
        |1 - x| ^ (n + u + 1) / 1 := by gcongr
    _ = |1 - x| ^ n * |1 - x| ^ (u + 1) := by rw [div_one, add_assoc, pow_add]
    _ ≤ |1 - x| ^ n * 1 := by
        gcongr
        exact pow_le_one₀ (abs_nonneg _) hr.le
    _ = |1 - x| ^ n := mul_one _

/-- Summability of the `u`-th Maclaurin kernel series for `x ∈ (0, 2)`. -/
theorem summable_maclaurinKernelTerm (u : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    Summable fun n : ℕ ↦
      (1 - x) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ) :=
  (summable_norm_maclaurinKernelTerm u hx).of_norm

/-- At `x = 1`, every Maclaurin kernel `S_u(1)` vanishes. -/
@[simp]
theorem maclaurinKernel_one (u : ℕ) : maclaurinKernel u 1 = 0 := by
  simp [maclaurinKernel]

/-- Convergence of the truncated kernel `maclaurinKernelTrunc u K x` to `maclaurinKernel u x`
as `K → ∞`. -/
theorem tendsto_maclaurinKernelTrunc (u : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    Tendsto (fun K : ℕ ↦ maclaurinKernelTrunc u K x) atTop (𝓝 (maclaurinKernel u x)) := by
  have hsum := (summable_maclaurinKernelTerm u hx).hasSum.tendsto_sum_nat
  refine hsum.comp (tendsto_add_atTop_nat 1) |>.congr fun K ↦ ?_
  simp [maclaurinKernelTrunc]

/-- Uniform derivative bound on a sub-ball around `1` used for term-by-term differentiation of
`maclaurinKernel`. -/
private lemma hasDerivAt_neg_maclaurinKernel_aux (u : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun y : ℝ ↦ -maclaurinKernel u y)
      (∑' n : ℕ, (1 - x) ^ (n + u) /
        ∏ v ∈ Finset.Icc 1 u, ((n + v : ℕ) : ℝ)) x := by
  let g : ℕ → ℝ → ℝ := fun n y ↦
    -((1 - y) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ))
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    (1 - y) ^ (n + u) / ∏ v ∈ Finset.Icc 1 u, ((n + v : ℕ) : ℝ)
  let r : ℝ := (|1 - x| + 1) / 2
  have hr_abs : |1 - x| < 1 := abs_one_sub_lt_one hx
  have hr0 : 0 ≤ r := by
    have : 0 ≤ |1 - x| := abs_nonneg _
    dsimp [r]
    linarith
  have hr1 : r < 1 := by
    dsimp [r]
    linarith
  have hx_ball : x ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    dsimp [r]
    linarith
  have hg_deriv : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (1 : ℝ) r → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun z : ℝ ↦ (1 - z) ^ (n + u + 1))
        (((n + u + 1 : ℕ) : ℝ) * (1 - y) ^ (n + u) * (-1)) y := by
      convert h1.pow (n + u + 1) using 1
      simp
    have h3 : HasDerivAt (g n)
        (-(((n + u + 1 : ℕ) : ℝ) * (1 - y) ^ (n + u) * (-1) /
          ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ))) y :=
      (h2.div_const _).neg
    refine h3.congr_deriv ?_
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hu1 : ((n + (u + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have h1_eq : ((n + u + 1 : ℕ) : ℝ) = ((n + (u + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h1_eq]
    dsimp [g']
    field_simp [hu1]
  have hg'_bound : ∀ (n : ℕ) (y : ℝ), y ∈ Metric.ball (1 : ℝ) r → ‖g' n y‖ ≤ r ^ n := by
    intro n y hy
    have hyr : |1 - y| < r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hy
      exact hy
    have hprod_ge_one : (1 : ℝ) ≤ ∏ v ∈ Finset.Icc 1 u, ((n + v : ℕ) : ℝ) := by
      have hpos : 0 < ∏ v ∈ Finset.Icc 1 u, (n + v) := by
        refine Finset.prod_pos fun v hv ↦ ?_
        have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
        omega
      exact_mod_cast Nat.succ_le_of_lt hpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hprod_ge_one), abs_pow]
    calc
      |1 - y| ^ (n + u) / ∏ v ∈ Finset.Icc 1 u, ((n + v : ℕ) : ℝ) ≤
          |1 - y| ^ (n + u) / 1 := by gcongr
      _ = |1 - y| ^ n * |1 - y| ^ u := by rw [div_one, pow_add]
      _ ≤ r ^ n * 1 := by
          have hp1 : |1 - y| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg _) hyr.le n
          have hp2 : |1 - y| ^ u ≤ 1 := pow_le_one₀ (abs_nonneg _) (le_trans hyr.le hr1.le)
          exact mul_le_mul hp1 hp2 (pow_nonneg (abs_nonneg _) u) (pow_nonneg hr0 n)
      _ = r ^ n := mul_one _
  have h1_ball : (1 : ℝ) ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, dist_self]
    have : 0 ≤ |1 - x| := abs_nonneg _
    dsimp [r]
    linarith
  have hg0 : Summable fun n : ℕ ↦ g n 1 := by
    simp [g]
  have htsum := hasDerivAt_tsum_of_isPreconnected (summable_geometric_of_lt_one hr0 hr1)
    Metric.isOpen_ball (convex_ball (1 : ℝ) r).isPreconnected
    hg_deriv hg'_bound h1_ball hg0 hx_ball
  refine htsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [g, maclaurinKernel, tsum_neg]

/-- Derivative of `-S_0(x)` is `x⁻¹` on `(0, 2)`. -/
theorem hasDerivAt_neg_maclaurinKernel_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun y : ℝ ↦ -maclaurinKernel 0 y) x⁻¹ x := by
  have h := hasDerivAt_neg_maclaurinKernel_aux 0 hx
  refine h.congr_deriv ?_
  simp only [add_zero, Finset.Icc_eq_empty (by omega : ¬1 ≤ 0), Finset.prod_empty, div_one]
  exact (one_div_eq_tsum_one_sub_pow hx).symm

/-- Recursive antiderivative property: `d/dx (-S_{u+1}(x)) = S_u(x)` on `(0, 2)`. -/
theorem hasDerivAt_neg_maclaurinKernel_succ (u : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun y : ℝ ↦ -maclaurinKernel (u + 1) y) (maclaurinKernel u x) x := by
  have h := hasDerivAt_neg_maclaurinKernel_aux (u + 1) hx
  refine h.congr_deriv ?_
  rfl

/-- Closed form of the `0`-th kernel `S_0(x) = -log x` on `(0, 2)`. -/
theorem maclaurinKernel_zero_eq_neg_log {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    maclaurinKernel 0 x = -Real.log x := by
  have hsub_mem : ∀ t ∈ uIcc (1 : ℝ) x, t ∈ Ioo (0 : ℝ) 2 := by
    intro t ht
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith⟩
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ -maclaurinKernel 0 y - Real.log y) 0 t := by
    intro t ht
    have ht02 := hsub_mem t ht
    have hsub := (hasDerivAt_neg_maclaurinKernel_zero ht02).sub (Real.hasDerivAt_log ht02.1.ne')
    rw [sub_self] at hsub
    exact hsub
  have hint : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) MeasureTheory.volume 1 x :=
    intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [intervalIntegral.integral_zero, maclaurinKernel_one, neg_zero, Real.log_one,
    sub_self] at hftc
  linarith

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ (i : ι), i ∈ s → IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ (i : ι), i ∈ s → IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum s f a b fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Integral representation `S_u(x) = (u ! : ℝ)⁻¹ * ∫ t in 0..(1 - x), t ^ u / (x + t)` on
`(0, 2)`. -/
theorem maclaurinKernel_eq_integral (u : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    maclaurinKernel u x =
      ((u ! : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(1 - x), t ^ u / (x + t) := by
  let I : ℕ → ℝ → ℝ := fun k y ↦
    ((k ! : ℝ))⁻¹ * ∫ t in (0 : ℝ)..(1 - y), t ^ k / (y + t)
  have hI_one : ∀ k : ℕ, I k 1 = 0 := by
    intro k
    simp [I]
  have hI_zero : ∀ y ∈ Ioo (0 : ℝ) 2, I 0 y = maclaurinKernel 0 y := by
    intro y hy
    rw [maclaurinKernel_zero_eq_neg_log hy]
    dsimp [I]
    simp only [Nat.cast_one, inv_one, one_mul, pow_zero]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 - y),
        HasDerivAt (fun s : ℝ ↦ Real.log (y + s)) (1 / (y + t)) t := by
      intro t ht
      have hyt : 0 < y + t := by
        rw [mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [hy.1]
      have h1 : HasDerivAt (fun s : ℝ ↦ y + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add y
      have hcomp := (Real.hasDerivAt_log hyt.ne').comp t h1
      rw [mul_one, ← one_div] at hcomp
      exact hcomp
    have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (y + t)) MeasureTheory.volume 0 (1 - y) := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      have hyt : y + t ≠ 0 := by
        rw [mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [hy.1]
      exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) hyt).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [add_sub_cancel, Real.log_one, add_zero, zero_sub]
  have hI_deriv : ∀ (k : ℕ) {y : ℝ}, y ∈ Ioo (0 : ℝ) 2 →
      HasDerivAt (fun z : ℝ ↦ -I (k + 1) z) (I k y) y := by
    intro k y hy
    have hsubst : ∀ (m : ℕ) (z : ℝ),
        (∫ t in (0 : ℝ)..(1 - z), t ^ m / (z + t)) =
          ∫ s in z..1, (s - z) ^ m / s := by
      intro m z
      have h := intervalIntegral.integral_comp_add_right
        (fun s : ℝ ↦ (s - z) ^ m / s) z (a := 0) (b := 1 - z)
      rw [zero_add, sub_add_cancel] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [add_sub_cancel_right, add_comm t z]
    have hbinom : ∀ (z : ℝ), 0 < z →
        (∫ s in z..1, (s - z) ^ (k + 1) / s) =
          ∑ j ∈ Finset.range (k + 2),
            (((k + 1).choose j : ℝ) * (-z) ^ (k + 1 - j)) *
              ∫ s in z..1, s ^ j / s := by
      intro z hz
      have hcongr : ∀ s ∈ uIcc z 1,
          (s - z) ^ (k + 1) / s =
            ∑ j ∈ Finset.range (k + 2),
              (((k + 1).choose j : ℝ) * (-z) ^ (k + 1 - j)) * (s ^ j / s) := by
        intro s _
        rw [sub_eq_add_neg, add_pow, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
      · intro j _
        refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
        have hs0 : s ≠ 0 := by
          rw [mem_uIcc] at hs
          rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        have : ContinuousAt (fun t : ℝ ↦
            (((k + 1).choose j : ℝ) * (-z) ^ (k + 1 - j)) * (t ^ j / t)) s := by
          fun_prop (disch := assumption)
        exact this.continuousWithinAt
    have hterm_deriv : ∀ j ∈ Finset.range (k + 2),
        HasDerivAt
          (fun z : ℝ ↦ (((k + 1).choose j : ℝ) * (-z) ^ (k + 1 - j)) *
            ∫ s in z..1, s ^ j / s)
          ((if hjk : j < k + 1 then
              (((k + 1).choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) * (-y) ^ (k - j) * (-1)) *
                ∫ s in y..1, s ^ j / s
            else 0) +
           (((k + 1).choose j : ℝ) * (-y) ^ (k + 1 - j)) * (-(y ^ j / y))) y := by
      intro j hj
      have hc_deriv : HasDerivAt
          (fun z : ℝ ↦ ((k + 1).choose j : ℝ) * (-z) ^ (k + 1 - j))
          (if hjk : j < k + 1 then
              ((k + 1).choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) * (-y) ^ (k - j) * (-1)
            else 0) y := by
        split_ifs with hjk
        · have hneg : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
          have hpow := hneg.pow (k + 1 - j)
          have hsub : k + 1 - j - 1 = k - j := by omega
          rw [hsub] at hpow
          convert hpow.const_mul (((k + 1).choose j : ℝ)) using 1
          ring
        · have h0 : k + 1 - j = 0 := by omega
          simp only [h0, pow_zero, mul_one]
          exact hasDerivAt_const y _
      have hint_cont : ContinuousOn (fun s : ℝ ↦ s ^ j / s) (uIcc (y / 2) 2) := by
        intro s hs
        have hs0 : s ≠ 0 := by
          rw [mem_uIcc] at hs
          rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [hy.1]
        have : ContinuousAt (fun t : ℝ ↦ t ^ j / t) s := by
          fun_prop (disch := assumption)
        exact this.continuousWithinAt
      have huIcc_sub : uIcc (1 : ℝ) y ⊆ uIcc (y / 2) 2 := by
        intro s hs
        rw [mem_uIcc] at hs ⊢
        left
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hy.1, hy.2]
      have hint_at : ContinuousAt (fun s : ℝ ↦ s ^ j / s) y := by
        have hy0 : y ≠ 0 := hy.1.ne'
        fun_prop (disch := assumption)
      set s : Set ℝ := Ioo (y / 2) 2
      have hs_open : IsOpen s := isOpen_Ioo
      have hs_sub : s ⊆ uIcc (y / 2) 2 := Ioo_subset_Icc_self.trans Icc_subset_uIcc
      have hy_s : y ∈ s := ⟨by linarith [hy.1], hy.2⟩
      have hint_meas : StronglyMeasurableAtFilter (fun t : ℝ ↦ t ^ j / t) (𝓝 y)
          MeasureTheory.volume :=
        ContinuousOn.stronglyMeasurableAtFilter hs_open (hint_cont.mono hs_sub) y hy_s
      have hint_deriv : HasDerivAt (fun z : ℝ ↦ ∫ t in z..1, t ^ j / t) (-(y ^ j / y)) y := by
        have hftc := intervalIntegral.integral_hasDerivAt_right
          (hint_cont.mono huIcc_sub).intervalIntegrable hint_meas hint_at
        have hsymm : (fun z : ℝ ↦ ∫ s in z..1, s ^ j / s) =ᶠ[𝓝 y]
            (fun z : ℝ ↦ -(∫ s in (1 : ℝ)..z, s ^ j / s)) := by
          filter_upwards with z
          exact intervalIntegral.integral_symm 1 z
        exact (hftc.neg).congr_of_eventuallyEq hsymm
      have hprod := hc_deriv.mul hint_deriv
      split_ifs at hprod ⊢ with hjk
      · convert hprod using 1
      · convert hprod using 1
        ring
    have hsum_deriv :
        HasDerivAt
          (fun z : ℝ ↦ ∑ j ∈ Finset.range (k + 2),
            (((k + 1).choose j : ℝ) * (-z) ^ (k + 1 - j)) *
              ∫ s in z..1, s ^ j / s)
          (∑ j ∈ Finset.range (k + 2),
            ((if hjk : j < k + 1 then
                (((k + 1).choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) * (-y) ^ (k - j) * (-1)) *
                  ∫ s in y..1, s ^ j / s
              else 0) +
             (((k + 1).choose j : ℝ) * (-y) ^ (k + 1 - j)) * (-(y ^ j / y)))) y := by
      convert HasDerivAt.sum hterm_deriv using 1
      ext z
      simp
    have hcongr_fn : (fun z : ℝ ↦ -I (k + 1) z) =ᶠ[𝓝 y]
        (fun z : ℝ ↦ -(((k + 1)! : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (k + 2),
            (((k + 1).choose j : ℝ) * (-z) ^ (k + 1 - j)) *
              ∫ s in z..1, s ^ j / s) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      dsimp [I]
      rw [hsubst (k + 1) z, hbinom z hz.1]
      ring
    have hderiv_raw := (hsum_deriv.const_mul (-(((k + 1)! : ℝ))⁻¹)).congr_of_eventuallyEq hcongr_fn
    refine hderiv_raw.congr_deriv ?_
    have hpart2 :
        ∑ j ∈ Finset.range (k + 2),
          (((k + 1).choose j : ℝ) * (-y) ^ (k + 1 - j)) * (-(y ^ j / y)) = 0 := by
      have hterm2 : ∀ j ∈ Finset.range (k + 2),
          (((k + 1).choose j : ℝ) * (-y) ^ (k + 1 - j)) * (-(y ^ j / y)) =
            -(y ^ j * (-y) ^ (k + 1 - j) * ((k + 1).choose j : ℝ)) / y := by
        intro j _
        ring
      rw [Finset.sum_congr rfl hterm2, ← Finset.sum_div, Finset.sum_neg_distrib, ← add_pow,
        add_neg_cancel, zero_pow (Nat.succ_ne_zero k), neg_zero, zero_div]
    have hpart1 :
        ∑ j ∈ Finset.range (k + 2),
          (if hjk : j < k + 1 then
            (((k + 1).choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) * (-y) ^ (k - j) * (-1)) *
              ∫ s in y..1, s ^ j / s
          else 0) =
        -((k + 1 : ℕ) : ℝ) * ∫ s in y..1, (s - y) ^ k / s := by
      rw [Finset.sum_range_succ, dite_eq_right (fun h ↦ False.elim (lt_irrefl _ h)), add_zero]
      have hcongr_int :
          (∫ s in y..1, (s - y) ^ k / s) =
            ∑ j ∈ Finset.range (k + 1),
              (((k.choose j : ℝ) * (-y) ^ (k - j)) * ∫ s in y..1, s ^ j / s) := by
        have hc : ∀ s ∈ uIcc y 1,
            (s - y) ^ k / s =
              ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (-y) ^ (k - j)) * (s ^ j / s) := by
          intro s _
          rw [sub_eq_add_neg, add_pow, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [intervalIntegral.integral_congr hc, intervalIntegral_finset_sum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
        · intro j _
          refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
          have hs0 : s ≠ 0 := by
            rw [mem_uIcc] at hs
            rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [hy.1]
          have : ContinuousAt (fun t : ℝ ↦
              ((k.choose j : ℝ) * (-y) ^ (k - j)) * (t ^ j / t)) s := by
            fun_prop (disch := assumption)
          exact this.continuousWithinAt
      rw [hcongr_int, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      split_ifs
      have hchoose : ((k + 1).choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) =
          (k.choose j : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.choose_mul_succ_eq k j).symm
      rw [hchoose]
      ring
    rw [Finset.sum_add_distrib, hpart1, hpart2, add_zero, ← hsubst k y]
    dsimp [I]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_ne : ((k ! : ℝ)) ≠ 0 := by positivity
    field_simp [hk1_ne, hfac_ne]
  suffices hmain : ∀ k : ℕ, ∀ y ∈ Ioo (0 : ℝ) 2, I k y = maclaurinKernel k y from
    (hmain u x hx).symm
  intro k
  induction k with
  | zero => exact hI_zero
  | succ k ih =>
    intro y hy
    have hderiv : ∀ z ∈ uIcc (1 : ℝ) y,
        HasDerivAt (fun w : ℝ ↦ -I (k + 1) w - (-maclaurinKernel (k + 1) w)) 0 z := by
      intro z hz
      have hz02 : z ∈ Ioo (0 : ℝ) 2 := by
        rw [mem_uIcc] at hz
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by linarith [hy.2]⟩
        · exact ⟨by linarith [hy.1], by linarith⟩
      have hd1 := hI_deriv k hz02
      have hd2 := hasDerivAt_neg_maclaurinKernel_succ k hz02
      have hsub := hd1.sub hd2
      rw [← ih z hz02, sub_self] at hsub
      exact hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, hI_one, maclaurinKernel_one, neg_zero,
      sub_self] at hftc
    linarith

/-- Telescoping product identity `∏_{v=1}^{N+2} (n + v) / (n + v + 1) = (n + 1) / (n + N + 3)`
(Eq. 1.3.2). -/
theorem telescoping_ratio_prod (n N : ℕ) :
    (∏ v ∈ Finset.Icc 1 (N + 2), ((n + v : ℝ) / (n + v + 1 : ℝ))) =
      (n + 1 : ℝ) / (n + N + 3 : ℝ) := by
  induction N with
  | zero =>
    rw [show 0 + 2 = 2 by omega, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    push_cast
    have h1 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1]
    ring
  | succ N ih =>
    rw [show N + 1 + 2 = (N + 2) + 1 by omega, Finset.prod_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (n : ℝ) + N + 3 ≠ 0 := by positivity
    field_simp [h1]
    ring

/-- Ratio test factor limit for fixed `N` and `x ∈ ℝ` as `n → ∞`. -/
theorem tendsto_ratio_test_factor (N : ℕ) (x : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        |((1 - x) ^ (n + 3) / ∏ v ∈ Finset.Icc 1 (N + 2), ((n + 1 + v : ℕ) : ℝ)) /
          ((1 - x) ^ (n + 2) / ∏ v ∈ Finset.Icc 1 (N + 2), ((n + v : ℕ) : ℝ))|)
      atTop (𝓝 |1 - x|) := by
  have hcongr :
      (fun n : ℕ ↦
        |((1 - x) ^ (n + 3) / ∏ v ∈ Finset.Icc 1 (N + 2), ((n + 1 + v : ℕ) : ℝ)) /
          ((1 - x) ^ (n + 2) / ∏ v ∈ Finset.Icc 1 (N + 2), ((n + v : ℕ) : ℝ))|) =
      (fun n : ℕ ↦ |1 - x| * ((n + 1 : ℝ) / (n + N + 3 : ℝ))) := by
    ext n
    by_cases hx1 : 1 - x = 0
    · simp [hx1]
    · have hprod_eq :
          (∏ v ∈ Finset.Icc 1 (N + 2), ((n + v : ℕ) : ℝ)) /
            (∏ v ∈ Finset.Icc 1 (N + 2), ((n + 1 + v : ℕ) : ℝ)) =
          ∏ v ∈ Finset.Icc 1 (N + 2), ((n + v : ℝ) / (n + v + 1 : ℝ)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        push_cast
        ring
      have hterm :
          ((1 - x) ^ (n + 3) / ∏ v ∈ Finset.Icc 1 (N + 2), ((n + 1 + v : ℕ) : ℝ)) /
            ((1 - x) ^ (n + 2) / ∏ v ∈ Finset.Icc 1 (N + 2), ((n + v : ℕ) : ℝ)) =
          (1 - x) * ((n + 1 : ℝ) / (n + N + 3 : ℝ)) := by
        rw [← telescoping_ratio_prod n N, ← hprod_eq, pow_succ]
        have hp1 : (∏ v ∈ Finset.Icc 1 (N + 2), ((n + 1 + v : ℕ) : ℝ)) ≠ 0 := by
          exact_mod_cast (risingProd_pos (n + 1) (N + 1)).ne'
        have hp2 : (∏ v ∈ Finset.Icc 1 (N + 2), ((n + v : ℕ) : ℝ)) ≠ 0 := by
          exact_mod_cast (risingProd_pos n (N + 1)).ne'
        field_simp [hx1, hp1, hp2]
      rw [hterm, abs_mul, abs_of_pos (by positivity : 0 < (n + 1 : ℝ) / (n + N + 3 : ℝ))]
  rw [hcongr]
  have hlim : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n + N + 3 : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 + 1 / (n : ℝ)) / (1 + ((N + 3 : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 ((1 + 0) / (1 + 0))) := by
      refine Tendsto.div ?_ ?_ (by norm_num)
      · exact tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat)
      · exact tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simp only [add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast
    field_simp [hn']
    ring
  simpa using tendsto_const_nhds.mul hlim

/-- Upper bound `|S_u(x)| ≤ |1 - x| ^ (u + 1) / ((u + 1)! * (1 - |1 - x|))` on `(0, 2)`. -/
theorem abs_maclaurinKernel_le (u : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    |maclaurinKernel u x| ≤ |1 - x| ^ (u + 1) / (((u + 1)! : ℝ) * (1 - |1 - x|)) := by
  have hr : |1 - x| < 1 := abs_one_sub_lt_one hx
  have h1r : 0 < 1 - |1 - x| := sub_pos.mpr hr
  have hfac : 0 < ((u + 1)! : ℝ) := by positivity
  have hdom : Summable fun n : ℕ ↦ (|1 - x| ^ (u + 1) / ((u + 1)! : ℝ)) * |1 - x| ^ n :=
    (summable_geometric_of_lt_one (abs_nonneg _) hr).mul_left _
  have hle_norm :
      |maclaurinKernel u x| ≤
        ∑' n : ℕ, ‖(1 - x) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ)‖ :=
    norm_tsum_le_tsum_norm (summable_norm_maclaurinKernelTerm u hx)
  refine hle_norm.trans ?_
  calc
    (∑' n : ℕ, ‖(1 - x) ^ (n + u + 1) / ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ)‖) ≤
        ∑' n : ℕ, (|1 - x| ^ (u + 1) / ((u + 1)! : ℝ)) * |1 - x| ^ n := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_norm_maclaurinKernelTerm u hx) hdom
      have hprod_ge : ((u + 1)! : ℝ) ≤ ∏ v ∈ Finset.Icc 1 (u + 1), ((n + v : ℕ) : ℝ) := by
        exact_mod_cast factorial_le_risingProd n u
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hfac hprod_ge), abs_pow,
        add_assoc, pow_add, mul_comm (|1 - x| ^ n), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _)) hfac hprod_ge
    _ = (|1 - x| ^ (u + 1) / ((u + 1)! : ℝ)) * (1 - |1 - x|)⁻¹ := by
      rw [tsum_mul_left, (hasSum_geometric_of_lt_one (abs_nonneg _) hr).tsum_eq]
    _ = |1 - x| ^ (u + 1) / (((u + 1)! : ℝ) * (1 - |1 - x|)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_comm (1 - |1 - x|)⁻¹, mul_assoc]

/-- Vanishing of the kernel sequence `lim_{N → ∞} S_{N+1}(x) = 0` on `(0, 2)` (Eq. 1.3.1). -/
theorem tendsto_maclaurinKernel_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    Tendsto (fun N : ℕ ↦ maclaurinKernel (N + 1) x) atTop (𝓝 0) := by
  have hr : |1 - x| < 1 := abs_one_sub_lt_one hx
  have h1r : 0 < 1 - |1 - x| := sub_pos.mpr hr
  have hpow : Tendsto (fun N : ℕ ↦ |1 - x| ^ (N + 2) / (((N + 2)! : ℝ) * (1 - |1 - x|)))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun N : ℕ ↦ |1 - x| ^ (N + 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hr).comp (tendsto_add_atTop_nat 2)
    have hden_le : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ) * (1 - |1 - x|)) atTop atTop :=
      Tendsto.atTop_mul_const h1r
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have hden : Tendsto (fun N : ℕ ↦ (((N + 2)! : ℝ) * (1 - |1 - x|))) atTop atTop := by
      refine tendsto_atTop_mono (fun N ↦ ?_) hden_le
      gcongr
      exact_mod_cast Nat.self_le_factorial (N + 2)
    exact hnum.div_atTop hden
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_maclaurinKernel_le (N + 1) hx

end Papers.arxiv_2201_12717
