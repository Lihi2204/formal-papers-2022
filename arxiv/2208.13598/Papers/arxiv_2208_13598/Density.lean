module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Onorati, Brunero Liseo, "A Random
   Number Generator for the Kolmogorov Distribution", arXiv:2208.13598 (v1),
   https://arxiv.org/abs/2208.13598. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13598.Basic

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Kolmogorov Distribution Density Function (Props. 1–2)

This file formalizes Section 2 (`\label{sec2}`) of Onorati & Liseo (`arXiv:2208.13598v1`),
deriving the dual density representations `kolmogorovPDF₁` and `kolmogorovPDF₂` by uniform
termwise differentiation:

1. **Proposition 1 (`prop1_tendstoUniformlyOn_derivSeriesTerm₁`)**: uniform convergence of
   `∑ k, derivSeriesTerm₁ (k + 1) x` on `[x₀, ∞)` (`x₀ > 0`) via the Leibniz alternating-series
   bound, together with the domain-extension failure remark at `x₀ = 0`, yielding
   `hasDerivAt_kolmogorovCDF₁`.
2. **Proposition 2 (`prop2_tendstoUniformlyOn_derivSeriesTerm₂`)**: uniform convergence of
   `∑ k, derivSeriesTerm₂ (k + 1) x` on `(0, x₀]` (`x₀ > 0`) via Weierstrass's M-test, together
   with the unbounded-domain failure remark on `(0, ∞)`, yielding `hasDerivAt_kolmogorovCDF₂`.
3. **Equivalence, positivity, and continuity**: `kolmogorovPDF₁_eq_kolmogorovPDF₂`,
   `hasDerivAt_kolmogorovSmirnovCdf`, `kolmogorovPDF_pos`, `kolmogorovPDF_nonneg`, and
   `continuousOn_kolmogorovPDF_Ioi`.

## Main declarations

* `isMaxOn_abs_derivSeriesTerm₁_Ici_zero`, `abs_derivSeriesTerm₁_at_peak`,
  `tendsto_peak_abs_derivSeriesTerm₁`, `isMaxOn_abs_derivSeriesTerm₁_Ici`,
  `prop1_tendstoUniformlyOn_derivSeriesTerm₁`, `hasDerivAt_kolmogorovCDF₁`.
* `isMaxOn_derivSeriesTerm₂_Ioi`, `derivSeriesTerm₂_at_peak`,
  `not_summable_peak_derivSeriesTerm₂`, `isMaxOn_derivSeriesTerm₂_Ioc`,
  `prop2_tendstoUniformlyOn_derivSeriesTerm₂`, `hasDerivAt_kolmogorovCDF₂`.
* `kolmogorovPDF₁_eq_kolmogorovPDF₂`, `kolmogorovPDF_eq_kolmogorovPDF₂`,
  `hasDerivAt_kolmogorovSmirnovCdf`, `kolmogorovPDF_pos`, `kolmogorovPDF_nonneg`,
  `continuousOn_kolmogorovPDF_Ioi`.

## Source correspondence

* `main.tex`:
  * Section 2 (`\label{sec2}`): Proposition 1 (`\label{prop1}`), domain remark at `0`,
    Proposition 2 (`\label{prop2}`), domain remark on `(0, ∞)`, and densities `λ₁, λ₂`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2208_13598

/-! ### 1. Proposition 1: Uniform Convergence of `λ₁` Series and Differentiation of `Λ₁` -/

private lemma hasDerivAt_x_mul_exp_neg_sq (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * Real.exp (-c * y ^ 2))
      ((1 - 2 * c * x ^ 2) * Real.exp (-c * x ^ 2)) x := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-c * y ^ 2))
      ((-2 * c * x) * Real.exp (-c * x ^ 2)) x := by
    have harg : HasDerivAt (fun y : ℝ ↦ -c * y ^ 2) (-2 * c * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-c) using 1
      ring
    convert harg.exp using 1
    ring
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  convert hid.fun_mul hexp using 1
  ring

private lemma abs_derivSeriesTerm₁_eq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |derivSeriesTerm₁ (n + 1) x| =
      4 * ((n : ℝ) + 1) ^ 2 * (x * Real.exp (-2 * ((n : ℝ) + 1) ^ 2 * x ^ 2)) := by
  rw [derivSeriesTerm₁_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg hx, abs_of_nonneg (Real.exp_pos _).le]
  push_cast
  ring

private lemma monotoneOn_x_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    MonotoneOn (fun y : ℝ ↦ y * Real.exp (-c * y ^ 2)) (Icc 0 (1 / √(2 * c))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / √(2 * c))) (by fun_prop) (by fun_prop)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_x_mul_exp_neg_sq c x).deriv]
  have hsq : x ^ 2 ≤ (1 / √(2 * c)) ^ 2 :=
    sq_le_sq' (by linarith [hx.1, show (0 : ℝ) < 1 / √(2 * c) by positivity]) hx.2.le
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
  have hle : 2 * c * x ^ 2 ≤ 1 := (le_div_iff₀' (by positivity)).mp hsq
  exact mul_nonneg (by linarith) (Real.exp_pos _).le

private lemma antitoneOn_x_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    AntitoneOn (fun y : ℝ ↦ y * Real.exp (-c * y ^ 2)) (Ici (1 / √(2 * c))) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (1 / √(2 * c))) (by fun_prop) (by fun_prop)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_x_mul_exp_neg_sq c x).deriv]
  have hlt : 1 / √(2 * c) < x := hx
  have hsq : (1 / √(2 * c)) ^ 2 ≤ x ^ 2 :=
    sq_le_sq' (by linarith [show (0 : ℝ) < 1 / √(2 * c) by positivity]) hlt.le
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
  have hge : 1 ≤ 2 * c * x ^ 2 := (div_le_iff₀' (by positivity)).mp hsq
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le

private lemma peak_eq_inv_sqrt (n : ℕ) :
    1 / (2 * ((n : ℝ) + 1)) = 1 / √(2 * (2 * ((n : ℝ) + 1) ^ 2)) := by
  have h : √(2 * (2 * ((n : ℝ) + 1) ^ 2)) = 2 * ((n : ℝ) + 1) := by
    rw [show 2 * (2 * ((n : ℝ) + 1) ^ 2) = (2 * ((n : ℝ) + 1)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [h]

/-- On `[0, ∞)`, `|derivSeriesTerm₁ (n + 1) x|` attains its global maximum at
`x = 1 / (2 * (n + 1))`. -/
theorem isMaxOn_abs_derivSeriesTerm₁_Ici_zero (n : ℕ) :
    IsMaxOn (fun x ↦ |derivSeriesTerm₁ (n + 1) x|) (Ici 0) (1 / (2 * ((n : ℝ) + 1))) := by
  intro x hx
  change |derivSeriesTerm₁ (n + 1) x| ≤ |derivSeriesTerm₁ (n + 1) (1 / (2 * ((n : ℝ) + 1)))|
  have hc : 0 < 2 * ((n : ℝ) + 1) ^ 2 := by positivity
  rw [abs_derivSeriesTerm₁_eq n hx, abs_derivSeriesTerm₁_eq n (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [peak_eq_inv_sqrt n]
  rcases le_or_gt x (1 / √(2 * (2 * ((n : ℝ) + 1) ^ 2))) with hle | hgt
  · simpa [neg_mul] using (monotoneOn_x_mul_exp_neg_sq hc) ⟨hx, hle⟩ ⟨by positivity, le_rfl⟩ hle
  · simpa [neg_mul] using (antitoneOn_x_mul_exp_neg_sq hc) le_rfl hgt.le hgt.le

/-- Exact global maximum value `2 * (n + 1) * exp (-1/2)` of `|derivSeriesTerm₁ (n + 1)|`. -/
theorem abs_derivSeriesTerm₁_at_peak (n : ℕ) :
    |derivSeriesTerm₁ (n + 1) (1 / (2 * ((n : ℝ) + 1)))| =
      2 * ((n : ℝ) + 1) * Real.exp (-1 / 2) := by
  rw [abs_derivSeriesTerm₁_eq n (by positivity)]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : -2 * ((n : ℝ) + 1) ^ 2 * (1 / (2 * ((n : ℝ) + 1))) ^ 2 = -1 / 2 := by
    field_simp [hn]
  rw [hexp]
  field_simp [hn]
  ring

/-- **Section 2 domain-extension remark (`main.tex:233-238`)**: on `[0, ∞)`, the Leibniz tail
supremum `2 * (n + 1) * exp (-1/2)` diverges to `+∞`, so the uniform Leibniz criterion fails when
`x₀ = 0`. -/
theorem tendsto_peak_abs_derivSeriesTerm₁ :
    Tendsto (fun n : ℕ ↦ |derivSeriesTerm₁ (n + 1) (1 / (2 * ((n : ℝ) + 1)))|) atTop atTop := by
  simp_rw [abs_derivSeriesTerm₁_at_peak]
  have h1 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop two_pos
  exact h1.atTop_mul_const (Real.exp_pos (-1 / 2))

/-- On `[x₀, ∞)` (`x₀ > 0`), `|derivSeriesTerm₁ (n + 1) x|` attains its maximum at
`max x₀ (1 / (2 * (n + 1)))` (`main.tex:209-224`). -/
theorem isMaxOn_abs_derivSeriesTerm₁_Ici {x₀ : ℝ} (hx₀ : 0 < x₀) (n : ℕ) :
    IsMaxOn (fun x ↦ |derivSeriesTerm₁ (n + 1) x|) (Ici x₀)
      (max x₀ (1 / (2 * ((n : ℝ) + 1)))) := by
  intro x hx
  change |derivSeriesTerm₁ (n + 1) x| ≤
    |derivSeriesTerm₁ (n + 1) (max x₀ (1 / (2 * ((n : ℝ) + 1))))|
  rcases le_or_gt x₀ (1 / (2 * ((n : ℝ) + 1))) with hle | hgt
  · rw [max_eq_right hle]
    exact isMaxOn_abs_derivSeriesTerm₁_Ici_zero n (hx₀.le.trans hx)
  · rw [max_eq_left hgt.le]
    have hc : 0 < 2 * ((n : ℝ) + 1) ^ 2 := by positivity
    rw [abs_derivSeriesTerm₁_eq n (hx₀.le.trans hx), abs_derivSeriesTerm₁_eq n hx₀.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [peak_eq_inv_sqrt n] at hgt
    simpa [neg_mul] using (antitoneOn_x_mul_exp_neg_sq hc) hgt.le (hgt.le.trans hx) hx

/-- **Proposition 1 (`\label{prop1}`, `main.tex:174-181`)**: for every `x₀ > 0`, the derivative
series `∑_{k=1}^∞ (-1)^k 4 k² x exp(-2 k² x²)` converges uniformly on `[x₀, ∞)`. -/
theorem prop1_tendstoUniformlyOn_derivSeriesTerm₁ {x₀ : ℝ} (hx₀ : 0 < x₀) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, derivSeriesTerm₁ (k + 1) x)
      (fun x ↦ ∑' k : ℕ, derivSeriesTerm₁ (k + 1) x) atTop (Ici x₀) := by
  let B : ℕ → ℝ := fun n ↦ |derivSeriesTerm₁ (n + 1) (max x₀ (1 / (2 * ((n : ℝ) + 1))))|
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hsum := (summable_pow_mul_exp_neg_sq 2 (c := 2 * x₀ ^ 2) (by positivity)).mul_left
      (4 * x₀)
    have hlim0 := hsum.tendsto_atTop_zero
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * x₀))
    refine hlim0.congr' ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hpeak : 1 / (2 * ((n : ℝ) + 1)) ≤ x₀ := by
      have h1 : 1 / (2 * x₀) < (n : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h1
      rw [div_le_iff₀ (by positivity)]
      linarith
    dsimp only [B]
    rw [max_eq_left hpeak, abs_derivSeriesTerm₁_eq n hx₀.le]
    ring_nf
  obtain ⟨N, hN⟩ := alternating_leibniz_tail_bound (c := fun x ↦ 4 * x) hx₀ (fun x hx ↦ by linarith)
  refine tendstoUniformlyOn_of_tail_bound hB_lim ?_
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  have hterm : ∀ k : ℕ, derivSeriesTerm₁ (k + 1) x =
      -((-1 : ℝ) ^ k * (4 * x * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2))) :=
    fun k ↦ by rw [derivSeriesTerm₁_def]; push_cast; rw [pow_succ']; ring
  simp_rw [hterm, tsum_neg, Finset.sum_neg_distrib]
  rw [neg_sub_neg]
  refine (hN n hn x hx).trans ?_
  have h_eq : 4 * x * ((n : ℝ) + 1) ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) ^ 2 * x ^ 2) =
      |derivSeriesTerm₁ (n + 1) x| := by
    rw [abs_derivSeriesTerm₁_eq n (hx₀.le.trans hx)]; ring
  rw [h_eq]
  exact isMaxOn_abs_derivSeriesTerm₁_Ici hx₀ n hx

/-- **Termwise differentiation of `Λ₁` (`main.tex:287-289`)**: for every `x > 0`,
`HasDerivAt kolmogorovCDF₁ (kolmogorovPDF₁ x) x`. -/
theorem hasDerivAt_kolmogorovCDF₁ {x : ℝ} (hx : 0 < x) :
    HasDerivAt kolmogorovCDF₁ (kolmogorovPDF₁ x) x := by
  let x₀ : ℝ := x / 2
  have hx₀ : 0 < x₀ := half_pos hx
  let F : ℕ → ℝ → ℝ := fun n y ↦
    1 - 2 * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * y ^ 2)
  let F' : ℕ → ℝ → ℝ := fun n y ↦ -2 * ∑ k ∈ Finset.range n, derivSeriesTerm₁ (k + 1) y
  let g : ℝ → ℝ := fun y ↦
    1 - 2 * ∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * y ^ 2)
  let g' : ℝ → ℝ := fun y ↦ -2 * ∑' k : ℕ, derivSeriesTerm₁ (k + 1) y
  have hunif : TendstoUniformlyOn F' g' atTop (Ioi x₀) := by
    have hu := (prop1_tendstoUniformlyOn_derivSeriesTerm₁ hx₀).mono
      (Ioi_subset_Ici_self : Ioi x₀ ⊆ Ici x₀)
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu (ε / 2) (half_pos hε)] with n hn y hy
    have hhn := hn y hy
    rw [Real.dist_eq] at hhn
    simp only [F', g', Real.dist_eq, ← mul_sub, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    linarith
  have hderiv : ∀ᶠ n in atTop, ∀ y ∈ Ioi x₀, HasDerivAt (F n) (F' n y) y := by
    refine Eventually.of_forall fun n y _ ↦ ?_
    have hsum : HasDerivAt
        (fun z ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * z ^ 2))
        (∑ k ∈ Finset.range n, derivSeriesTerm₁ (k + 1) y) y := by
      have hterm : ∀ k ∈ Finset.range n, HasDerivAt
          (fun z ↦ (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * z ^ 2))
          (derivSeriesTerm₁ (k + 1) y) y := fun k _ ↦ by
        simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
          hasDerivAt_kolmogorovTerm₁ (k + 1) y
      simpa using HasDerivAt.fun_sum hterm
    convert (hasDerivAt_const y (1 : ℝ)).fun_sub (hsum.const_mul 2) using 1
    ring
  have hpt : ∀ y ∈ Ioi x₀, Tendsto (fun n ↦ F n y) atTop (𝓝 (g y)) := fun y hy ↦ by
    have hy_pos : 0 < y := hx₀.trans hy
    have hsum : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * y ^ 2) := by
      refine (summable_pow_mul_exp_neg_sq 0 (c := 2 * y ^ 2) (by positivity)).of_norm_bounded
        fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul]
      exact le_of_eq (by ring_nf)
    exact tendsto_const_nhds.sub (hsum.hasSum.tendsto_sum_nat.const_mul 2)
  have hx_mem : x ∈ Ioi x₀ := by change x / 2 < x; linarith
  have hg_deriv := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi hunif hderiv hpt hx_mem
  have heq : kolmogorovCDF₁ =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    exact kolmogorovCDF₁_of_pos hy
  have hg'_eq : g' x = kolmogorovPDF₁ x := by
    have hsum1 : Summable fun k : ℕ ↦
        (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2) := by
      refine (summable_pow_mul_exp_neg_sq 2 (c := 2 * x ^ 2) (by positivity)).of_norm_bounded
        fun k ↦ ?_
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
      exact le_of_eq (by ring_nf)
    dsimp only [g']
    rw [kolmogorovPDF₁_of_pos hx, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [derivSeriesTerm₁_def]
    push_cast
    rw [pow_succ']
    ring
  exact (hg_deriv.congr_of_eventuallyEq heq).congr_deriv hg'_eq

/-! ### 2. Proposition 2: Uniform Convergence of `λ₂` Series and Differentiation of `Λ₂` -/

private lemma derivSeriesTerm₂_succ_eq (k : ℕ) (x : ℝ) :
    derivSeriesTerm₂ (k + 1) x =
      (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 3) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
  rw [derivSeriesTerm₂_def]
  push_cast
  ring_nf

private lemma hasDerivAt_inv_cube_mul_exp (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c / (4 * y ^ 3) * Real.exp (-c / (8 * y ^ 2)))
      (c / (4 * x ^ 4) * (c / (4 * x ^ 2) - 3) * Real.exp (-c / (8 * x ^ 2))) x := by
  have hpow3 : HasDerivAt (fun y : ℝ ↦ y ^ (-3 : ℤ)) ((-3 : ℤ) * x ^ (-4 : ℤ)) x :=
    hasDerivAt_zpow (-3) x (Or.inl hx)
  have hp1 : HasDerivAt (fun y : ℝ ↦ c / (4 * y ^ 3))
      ((c / 4) * ((-3 : ℤ) * x ^ (-4 : ℤ))) x := by
    have hfn : (fun y : ℝ ↦ c / 4 * y ^ (-3 : ℤ)) = fun y ↦ c / (4 * y ^ 3) := by
      ext y; rw [zpow_neg, show (y ^ (3 : ℤ))⁻¹ = (y ^ 3)⁻¹ by norm_cast]; ring
    rw [← hfn]
    exact hpow3.const_mul (c / 4)
  have hpow2 : HasDerivAt (fun y : ℝ ↦ y ^ (-2 : ℤ)) ((-2 : ℤ) * x ^ (-3 : ℤ)) x :=
    hasDerivAt_zpow (-2) x (Or.inl hx)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-c / (8 * y ^ 2)))
      ((-c / 8 * ((-2 : ℤ) * x ^ (-3 : ℤ))) * Real.exp (-c / (8 * x ^ 2))) x := by
    have hfn : (fun y : ℝ ↦ -c / 8 * y ^ (-2 : ℤ)) = fun y ↦ -c / (8 * y ^ 2) := by
      ext y; rw [zpow_neg, show (y ^ (2 : ℤ))⁻¹ = (y ^ 2)⁻¹ by norm_cast]; ring
    have harg : HasDerivAt (fun y : ℝ ↦ -c / (8 * y ^ 2))
        (-c / 8 * ((-2 : ℤ) * x ^ (-3 : ℤ))) x := by
      rw [← hfn]
      exact hpow2.const_mul (-c / 8)
    convert harg.exp using 1
    ring
  convert hp1.mul hexp using 1
  rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_neg,
    zpow_natCast, zpow_natCast]
  push_cast
  field_simp [hx]
  ring

private lemma monotoneOn_derivSeriesTerm₂_Ioc (k : ℕ) :
    MonotoneOn (derivSeriesTerm₂ (k + 1)) (Ioc 0 ((2 * (k : ℝ) + 1) * Real.pi / √12)) := by
  let c : ℝ := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2
  let x_p : ℝ := (2 * (k : ℝ) + 1) * Real.pi / √12
  have hc : 0 < c := by positivity
  have hx_p : 0 < x_p := by positivity
  have hfn : derivSeriesTerm₂ (k + 1) =
      fun y : ℝ ↦ c / (4 * y ^ 3) * Real.exp (-c / (8 * y ^ 2)) := by
    ext y; exact derivSeriesTerm₂_succ_eq k y
  rw [hfn]
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 x_p) ?_ ?_ fun x hx ↦ ?_
  · refine continuousOn_of_forall_continuousAt fun y hy ↦ ?_
    have hy0 : y ≠ 0 := hy.1.ne'
    fun_prop (disch := positivity)
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_inv_cube_mul_exp c hx.1.ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ioc] at hx
    have hx_pos : 0 < x := hx.1
    rw [(hasDerivAt_inv_cube_mul_exp c hx_pos.ne').deriv]
    have hsq : x ^ 2 ≤ x_p ^ 2 := sq_le_sq' (by linarith) hx.2.le
    have hxp_sq : x_p ^ 2 = c / 12 := by
      dsimp only [x_p, c]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hxp_sq] at hsq
    have hx4 : 0 < 4 * x ^ 2 := by positivity
    have hfac : 0 ≤ c / (4 * x ^ 2) - 3 := by
      rw [sub_nonneg, le_div_iff₀ hx4]
      linarith
    exact mul_nonneg (mul_nonneg (by positivity) hfac) (Real.exp_pos _).le

private lemma antitoneOn_derivSeriesTerm₂_Ici (k : ℕ) :
    AntitoneOn (derivSeriesTerm₂ (k + 1)) (Ici ((2 * (k : ℝ) + 1) * Real.pi / √12)) := by
  let c : ℝ := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2
  let x_p : ℝ := (2 * (k : ℝ) + 1) * Real.pi / √12
  have hc : 0 < c := by positivity
  have hx_p : 0 < x_p := by positivity
  have hfn : derivSeriesTerm₂ (k + 1) =
      fun y : ℝ ↦ c / (4 * y ^ 3) * Real.exp (-c / (8 * y ^ 2)) := by
    ext y; exact derivSeriesTerm₂_succ_eq k y
  rw [hfn]
  refine antitoneOn_of_deriv_nonpos (convex_Ici x_p) ?_ ?_ fun x hx ↦ ?_
  · refine continuousOn_of_forall_continuousAt fun y hy ↦ ?_
    have hy0 : y ≠ 0 := (hx_p.trans_le hy).ne'
    fun_prop (disch := positivity)
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_inv_cube_mul_exp c
      (hx_p.trans hx).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx_p.trans hx
    rw [(hasDerivAt_inv_cube_mul_exp c hx_pos.ne').deriv]
    have hsq : x_p ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx.le
    have hxp_sq : x_p ^ 2 = c / 12 := by
      dsimp only [x_p, c]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hxp_sq] at hsq
    have hx4 : 0 < 4 * x ^ 2 := by positivity
    have hfac : c / (4 * x ^ 2) - 3 ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hx4]
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac)
      (Real.exp_pos _).le

/-- On `(0, ∞)`, `derivSeriesTerm₂ (k + 1)` attains its global maximum at
`x = (2 * k + 1) * π / √12` (`main.tex:282`). -/
theorem isMaxOn_derivSeriesTerm₂_Ioi (k : ℕ) :
    IsMaxOn (derivSeriesTerm₂ (k + 1)) (Ioi 0) ((2 * (k : ℝ) + 1) * Real.pi / √12) := by
  intro x hx
  rcases le_or_gt x ((2 * (k : ℝ) + 1) * Real.pi / √12) with hle | hgt
  · exact (monotoneOn_derivSeriesTerm₂_Ioc k) ⟨hx, hle⟩ ⟨by positivity, le_rfl⟩ hle
  · exact (antitoneOn_derivSeriesTerm₂_Ici k) le_rfl hgt.le hgt.le

/-- Exact maximum value `2 * √27 / ((2 * k + 1) * π) * exp (-3/2)` of `derivSeriesTerm₂ (k + 1)`
(`main.tex:273, 283`). -/
theorem derivSeriesTerm₂_at_peak (k : ℕ) :
    derivSeriesTerm₂ (k + 1) ((2 * (k : ℝ) + 1) * Real.pi / √12) =
      2 * √27 / ((2 * (k : ℝ) + 1) * Real.pi) * Real.exp (-3 / 2) := by
  rw [derivSeriesTerm₂_succ_eq]
  have hk_pos : 0 < (2 * (k : ℝ) + 1) * Real.pi := by positivity
  have h12 : √12 = 2 * √3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h27 : √27 = 3 * √3 := by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hexp :
      -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * ((2 * (k : ℝ) + 1) * Real.pi / √12) ^ 2) =
        -3 / 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hk_pos.ne']
    ring
  rw [hexp]
  congr 1
  rw [div_pow, h12, h27]
  have h3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hk_pos.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
  linarith [h3]

/-- **Section 2 domain-extension remark (`main.tex:280-285`)**: on `(0, ∞)`, the Weierstrass
M-test supremum series `∑_{k=1}^∞ M_k` diverges. -/
theorem not_summable_peak_derivSeriesTerm₂ :
    ¬ Summable (fun k : ℕ ↦ derivSeriesTerm₂ (k + 1) ((2 * (k : ℝ) + 1) * Real.pi / √12)) := by
  simp_rw [derivSeriesTerm₂_at_peak]
  intro hsum
  have hscaled : Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ := by
    have hc : 0 < √27 / Real.pi * Real.exp (-3 / 2) := by positivity
    have hbase := hsum.div_const (√27 / Real.pi * Real.exp (-3 / 2))
    refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hle : (2 * (k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) := by linarith
    have hinv : (2 * ((k : ℝ) + 1))⁻¹ ≤ (2 * (k : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hle
    have h_eq :
        2 * √27 / ((2 * (k : ℝ) + 1) * Real.pi) * Real.exp (-3 / 2) /
            (√27 / Real.pi * Real.exp (-3 / 2)) =
          2 * (2 * (k : ℝ) + 1)⁻¹ := by
      have hne1 : √27 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hne2 : Real.pi ≠ 0 := Real.pi_ne_zero
      have hne3 : Real.exp (-3 / 2) ≠ 0 := Real.exp_ne_zero _
      field_simp [hne1, hne2, hne3]
    rw [h_eq]
    calc ((k : ℝ) + 1)⁻¹ = 2 * (2 * ((k : ℝ) + 1))⁻¹ := by field_simp
      _ ≤ 2 * (2 * (k : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left hinv zero_le_two
  have hnat : Summable fun n : ℕ ↦ (1 : ℝ) / n := by
    rw [← summable_nat_add_iff 1]
    refine hscaled.congr fun n ↦ ?_
    push_cast
    rw [one_div]
  exact Real.not_summable_one_div_natCast hnat

/-- On `(0, x₀]` (`x₀ > 0`), `derivSeriesTerm₂ (k + 1)` attains its maximum at
`min x₀ ((2 * k + 1) * π / √12)` (`main.tex:259-277`). -/
theorem isMaxOn_derivSeriesTerm₂_Ioc {x₀ : ℝ} (hx₀ : 0 < x₀) (k : ℕ) :
    IsMaxOn (derivSeriesTerm₂ (k + 1)) (Ioc 0 x₀)
      (min x₀ ((2 * (k : ℝ) + 1) * Real.pi / √12)) := by
  intro x hx
  rcases le_or_gt ((2 * (k : ℝ) + 1) * Real.pi / √12) x₀ with hle | hgt
  · rw [min_eq_right hle]
    exact isMaxOn_derivSeriesTerm₂_Ioi k hx.1
  · rw [min_eq_left hgt.le]
    exact (monotoneOn_derivSeriesTerm₂_Ioc k) ⟨hx.1, hx.2.trans hgt.le⟩ ⟨hx₀, hgt.le⟩ hx.2

/-- **Proposition 2 (`\label{prop2}`, `main.tex:241-248`)**: for every `x₀ > 0`, the derivative
series `∑_{k=1}^∞ ((2k-1)²π² / (4x³)) exp(-((2k-1)²π²) / (8x²))` converges uniformly on
`(0, x₀]`. -/
theorem prop2_tendstoUniformlyOn_derivSeriesTerm₂ {x₀ : ℝ} (hx₀ : 0 < x₀) :
    TendstoUniformlyOn (fun n x ↦ ∑ k ∈ Finset.range n, derivSeriesTerm₂ (k + 1) x)
      (fun x ↦ ∑' k : ℕ, derivSeriesTerm₂ (k + 1) x) atTop (Ioc 0 x₀) := by
  let u : ℕ → ℝ := fun k ↦ derivSeriesTerm₂ (k + 1) x₀
  have hu : Summable u := by
    have hbase := (summable_odd_pow_mul_exp_neg_sq 2 (c := Real.pi ^ 2 / (8 * x₀ ^ 2))
      (by positivity)).mul_left (Real.pi ^ 2 / (4 * x₀ ^ 3))
    refine hbase.congr fun k ↦ ?_
    dsimp only [u]
    rw [derivSeriesTerm₂_succ_eq]
    ring_nf
  refine tendstoUniformlyOn_tsum_nat_eventually hu ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (x₀ * √12 / (2 * Real.pi))
  filter_upwards [eventually_ge_atTop K] with k hk x hx
  have hK_le : x₀ ≤ (2 * (k : ℝ) + 1) * Real.pi / √12 := by
    have hk' : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h1 : x₀ * √12 / (2 * Real.pi) < (k : ℝ) + 1 / 2 := by linarith
    have h2 : x₀ * √12 < (2 * (k : ℝ) + 1) * Real.pi := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h1
      linarith
    exact (le_div_iff₀ (by positivity : 0 < √12)).mpr h2.le
  have hmax := isMaxOn_derivSeriesTerm₂_Ioc hx₀ k hx
  rw [min_eq_left hK_le] at hmax
  have hnn : 0 ≤ derivSeriesTerm₂ (k + 1) x := by
    rw [derivSeriesTerm₂_succ_eq]
    have hx_pos : 0 < x := hx.1
    positivity
  rw [Real.norm_of_nonneg hnn]
  exact hmax

/-- **Termwise differentiation of `Λ₂` (`main.tex:287-291`)**: for every `x > 0`,
`HasDerivAt kolmogorovCDF₂ (kolmogorovPDF₂ x) x`. -/
theorem hasDerivAt_kolmogorovCDF₂ {x : ℝ} (hx : 0 < x) :
    HasDerivAt kolmogorovCDF₂ (kolmogorovPDF₂ x) x := by
  let S₂ : ℝ → ℝ := fun y ↦
    ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * y ^ 2))
  let S₂' : ℝ → ℝ := fun y ↦ ∑' k : ℕ, derivSeriesTerm₂ (k + 1) y
  have hunif : TendstoUniformlyOn
      (fun n y ↦ ∑ k ∈ Finset.range n, derivSeriesTerm₂ (k + 1) y) S₂' atTop (Ioo 0 (x + 1)) :=
    (prop2_tendstoUniformlyOn_derivSeriesTerm₂ (by positivity : 0 < x + 1)).mono Ioo_subset_Ioc_self
  have hderiv : ∀ᶠ n in atTop, ∀ y ∈ Ioo 0 (x + 1),
      HasDerivAt
        (fun z ↦ ∑ k ∈ Finset.range n,
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * z ^ 2)))
        (∑ k ∈ Finset.range n, derivSeriesTerm₂ (k + 1) y) y := by
    refine Eventually.of_forall fun n y hy ↦ ?_
    have hterm : ∀ k ∈ Finset.range n, HasDerivAt
        (fun z ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * z ^ 2)))
        (derivSeriesTerm₂ (k + 1) y) y := fun k _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one, show 2 * ((k : ℝ) + 1) - 1 = 2 * (k : ℝ) + 1 by ring]
        using hasDerivAt_kolmogorovTerm₂ (k + 1) hy.1.ne'
    exact HasDerivAt.fun_sum hterm
  have hpt : ∀ y ∈ Ioo 0 (x + 1),
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * y ^ 2)))
        atTop (𝓝 (S₂ y)) := fun y hy ↦ by
    have hsum : Summable fun k : ℕ ↦
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * y ^ 2)) := by
      have hy_pos : 0 < y := hy.1
      refine (summable_odd_pow_mul_exp_neg_sq 0 (c := Real.pi ^ 2 / (8 * y ^ 2))
        (by positivity)).congr fun k ↦ ?_
      simp only [pow_zero, one_mul]; congr 1; ring
    exact hsum.hasSum.tendsto_sum_nat
  have hS₂ : HasDerivAt S₂ (S₂' x) x :=
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif hderiv hpt ⟨hx, by linarith⟩
  have hpref : HasDerivAt (fun y : ℝ ↦ √(2 * Real.pi) / y) (-(√(2 * Real.pi) / x ^ 2)) x := by
    have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    simpa [div_eq_mul_inv] using hinv.const_mul √(2 * Real.pi)
  have hprod := hpref.mul hS₂
  have heq : kolmogorovCDF₂ =ᶠ[𝓝 x] fun y ↦ (√(2 * Real.pi) / y) * S₂ y := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    exact kolmogorovCDF₂_of_pos hy
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hu_sum : Summable fun k : ℕ ↦
      ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2)) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
    refine ((summable_odd_pow_mul_exp_neg_sq 2 (c := Real.pi ^ 2 / (8 * x ^ 2))
      (by positivity)).mul_left (Real.pi ^ 2 / (4 * x ^ 2))).congr fun k ↦ ?_
    ring_nf
  have hv_sum : Summable fun k : ℕ ↦
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
    refine (summable_odd_pow_mul_exp_neg_sq 0 (c := Real.pi ^ 2 / (8 * x ^ 2))
      (by positivity)).congr fun k ↦ ?_
    simp only [pow_zero, one_mul]; congr 1; ring
  have hS₂'_eq : √(2 * Real.pi) / x * S₂' x =
      √(2 * Real.pi) / x ^ 2 * ∑' k : ℕ,
        ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2)) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
    dsimp only [S₂']
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [derivSeriesTerm₂_succ_eq]
    field_simp [hx.ne']
  rw [hS₂'_eq, neg_mul, add_comm, ← sub_eq_add_neg,
    show √(2 * Real.pi) / x ^ 2 * S₂ x = √(2 * Real.pi) / x ^ 2 * _ from rfl,
    ← mul_sub, ← hu_sum.tsum_sub hv_sum, kolmogorovPDF₂_of_pos hx]
  congr 1
  refine tsum_congr fun k ↦ ?_
  ring

/-! ### 3. Equality of `λ₁` and `λ₂`, Positivity, and Continuity on `(0, ∞)` -/

/-- The two series representations `kolmogorovPDF₁` and `kolmogorovPDF₂` agree everywhere. -/
theorem kolmogorovPDF₁_eq_kolmogorovPDF₂ (x : ℝ) : kolmogorovPDF₁ x = kolmogorovPDF₂ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [kolmogorovPDF₁_of_nonpos hx, kolmogorovPDF₂_of_nonpos hx]
  · have h1 : HasDerivAt kolmogorovCDF₁ (kolmogorovPDF₁ x) x := hasDerivAt_kolmogorovCDF₁ hx
    have h2 : HasDerivAt kolmogorovCDF₁ (kolmogorovPDF₂ x) x := by
      simpa only [show kolmogorovCDF₁ = kolmogorovCDF₂ from
        funext kolmogorovCDF₁_eq_kolmogorovCDF₂] using hasDerivAt_kolmogorovCDF₂ hx
    exact h1.unique h2

/-- `kolmogorovPDF` equals `kolmogorovPDF₂` everywhere on `ℝ`. -/
theorem kolmogorovPDF_eq_kolmogorovPDF₂ (x : ℝ) : kolmogorovPDF x = kolmogorovPDF₂ x :=
  (kolmogorovPDF_def x).trans (kolmogorovPDF₁_eq_kolmogorovPDF₂ x)

/-- For every `x > 0`, `HasDerivAt kolmogorovSmirnovCdf (kolmogorovPDF x) x`. -/
theorem hasDerivAt_kolmogorovSmirnovCdf {x : ℝ} (hx : 0 < x) :
    HasDerivAt kolmogorovSmirnovCdf (kolmogorovPDF x) x := by
  simpa only [kolmogorovPDF_def, show kolmogorovCDF₁ = kolmogorovSmirnovCdf from
    funext kolmogorovCDF₁_eq_kolmogorovSmirnovCdf] using hasDerivAt_kolmogorovCDF₁ hx

/-- **Strict positivity**: `0 < kolmogorovPDF x` for every `x > 0`. -/
theorem kolmogorovPDF_pos {x : ℝ} (hx : 0 < x) : 0 < kolmogorovPDF x := by
  have hpi_half : 1 / √2 < Real.pi / 2 := by
    have hsqrt2 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h1 : 1 / √2 < 1 := (div_lt_one (by positivity)).mpr hsqrt2
    linarith [Real.pi_gt_three]
  rcases lt_or_ge x (Real.pi / 2) with hlt | hge
  · rw [kolmogorovPDF_eq_kolmogorovPDF₂, kolmogorovPDF₂_of_pos hx]
    refine mul_pos (by positivity) ?_
    have hsum : Summable fun k : ℕ ↦
        ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
      have h1 : Summable fun k : ℕ ↦
          ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2)) *
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
        refine ((summable_odd_pow_mul_exp_neg_sq 2 (c := Real.pi ^ 2 / (8 * x ^ 2))
          (by positivity)).mul_left (Real.pi ^ 2 / (4 * x ^ 2))).congr fun k ↦ ?_
        ring_nf
      have h2 : Summable fun k : ℕ ↦
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
        refine (summable_odd_pow_mul_exp_neg_sq 0 (c := Real.pi ^ 2 / (8 * x ^ 2))
          (by positivity)).congr fun k ↦ ?_
        simp only [pow_zero, one_mul]; congr 1; ring
      exact (h1.sub h2).congr fun k ↦ by ring
    have h2sq : 4 * x ^ 2 < Real.pi ^ 2 := by nlinarith [sq_pos_of_pos hx, Real.pi_pos]
    refine hsum.tsum_pos (fun k ↦ ?_) 0 ?_
    · have hk1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
        have : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
        nlinarith
      have hsq : 4 * x ^ 2 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 := by nlinarith
      have hsub_pos : 0 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1 := by
        rw [sub_pos, one_lt_div (by positivity)]
        exact hsq
      exact mul_nonneg hsub_pos.le (Real.exp_pos _).le
    · have h0_pos : 0 < (2 * ((0 : ℕ) : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1 := by
        simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul]
        rw [sub_pos, one_lt_div (by positivity)]
        exact h2sq
      exact mul_pos h0_pos (Real.exp_pos _)
  · have hge_sqrt : 1 / √2 ≤ x := hpi_half.le.trans hge
    rw [kolmogorovPDF_def, kolmogorovPDF₁_of_pos hx]
    refine mul_pos (by positivity) ?_
    let a : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2 * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)
    let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * a k
    have ha_sum : Summable a :=
      (summable_pow_mul_exp_neg_sq 2 (c := 2 * x ^ 2) (by positivity)).congr fun k ↦ by
        dsimp only [a]; congr 1; ring_nf
    have hfull : Summable f := by
      refine ha_sum.of_norm_bounded fun k ↦ ?_
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
    have heven : Summable (fun j : ℕ ↦ f (2 * j)) :=
      hfull.comp_injective (mul_right_injective₀ two_ne_zero)
    have hodd : Summable (fun j : ℕ ↦ f (2 * j + 1)) :=
      hfull.comp_injective fun _ _ h ↦ by omega
    have hpair_eq : ∀ j : ℕ, f (2 * j) + f (2 * j + 1) = a (2 * j) - a (2 * j + 1) := fun j ↦ by
      dsimp only [f]
      have he : (-1 : ℝ) ^ (2 * j) = 1 := Even.neg_one_pow ⟨j, two_mul j⟩
      have ho : (-1 : ℝ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
      rw [he, ho]
      ring
    have hpair : (∑' k : ℕ, f k) = ∑' j : ℕ, (a (2 * j) - a (2 * j + 1)) := by
      have hall := heven.hasSum.even_add_odd hodd.hasSum
      have hadd := heven.hasSum.add hodd.hasSum
      rw [hall.tsum_eq, ← hadd.tsum_eq]
      exact tsum_congr hpair_eq
    have hstrict : StrictAnti a := by
      intro m n hmn
      have hmono := strictAntiOn_sq_mul_exp_neg_sq hx
      have hx1 : 1 / (x * √2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := (div_le_iff₀ (by positivity : 0 < √2)).mp hge_sqrt
        linarith
      have hm_mem : 1 / (x * √2) ≤ (m : ℝ) + 1 :=
        hx1.trans (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
      have hn_mem : 1 / (x * √2) ≤ (n : ℝ) + 1 :=
        hx1.trans (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
      have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hmn 1
      exact hmono hm_mem hn_mem hlt
    have hpair_sum : Summable fun j : ℕ ↦ a (2 * j) - a (2 * j + 1) :=
      (heven.add hodd).congr hpair_eq
    have htsum_eq : (∑' k : ℕ, (-1 : ℝ) ^ k * ((k : ℝ) + 1) ^ 2 *
        Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * x ^ 2)) = ∑' k : ℕ, f k :=
      tsum_congr fun k ↦ by dsimp only [f, a]; ring
    rw [htsum_eq, hpair]
    exact hpair_sum.tsum_pos (fun j ↦ sub_nonneg.mpr (hstrict (by omega : 2 * j < 2 * j + 1)).le) 0
      (sub_pos.mpr (hstrict (by norm_num)))

/-- Nonnegativity of `kolmogorovPDF` on all of `ℝ`. -/
theorem kolmogorovPDF_nonneg (x : ℝ) : 0 ≤ kolmogorovPDF x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [kolmogorovPDF_of_nonpos hx]
  · exact (kolmogorovPDF_pos hx).le

/-- `kolmogorovPDF` is continuous on `(0, ∞)`. -/
theorem continuousOn_kolmogorovPDF_Ioi : ContinuousOn kolmogorovPDF (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro x
  have hx0 : 0 < x.1 / 2 := half_pos x.2
  have hunif := prop1_tendstoUniformlyOn_derivSeriesTerm₁ hx0
  have hcont_sum : ContinuousOn (fun y : ℝ ↦ ∑' k : ℕ, derivSeriesTerm₁ (k + 1) y)
      (Ici (x.1 / 2)) := by
    refine hunif.continuousOn ((Eventually.of_forall fun n ↦ ?_).frequently)
    simp_rw [derivSeriesTerm₁_def]
    fun_prop
  have hcont_at : ContinuousAt (fun y : ℝ ↦ -2 * ∑' k : ℕ, derivSeriesTerm₁ (k + 1) y) x.1 :=
    (continuousAt_const.mul (hcont_sum.continuousAt (Ici_mem_nhds (by linarith [x.2])))).comp
      continuousAt_id
  have hsub := hcont_at.comp continuous_subtype_val.continuousAt
  refine hsub.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Set.domRestrict_apply, kolmogorovPDF_def, kolmogorovPDF₁_of_pos y.2, ← tsum_mul_left,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [derivSeriesTerm₁_def]
  push_cast
  rw [pow_succ']
  ring

end Papers.arxiv_2208_13598

