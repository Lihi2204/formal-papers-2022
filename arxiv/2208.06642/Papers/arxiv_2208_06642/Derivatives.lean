module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Deniz, Adnan Rashid, Osman Hasan,
   Sofiène Tahar, "On the Formalization of the Heat Conduction Problem in HOL",
   arXiv:2208.06642, https://arxiv.org/abs/2208.06642. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2208_06642.GeneralizedSolution
public import Papers.arxiv_2208_06642.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Derivatives of the Generalized Heat Equation Solution and Witnesses

Final part of Section 5 (`main.tex:507-579`) of Deniz, Rashid, Hasan, and Tahar,
*On the Formalization of the Heat Conduction Problem in HOL* (`arXiv:2208.06642`).

This module proves Theorems 11–13 (`THM:deriv_gen`, `THM:first_deriv`, `THM:second_der`) for the
time derivative, first spatial derivative, and second spatial derivative of `heatSolution`, and
provides concrete non-degenerate joint-hypothesis non-vacuity witnesses (both on the exact single
Fourier mode `f x = sin x` for all `(x, t) ∈ ℝ × ℝ` and on the infinite-series constant initial
profile `f x = 1` on `[0, π]` for all `t > 0`).

In particular, Theorem 13 (`second_deriv_heatSolution_space`) is proved without needing `[A3]` or
quantifying `[A3]` over all `x`: pointwise convergence of the second-derivative sine series (`[A4]`)
yields `w² |a_w| → 0` via the Cantor–Lebesgue lemma, which together with `[A1]` and `[A2]` implies
termwise differentiability of `u(·, t)` everywhere on `ℝ`.
-/

public section

namespace Papers.arxiv_2208_06642

open Filter MeasureTheory Topology

/-- Theorem 11 (`THM:deriv_gen` / `t11`, `main.tex:508-527`): time derivative of the generalized
heat equation solution from convergence of the series and its termwise time derivative.

Strictly generalizes the source statement by requiring series convergence (`hA1`) only on a
neighborhood of `t` and derivative-series convergence (`hA2`) only at `t`. -/
theorem deriv_heatSolution_time (f : ℝ → ℝ) (x t c L : ℝ) (u u' : ℝ × ℝ → ℝ)
    (hA1 : ∀ᶠ τ in 𝓝 t, RealSums (Set.Ici 1) (heatSolutionTerm f x τ c L) (u (x, τ)))
    (hA2 : RealSums (Set.Ici 1) (heatSolutionTimeDerivTerm f x t c L) (u' (x, t)))
    (hA3 : HasDerivAt (fun τ ↦ u (x, τ)) (u' (x, t)) t) :
    deriv (fun τ ↦ heatSolution f x τ c L) t =
      realInfsum (Set.Ici 1) (heatSolutionTimeDerivTerm f x t c L) := by
  have heq : (fun τ ↦ heatSolution f x τ c L) =ᶠ[𝓝 t] fun τ ↦ u (x, τ) := by
    filter_upwards [hA1] with τ hτ
    rw [heatSolution_eq, hτ.realInfsum_eq]
  rw [heq.deriv_eq, hA3.deriv, hA2.realInfsum_eq]

/-- Theorem 12 (`THM:first_deriv` / `t12`, `main.tex:531-549`): first spatial derivative of the
generalized heat equation solution from convergence of the series and its termwise spatial
derivative.

Strictly generalizes the source statement by requiring series convergence (`hA1`) only on a
neighborhood of `x` and derivative-series convergence (`hA2`) only at `x`. -/
theorem deriv_heatSolution_space (f : ℝ → ℝ) (x t c L : ℝ) (u u' : ℝ × ℝ → ℝ)
    (hA1 : ∀ᶠ y in 𝓝 x, RealSums (Set.Ici 1) (heatSolutionTerm f y t c L) (u (y, t)))
    (hA2 : RealSums (Set.Ici 1) (heatSolutionSpaceDerivTerm f x t c L) (u' (x, t)))
    (hA3 : HasDerivAt (fun y ↦ u (y, t)) (u' (x, t)) x) :
    deriv (fun y ↦ heatSolution f y t c L) x =
      realInfsum (Set.Ici 1) (heatSolutionSpaceDerivTerm f x t c L) := by
  have heq : (fun y ↦ heatSolution f y t c L) =ᶠ[𝓝 x] fun y ↦ u (y, t) := by
    filter_upwards [hA1] with y hy
    rw [heatSolution_eq, hy.realInfsum_eq]
  rw [heq.deriv_eq, hA3.deriv, hA2.realInfsum_eq]

/-- Integral `∫ θ in 0..(2 * π), sin (n * θ) ^ 2 = π` for every positive integer `n ≥ 1`. -/
private theorem integral_sin_nat_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) ^ 2 = Real.pi := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℝ := fun θ ↦ θ / 2 - Real.sin (2 * (n : ℝ) * θ) / (4 * (n : ℝ))
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.sin ((n : ℝ) * θ) ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) θ := (hasDerivAt_id' θ).div_const 2
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * (n : ℝ) * s) (2 * (n : ℝ)) θ := by
      simpa only [mul_one] using (hasDerivAt_id' θ).const_mul (2 * (n : ℝ))
    have h2 :
        HasDerivAt (fun s : ℝ ↦ Real.sin (2 * (n : ℝ) * s) / (4 * (n : ℝ)))
          (Real.cos (2 * (n : ℝ) * θ) * (2 * (n : ℝ)) / (4 * (n : ℝ))) θ :=
      (hmul.sin).div_const (4 * (n : ℝ))
    have hsub : HasDerivAt F
        (1 / 2 - Real.cos (2 * (n : ℝ) * θ) * (2 * (n : ℝ)) / (4 * (n : ℝ))) θ := h1.sub h2
    convert hsub using 1
    have hcos : Real.cos (2 * (n : ℝ) * θ) = 1 - 2 * Real.sin ((n : ℝ) * θ) ^ 2 := by
      rw [show 2 * (n : ℝ) * θ = 2 * ((n : ℝ) * θ) by ring, Real.cos_two_mul']
      have hsq := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
      linarith
    rw [hcos]
    field_simp [hn_ne]
    ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.sin ((n : ℝ) * θ) ^ 2) volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin_top : Real.sin (2 * (n : ℝ) * (2 * Real.pi)) = 0 := by
    have harg : 2 * (n : ℝ) * (2 * Real.pi) = ((4 * n : ℕ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_nat_mul_pi]
  simp only [F, hsin_top, zero_div, sub_zero, mul_zero, Real.sin_zero]
  ring

/-- Cantor–Lebesgue lemma for sine series: if `c_w * sin (w * θ) → 0` for every `θ ∈ ℝ`, then
`c_w → 0`. -/
private theorem tendsto_zero_of_forall_tendsto_mul_sin {c : ℕ → ℝ}
    (hc : ∀ θ : ℝ, Tendsto (fun w : ℕ ↦ c w * Real.sin ((w : ℝ) * θ)) atTop (𝓝 0)) :
    Tendsto c atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  have hfreq' : ∃ᶠ w in atTop, 1 ≤ w ∧ ε ≤ |c w| := by
    rw [Filter.frequently_atTop]
    intro N
    rcases hfreq (max N 1) with ⟨w, hw, hcw⟩
    refine ⟨w, le_trans (le_max_left N 1) hw, le_trans (le_max_right N 1) hw, ?_⟩
    simpa only [Real.dist_eq, sub_zero] using hcw
  rcases Filter.extraction_of_frequently_atTop hfreq' with ⟨φ, hφ_mono, hφ⟩
  have hsin_sq_zero : ∀ θ : ℝ, Tendsto (fun k : ℕ ↦ Real.sin ((φ k : ℝ) * θ) ^ 2) atTop (𝓝 0) := by
    intro θ
    have hsub : Tendsto (fun k : ℕ ↦ c (φ k) * Real.sin ((φ k : ℝ) * θ)) atTop (𝓝 0) :=
      (hc θ).comp hφ_mono.tendsto_atTop
    have habs : Tendsto (fun k : ℕ ↦ |c (φ k) * Real.sin ((φ k : ℝ) * θ)| / ε) atTop (𝓝 0) := by
      simpa only [abs_zero, zero_div] using (hsub.abs).div_const ε
    have hsin_abs : Tendsto (fun k : ℕ ↦ |Real.sin ((φ k : ℝ) * θ)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ abs_nonneg _) (fun k ↦ ?_) habs
      have hε_le : ε ≤ |c (φ k)| := (hφ k).2
      rw [abs_mul, le_div_iff₀ hε]
      calc
        |Real.sin ((φ k : ℝ) * θ)| * ε ≤ |Real.sin ((φ k : ℝ) * θ)| * |c (φ k)| :=
          mul_le_mul_of_nonneg_left hε_le (abs_nonneg _)
        _ = |c (φ k)| * |Real.sin ((φ k : ℝ) * θ)| := mul_comm _ _
    have hsq : Tendsto (fun k : ℕ ↦ |Real.sin ((φ k : ℝ) * θ)| ^ 2) atTop (𝓝 (0 ^ 2)) :=
      hsin_abs.pow 2
    simpa only [sq_abs, zero_pow (by decide : 2 ≠ 0)] using hsq
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hdom :
      Tendsto (fun k : ℕ ↦ ∫ θ, Real.sin ((φ k : ℝ) * θ) ^ 2 ∂μ) atTop (𝓝 (∫ _θ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro k
      have hcont : Continuous fun θ : ℝ ↦ Real.sin ((φ k : ℝ) * θ) ^ 2 := by fun_prop
      exact hcont.aestronglyMeasurable
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · intro k
      refine Filter.Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := Real.abs_sin_le_one ((φ k : ℝ) * θ)
      rw [abs_le] at h1
      nlinarith
    · exact Filter.Eventually.of_forall fun θ ↦ hsin_sq_zero θ
  have hconst : ∀ k : ℕ, ∫ θ, Real.sin ((φ k : ℝ) * θ) ^ 2 ∂μ = Real.pi := by
    intro k
    have hle : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    have heq := intervalIntegral.integral_of_le hle (μ := volume)
      (f := fun θ : ℝ ↦ Real.sin ((φ k : ℝ) * θ) ^ 2)
    rw [← heq]
    exact integral_sin_nat_mul_sq (hφ k).1
  simp only [hconst, integral_zero] at hdom
  exact Real.pi_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdom)

/-- First-order Taylor remainder bound for `Real.sin`:
`|sin (θ + φ) - sin θ - φ * cos θ| ≤ φ ^ 2`. -/
private theorem abs_sin_add_sub_sin_sub_mul_cos_le (θ φ : ℝ) :
    |Real.sin (θ + φ) - Real.sin θ - φ * Real.cos θ| ≤ φ ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.sin (θ + s) - Real.sin θ - s * Real.cos θ
  let s : Set ℝ := Set.Icc (min 0 φ) (max 0 φ)
  have hderiv : ∀ x ∈ s, HasDerivWithinAt g (Real.cos (θ + x) - Real.cos θ) s x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.sin (θ + y)) (Real.cos (θ + x)) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_add θ).sin
    have h2 : HasDerivAt (fun y : ℝ ↦ y * Real.cos θ) (Real.cos θ) x := by
      simpa only [one_mul] using (hasDerivAt_id' x).mul_const (Real.cos θ)
    have hsub := (h1.sub (hasDerivAt_const x (Real.sin θ))).sub h2
    have hsub' : HasDerivAt g (Real.cos (θ + x) - Real.cos θ) x := by
      convert hsub using 1
      ring
    exact hsub'.hasDerivWithinAt
  have hbound : ∀ x ∈ s, ‖Real.cos (θ + x) - Real.cos θ‖ ≤ |φ| := by
    intro x hx
    rw [Real.norm_eq_abs]
    have h1 : |Real.cos (θ + x) - Real.cos θ| ≤ |x| := by
      simpa only [add_sub_cancel_left] using Real.abs_cos_sub_cos_le (θ + x) θ
    have hx_abs : |x| ≤ |φ| := by
      rcases hx with ⟨hlo, hhi⟩
      rw [abs_le]
      constructor
      · have hmin : -|φ| ≤ min 0 φ := by
          apply le_min
          · linarith [abs_nonneg φ]
          · exact neg_abs_le φ
        linarith
      · have hmax : max 0 φ ≤ |φ| := by
          apply max_le (abs_nonneg φ) (le_abs_self φ)
        linarith
    exact le_trans h1 hx_abs
  have hmvt :=
    (convex_Icc (min 0 φ) (max 0 φ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      ⟨min_le_left 0 φ, le_max_left 0 φ⟩ ⟨min_le_right 0 φ, le_max_right 0 φ⟩
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, ← sq, sq_abs] at hmvt
  exact hmvt

/-- Telescoping tail bound: for `N ≥ 1`, `∑_{w > N} 1 / w^2 ≤ 1 / N`. -/
private theorem tsum_one_div_sq_tail_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' w : ℕ, (Set.Ioi N).indicator (fun w : ℕ ↦ (1 : ℝ) / (w : ℝ) ^ 2) w ≤ 1 / (N : ℝ) := by
  refine Real.tsum_le_of_sum_range_le (fun w ↦ by
    by_cases hw : w ∈ Set.Ioi N <;> simp [hw]) fun n ↦ ?_
  have hstep : ∀ k : ℕ,
      ∑ w ∈ Finset.Icc (N + 1) (N + k), (1 : ℝ) / (w : ℝ) ^ 2 ≤
        1 / (N : ℝ) - 1 / ((N + k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ m ih =>
      have hIcc :
          Finset.Icc (N + 1) (N + (m + 1)) =
            insert (N + (m + 1)) (Finset.Icc (N + 1) (N + m)) := by
        ext w
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hNm_pos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hNm1_pos : (0 : ℝ) < ((N + (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle_diff :
          (1 : ℝ) / ((N + (m + 1) : ℕ) : ℝ) ^ 2 ≤
            1 / ((N + m : ℕ) : ℝ) - 1 / ((N + (m + 1) : ℕ) : ℝ) := by
        have hcast : ((N + (m + 1) : ℕ) : ℝ) = ((N + m : ℕ) : ℝ) + 1 := by
          push_cast
          ring
        have hrhs :
            1 / ((N + m : ℕ) : ℝ) - 1 / ((N + (m + 1) : ℕ) : ℝ) =
              1 / (((N + m : ℕ) : ℝ) * ((N + (m + 1) : ℕ) : ℝ)) := by
          field_simp [hNm_pos.ne', hNm1_pos.ne']
          linarith
        rw [hrhs, sq]
        refine one_div_le_one_div_of_le (mul_pos hNm_pos hNm1_pos) ?_
        exact mul_le_mul_of_nonneg_right (by linarith) hNm1_pos.le
      linarith
  by_cases hn : n ≤ N + 1
  · have hzero : ∑ i ∈ Finset.range n,
        (Set.Ioi N).indicator (fun w : ℕ ↦ (1 : ℝ) / (w : ℝ) ^ 2) i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : i ∉ Set.Ioi N := by
        simp only [Finset.mem_range] at hi
        simp only [Set.mem_Ioi, not_lt]
        omega
      simp [hnot]
    rw [hzero]
    positivity
  · push Not at hn
    set k : ℕ := n - 1 - N
    have hNk : N + k = n - 1 := by omega
    have hsum_eq :
        ∑ i ∈ Finset.range n,
          (Set.Ioi N).indicator (fun w : ℕ ↦ (1 : ℝ) / (w : ℝ) ^ 2) i =
            ∑ w ∈ Finset.Icc (N + 1) (N + k), (1 : ℝ) / (w : ℝ) ^ 2 := by
      simp only [Set.indicator_apply, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun w _ ↦ rfl
      ext w
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ioi, Finset.mem_Icc]
      omega
    rw [hsum_eq]
    have hbound := hstep k
    have hnonneg : (0 : ℝ) ≤ 1 / ((N + k : ℕ) : ℝ) := by positivity
    linarith

/-- Termwise differentiability of an everywhere-convergent Fourier sine series whose coefficients
satisfy `w^2 * |a_w| → 0` and whose formal cosine derivative converges at `y`. -/
private theorem hasDerivAt_fourierSine_of_sq_mul_tendsto_zero {α : ℝ} (hα : α ≠ 0)
    {a : ℕ → ℝ} {y : ℝ} {u_fn : ℝ → ℝ} {u'_val : ℝ}
    (ha : Tendsto (fun w : ℕ ↦ (w : ℝ) ^ 2 * |a w|) atTop (𝓝 0))
    (hsum_u : ∀ z : ℝ, RealSums (Set.Ici 1) (fun w ↦ a w * Real.sin ((w : ℝ) * α * z)) (u_fn z))
    (hsum_u' : RealSums (Set.Ici 1) (fun w ↦ a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y))
      u'_val) :
    HasDerivAt u_fn u'_val y := by
  -- Step 1: Absolute summability of `a_w` on `w ≥ 1` from `w^2 * |a_w| → 0`.
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℕ, (w : ℝ) ^ 2 * |a w| ≤ C := by
    rw [Metric.tendsto_atTop] at ha
    rcases ha 1 one_pos with ⟨N₀, hN₀⟩
    let C : ℝ := max 1 (∑ w ∈ Finset.range N₀, (w : ℝ) ^ 2 * |a w|)
    refine ⟨C, le_trans zero_le_one (le_max_left _ _), fun w ↦ ?_⟩
    by_cases hw : N₀ ≤ w
    · have hlt := hN₀ w hw
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact le_trans hlt.le (le_max_left _ _)
    · push Not at hw
      have hle : (w : ℝ) ^ 2 * |a w| ≤ ∑ k ∈ Finset.range N₀, (k : ℝ) ^ 2 * |a k| :=
        Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) ^ 2 * |a k|) (fun k _ ↦ by positivity)
          (Finset.mem_range.mpr hw)
      exact le_trans hle (le_max_right _ _)
  rcases hbdd with ⟨C, hC_nonneg, hC⟩
  have hsum_inv_sq : Summable (fun w : ℕ ↦ (1 : ℝ) / (w : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hsum_abs_a : Summable (fun w : ℕ ↦ (Set.Ici 1).indicator (fun k ↦ |a k|) w) := by
    refine Summable.of_nonneg_of_le (fun w ↦ by by_cases hw : w ∈ Set.Ici 1 <;> simp [hw])
      (fun w ↦ ?_) (hsum_inv_sq.mul_left C)
    by_cases hw : w ∈ Set.Ici 1
    · rw [Set.indicator_of_mem hw]
      have hw_ge : 1 ≤ w := hw
      have hw_pos : (0 : ℝ) < (w : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
      have hle := hC w
      calc
        |a w| = ((w : ℝ) ^ 2 * |a w|) / (w : ℝ) ^ 2 :=
          (mul_div_cancel_left₀ |a w| hw_pos.ne').symm
        _ ≤ C / (w : ℝ) ^ 2 := div_le_div_of_nonneg_right hle hw_pos.le
        _ = C * (1 / (w : ℝ) ^ 2) := by ring
    · rw [Set.indicator_of_notMem hw]
      positivity
  have hsum_sin : ∀ z : ℝ,
      Summable (fun w : ℕ ↦
        (Set.Ici 1).indicator (fun k ↦ a k * Real.sin ((k : ℝ) * α * z)) w) := by
    intro z
    refine Summable.of_norm_bounded hsum_abs_a fun w ↦ ?_
    by_cases hw : w ∈ Set.Ici 1
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Real.norm_eq_abs, abs_mul]
      calc
        |a w| * |Real.sin ((w : ℝ) * α * z)| ≤ |a w| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |a w| := mul_one _
    · simp [hw]
  have hu_tsum : ∀ z : ℝ,
      u_fn z = ∑' w : ℕ, (Set.Ici 1).indicator (fun k ↦ a k * Real.sin ((k : ℝ) * α * z)) w := by
    intro z
    rw [← (hsum_u z).realInfsum_eq, realInfsum_eq_tsum (hsum_sin z)]
  -- Step 2: Estimate the difference quotient via the cutoff `N = ⌊1 / (|α| * |h|)⌋`.
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  set δ₀ : ℝ := ε / (12 * |α|)
  have hδ₀ : 0 < δ₀ := by positivity
  have ha_ev := (Metric.tendsto_atTop.mp ha) δ₀ hδ₀
  rcases ha_ev with ⟨M₁, hM₁⟩
  have hu'_ev := (Metric.tendsto_atTop.mp (realSums_iff.mp hsum_u')) (ε / 4) (by linarith)
  rcases hu'_ev with ⟨M₂, hM₂⟩
  set M : ℕ := max (max M₁ M₂) 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hM_ge_M1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_ge_M2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  set S_M : ℝ := ∑ w ∈ Finset.Icc 1 (M - 1), (w : ℝ) ^ 2 * |a w|
  have hSM_nonneg : 0 ≤ S_M := Finset.sum_nonneg fun w _ ↦ by positivity
  set r₁ : ℝ := 1 / (|α| * ((M : ℝ) + 1))
  set r₂ : ℝ := ε / (4 * α ^ 2 * (S_M + 1))
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨r, hr, fun h hh_ne hh_dist ↦ ?_⟩
  have hh_ne0 : h ≠ 0 := by simpa using hh_ne
  have hh_abs_pos : 0 < |h| := abs_pos.mpr hh_ne0
  have hh_lt_r : |h| < r := by simpa only [Real.dist_eq, sub_zero] using hh_dist
  have hh_lt_r1 : |h| < r₁ := lt_of_lt_of_le hh_lt_r (min_le_left _ _)
  have hh_lt_r2 : |h| < r₂ := lt_of_lt_of_le hh_lt_r (min_le_right _ _)
  set N : ℕ := Nat.floor (1 / (|α| * |h|))
  have hM_le_N : M ≤ N := by
    apply Nat.le_floor
    have h1 : |α| * |h| < 1 / ((M : ℝ) + 1) := by
      have hmul := mul_lt_mul_of_pos_left hh_lt_r1 hα_pos
      have hrhs : |α| * r₁ = 1 / ((M : ℝ) + 1) := by
        simp only [r₁]
        field_simp [hα_pos.ne']
      linarith
    have h2 : (M : ℝ) + 1 < 1 / (|α| * |h|) := by
      rw [lt_div_iff₀ (mul_pos hα_pos hh_abs_pos)]
      have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hmul := (lt_div_iff₀ hpos).mp h1
      linarith
    linarith
  have hN_ge_one : 1 ≤ N := le_trans hM_ge_one hM_le_N
  have hN_le : (N : ℝ) ≤ 1 / (|α| * |h|) := Nat.floor_le (by positivity)
  have hN_gt : 1 / (|α| * |h|) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  -- Rewrite the slope as a `tsum` and split at `N`.
  let d : ℕ → ℝ := fun w ↦
    (Set.Ici 1).indicator
      (fun k ↦ h⁻¹ * (a k * (Real.sin ((k : ℝ) * α * (y + h)) - Real.sin ((k : ℝ) * α * y)))) w
  have hd_sum : Summable d := by
    have hsub := (hsum_sin (y + h)).sub (hsum_sin y)
    have hmul := hsub.mul_left h⁻¹
    refine hmul.congr fun w ↦ ?_
    by_cases hw : w ∈ Set.Ici 1 <;> simp [d, hw, mul_sub]
  have hslope_eq : h⁻¹ • (u_fn (y + h) - u_fn y) = ∑' w : ℕ, d w := by
    rw [smul_eq_mul, hu_tsum (y + h), hu_tsum y, ← (hsum_sin (y + h)).tsum_sub (hsum_sin y),
      ← tsum_mul_left]
    refine tsum_congr fun w ↦ ?_
    by_cases hw : w ∈ Set.Ici 1 <;> simp [d, hw, mul_sub]
  have hsplit := hd_sum.sum_add_tsum_nat_add (N + 1)
  have hslope_split :
      h⁻¹ • (u_fn (y + h) - u_fn y) =
        (∑ w ∈ Finset.Icc 1 N,
          h⁻¹ * (a w * (Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y)))) +
        ∑' k : ℕ, d (k + (N + 1)) := by
    rw [hslope_eq, ← hsplit]
    congr 1
    exact sum_range_succ_indicator_Ici_one _ N
  -- Bound 1: Partial sum error at `N`.
  have hpart_err :
      |(∑ w ∈ Finset.Icc 1 N, a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y)) - u'_val| <
        ε / 4 := by
    have hlt := hM₂ N (le_trans hM_ge_M2 hM_le_N)
    rw [Real.dist_eq, sum_range_succ_indicator_Ici_one] at hlt
    exact hlt
  -- Bound 2: Head error on `1 ≤ w ≤ N`.
  have hhead_err :
      |(∑ w ∈ Finset.Icc 1 N,
          h⁻¹ * (a w * (Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y)))) -
        ∑ w ∈ Finset.Icc 1 N, a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y)| ≤
          α ^ 2 * |h| * S_M + |α| * δ₀ := by
    rw [← Finset.sum_sub_distrib]
    have hterm_le : ∀ w ∈ Finset.Icc 1 N,
        |h⁻¹ * (a w * (Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y))) -
          a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y)| ≤
            α ^ 2 * |h| * ((w : ℝ) ^ 2 * |a w|) := by
      intro w _
      have hrewrite :
          h⁻¹ * (a w * (Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y))) -
            a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y) =
              a w * h⁻¹ * (Real.sin ((w : ℝ) * α * y + (w : ℝ) * α * h) -
                Real.sin ((w : ℝ) * α * y) - ((w : ℝ) * α * h) * Real.cos ((w : ℝ) * α * y)) := by
        have harg : (w : ℝ) * α * (y + h) = (w : ℝ) * α * y + (w : ℝ) * α * h := by ring
        rw [harg]
        field_simp [hh_ne0]
      rw [hrewrite, abs_mul, abs_mul, abs_inv]
      have htaylor := abs_sin_add_sub_sin_sub_mul_cos_le ((w : ℝ) * α * y) ((w : ℝ) * α * h)
      calc
        |a w| * |h|⁻¹ *
            |Real.sin ((w : ℝ) * α * y + (w : ℝ) * α * h) - Real.sin ((w : ℝ) * α * y) -
              ((w : ℝ) * α * h) * Real.cos ((w : ℝ) * α * y)|
          ≤ |a w| * |h|⁻¹ * ((w : ℝ) * α * h) ^ 2 :=
            mul_le_mul_of_nonneg_left htaylor (by positivity)
        _ = α ^ 2 * |h| * ((w : ℝ) ^ 2 * |a w|) := by
            have hhsq : h ^ 2 = |h| ^ 2 := (sq_abs h).symm
            rw [mul_pow, mul_pow, hhsq]
            field_simp [hh_abs_pos.ne']
    calc
      |∑ w ∈ Finset.Icc 1 N,
          (h⁻¹ * (a w * (Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y))) -
            a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y))|
        ≤ ∑ w ∈ Finset.Icc 1 N,
            |h⁻¹ * (a w * (Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y))) -
              a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ Finset.Icc 1 N, α ^ 2 * |h| * ((w : ℝ) ^ 2 * |a w|) :=
          Finset.sum_le_sum hterm_le
      _ = α ^ 2 * |h| * ∑ w ∈ Finset.Icc 1 N, (w : ℝ) ^ 2 * |a w| := by
          rw [← Finset.mul_sum]
      _ ≤ α ^ 2 * |h| * (S_M + (N : ℝ) * δ₀) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M N) := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            simp only [Finset.mem_Icc] at hw1 hw2
            omega
          have hunion : Finset.Icc 1 N = Finset.Icc 1 (M - 1) ∪ Finset.Icc M N := by
            ext w
            simp only [Finset.mem_Icc, Finset.mem_union]
            omega
          rw [hunion, Finset.sum_union hdisj]
          apply add_le_add_right
          calc
            ∑ w ∈ Finset.Icc M N, (w : ℝ) ^ 2 * |a w|
              ≤ ∑ _w ∈ Finset.Icc M N, δ₀ := by
                refine Finset.sum_le_sum fun w hw ↦ ?_
                have hw_ge : M₁ ≤ w := le_trans hM_ge_M1 (Finset.mem_Icc.mp hw).1
                have hlt := hM₁ w hw_ge
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
                exact hlt.le
            _ = ((Finset.Icc M N).card : ℝ) * δ₀ := by simp
            _ ≤ (N : ℝ) * δ₀ := by
                apply mul_le_mul_of_nonneg_right _ hδ₀.le
                have hcard : (Finset.Icc M N).card ≤ N := by
                  rw [Nat.card_Icc]
                  omega
                exact_mod_cast hcard
      _ ≤ α ^ 2 * |h| * S_M + |α| * δ₀ := by
          have hN_mul : α ^ 2 * |h| * ((N : ℝ) * δ₀) ≤ |α| * δ₀ := by
            have h1 : α ^ 2 * |h| * (N : ℝ) ≤ |α| := by
              have hsq : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
              rw [hsq]
              calc
                |α| ^ 2 * |h| * (N : ℝ) ≤ |α| ^ 2 * |h| * (1 / (|α| * |h|)) :=
                  mul_le_mul_of_nonneg_left hN_le (by positivity)
                _ = |α| := by field_simp [hα_pos.ne', hh_abs_pos.ne']
            nlinarith
          linarith
  -- Bound 3: Tail error on `w > N`.
  have htail_err : |∑' k : ℕ, d (k + (N + 1))| ≤ 4 * |α| * δ₀ := by
    have hshift_sum : Summable (fun k : ℕ ↦ d (k + (N + 1))) :=
      hd_sum.comp_injective (add_left_injective (N + 1))
    have hdom_shift :
        Summable (fun k : ℕ ↦ (2 * δ₀ / |h|) * ((1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2)) :=
      (hsum_inv_sq.comp_injective (add_left_injective (N + 1))).mul_left (2 * δ₀ / |h|)
    have hterm_tail : ∀ k : ℕ,
        ‖d (k + (N + 1))‖ ≤ (2 * δ₀ / |h|) * ((1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) := by
      intro k
      set w : ℕ := k + (N + 1)
      have hw_mem : w ∈ Set.Ici 1 := by
        simp only [Set.mem_Ici, w]
        omega
      have hw_ge : M₁ ≤ w := by
        have : M ≤ w := by omega
        exact le_trans hM_ge_M1 this
      have hwa : (w : ℝ) ^ 2 * |a w| < δ₀ := by
        have hlt := hM₁ w hw_ge
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hsin_sub :
          |Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y)| ≤ 2 := by
        calc
          |Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y)|
            ≤ |Real.sin ((w : ℝ) * α * (y + h))| + |Real.sin ((w : ℝ) * α * y)| :=
              abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      simp only [d, Set.indicator_of_mem hw_mem, Real.norm_eq_abs, abs_mul, abs_inv]
      calc
        |h|⁻¹ * (|a w| * |Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y)|)
          ≤ |h|⁻¹ * (|a w| * 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hsin_sub (abs_nonneg _)
        _ = (2 * ((w : ℝ) ^ 2 * |a w|) / |h|) * (1 / (w : ℝ) ^ 2) := by
            have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hw_ne, hh_abs_pos.ne']
        _ ≤ (2 * δ₀ / |h|) * (1 / (w : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) hh_abs_pos.le
    have hnorm_tsum :
        |∑' k : ℕ, d (k + (N + 1))| ≤
          ∑' k : ℕ, (2 * δ₀ / |h|) * ((1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) := by
      have h1 := norm_tsum_le_tsum_norm hshift_sum.norm
      rw [Real.norm_eq_abs] at h1
      exact le_trans h1 (hshift_sum.norm.tsum_le_tsum hterm_tail hdom_shift)
    have htail_eq :
        (∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) =
          ∑' w : ℕ, (Set.Ioi N).indicator (fun w : ℕ ↦ (1 : ℝ) / (w : ℝ) ^ 2) w := by
      have hfull := (hsum_inv_sq.indicator (Set.Ioi N)).sum_add_tsum_nat_add (N + 1)
      have hinit :
          ∑ w ∈ Finset.range (N + 1),
            (Set.Ioi N).indicator (fun w : ℕ ↦ (1 : ℝ) / (w : ℝ) ^ 2) w = 0 := by
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hnot : w ∉ Set.Ioi N := by
          simp only [Finset.mem_range] at hw
          simp only [Set.mem_Ioi, not_lt]
          omega
        simp [hnot]
      rw [hinit, zero_add] at hfull
      rw [← hfull]
      refine tsum_congr fun k ↦ ?_
      have hmem : k + (N + 1) ∈ Set.Ioi N := by
        simp only [Set.mem_Ioi]
        omega
      simp [hmem]
    have h1_le_2N : 1 / (|α| * |h|) ≤ 2 * (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_one
      linarith
    have hinv_le : 1 / (|h| * (N : ℝ)) ≤ 2 * |α| := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ (mul_pos hh_abs_pos hN_pos)]
      have hmul := (div_le_iff₀ (mul_pos hα_pos hh_abs_pos)).mp h1_le_2N
      linarith
    calc
      |∑' k : ℕ, d (k + (N + 1))|
        ≤ (2 * δ₀ / |h|) * ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
          simpa only [tsum_mul_left] using hnorm_tsum
      _ = (2 * δ₀ / |h|) *
            ∑' w : ℕ, (Set.Ioi N).indicator (fun w : ℕ ↦ (1 : ℝ) / (w : ℝ) ^ 2) w := by
          rw [htail_eq]
      _ ≤ (2 * δ₀ / |h|) * (1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_one_div_sq_tail_le hN_ge_one) (by positivity)
      _ = 2 * δ₀ * (1 / (|h| * (N : ℝ))) := by ring
      _ ≤ 2 * δ₀ * (2 * |α|) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 4 * |α| * δ₀ := by ring
  -- Step 3: Combine all three error bounds.
  have hSM_err : α ^ 2 * |h| * S_M < ε / 4 := by
    have h1 : α ^ 2 * |h| * (S_M + 1) < ε / 4 := by
      have hpos : 0 < α ^ 2 * (S_M + 1) := by positivity
      have hmul := mul_lt_mul_of_pos_left hh_lt_r2 hpos
      have hrhs : α ^ 2 * (S_M + 1) * r₂ = ε / 4 := by
        simp only [r₂]
        have hne : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
        have hne2 : S_M + 1 ≠ 0 := by linarith
        field_simp [hne, hne2]
      linarith
    have h2 : α ^ 2 * |h| * S_M ≤ α ^ 2 * |h| * (S_M + 1) := by
      have : 0 ≤ α ^ 2 * |h| := by positivity
      linarith
    linarith
  have hδ_err : 5 * |α| * δ₀ < ε / 2 := by
    have heq : 5 * |α| * δ₀ = 5 / 12 * ε := by
      simp only [δ₀]
      field_simp [hα_pos.ne']
    linarith
  rw [Real.dist_eq, hslope_split]
  set P := ∑ w ∈ Finset.Icc 1 N,
    h⁻¹ * (a w * (Real.sin ((w : ℝ) * α * (y + h)) - Real.sin ((w : ℝ) * α * y)))
  set Q := ∑ w ∈ Finset.Icc 1 N, a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y)
  set T := ∑' k : ℕ, d (k + (N + 1))
  have htri : |P + T - u'_val| ≤ |P - Q| + |Q - u'_val| + |T| := by
    have heq : P + T - u'_val = (P - Q) + (Q - u'_val) + T := by ring
    rw [heq]
    calc
      |(P - Q) + (Q - u'_val) + T| ≤ |(P - Q) + (Q - u'_val)| + |T| := abs_add_le _ _
      _ ≤ |P - Q| + |Q - u'_val| + |T| := by linarith [abs_add_le (P - Q) (Q - u'_val)]
  linarith

/-- Theorem 13 (`THM:second_der` / `t13`, `main.tex:551-576`): second spatial derivative of the
generalized heat equation solution.

Strictly generalizes the source statement by omitting the redundant pointwise derivative assumption
`[A3]`: pointwise convergence of the second-derivative Fourier sine series (`hA4`) implies
`w² |a_w| → 0` by the Cantor–Lebesgue lemma, which together with `hA1` and `hA2` proves
`HasDerivAt (fun z ↦ u (z, t)) (u' (y, t)) y` for every `y ∈ ℝ`, whence `hA5` yields the second
derivative at `x`. -/
theorem second_deriv_heatSolution_space (f : ℝ → ℝ) (x t c L : ℝ) (u u' u'' : ℝ × ℝ → ℝ)
    (hA1 : ∀ y : ℝ, RealSums (Set.Ici 1) (heatSolutionTerm f y t c L) (u (y, t)))
    (hA2 : ∀ y : ℝ, RealSums (Set.Ici 1) (heatSolutionSpaceDerivTerm f y t c L) (u' (y, t)))
    (hA4 : ∀ y : ℝ, RealSums (Set.Ici 1) (heatSolutionSpaceSecondDerivTerm f y t c L) (u'' (y, t)))
    (hA5 : HasDerivAt (fun y ↦ u' (y, t)) (u'' (x, t)) x) :
    iteratedDeriv 2 (fun y ↦ heatSolution f y t c L) x =
      realInfsum (Set.Ici 1) (heatSolutionSpaceSecondDerivTerm f x t c L) := by
  by_cases hL : L = 0
  · subst hL
    have hcoeff0 : ∀ w : ℕ, fourierSineCoefficient f w 0 = 0 := fun w ↦ by
      simp [fourierSineCoefficient_eq]
    have hsol0 : (fun y : ℝ ↦ heatSolution f y t c 0) = fun _ ↦ 0 := by
      ext y
      rw [heatSolution_eq]
      have ht0 : heatSolutionTerm f y t c 0 = fun _ ↦ 0 := by
        ext w
        simp [heatSolutionTerm_eq, hcoeff0]
      rw [ht0, realInfsum_zero]
    have hrhs0 : heatSolutionSpaceSecondDerivTerm f x t c 0 = fun _ ↦ 0 := by
      ext w
      simp [heatSolutionSpaceSecondDerivTerm_eq, hcoeff0]
    rw [hsol0, hrhs0, realInfsum_zero, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  · set α : ℝ := Real.pi / L
    have hα : α ≠ 0 := div_ne_zero Real.pi_ne_zero hL
    let a : ℕ → ℝ := fun w ↦
      fourierSineCoefficient f w L * Real.exp (-c * ((w : ℝ) * α) ^ 2 * t)
    have hterm_u : ∀ y w, heatSolutionTerm f y t c L w = a w * Real.sin ((w : ℝ) * α * y) := by
      intro y w
      rw [heatSolutionTerm_eq]
      have harg : (w : ℝ) * Real.pi * y / L = (w : ℝ) * α * y := by
        simp only [α]
        ring
      have harg2 : (w : ℝ) * Real.pi / L = (w : ℝ) * α := by
        simp only [α]
        ring
      rw [harg, harg2]
    have hterm_u' : ∀ y w,
        heatSolutionSpaceDerivTerm f y t c L w =
          a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y) := by
      intro y w
      rw [heatSolutionSpaceDerivTerm_eq]
      have harg : (w : ℝ) * Real.pi * y / L = (w : ℝ) * α * y := by
        simp only [α]
        ring
      have harg2 : (w : ℝ) * Real.pi / L = (w : ℝ) * α := by
        simp only [α]
        ring
      rw [harg, harg2]
    have hterm_u'' : ∀ y w,
        heatSolutionSpaceSecondDerivTerm f y t c L w =
          (-(a w * ((w : ℝ) * α) ^ 2)) * Real.sin ((w : ℝ) * (α * y)) := by
      intro y w
      rw [heatSolutionSpaceSecondDerivTerm_eq]
      have harg : (w : ℝ) * Real.pi * y / L = (w : ℝ) * (α * y) := by
        simp only [α]
        ring
      have harg2 : (w : ℝ) * Real.pi / L = (w : ℝ) * α := by
        simp only [α]
        ring
      rw [harg, harg2]
      ring
    have hcl_hyp : ∀ θ : ℝ,
        Tendsto (fun w : ℕ ↦ (-(a w * ((w : ℝ) * α) ^ 2)) * Real.sin ((w : ℝ) * θ))
          atTop (𝓝 0) := by
      intro θ
      have hlim := (hA4 (θ / α)).tendsto_zero_of_Ici_one
      have hfn :
          heatSolutionSpaceSecondDerivTerm f (θ / α) t c L =
            fun w : ℕ ↦ (-(a w * ((w : ℝ) * α) ^ 2)) * Real.sin ((w : ℝ) * θ) := by
        ext w
        rw [hterm_u'', mul_div_cancel₀ θ hα]
      rwa [hfn] at hlim
    have hcl : Tendsto (fun w : ℕ ↦ -(a w * ((w : ℝ) * α) ^ 2)) atTop (𝓝 0) :=
      tendsto_zero_of_forall_tendsto_mul_sin hcl_hyp
    have ha_sq : Tendsto (fun w : ℕ ↦ (w : ℝ) ^ 2 * |a w|) atTop (𝓝 0) := by
      have habs : Tendsto (fun w : ℕ ↦ |-(a w * ((w : ℝ) * α) ^ 2)| / α ^ 2) atTop (𝓝 0) := by
        simpa only [abs_zero, zero_div] using (hcl.abs).div_const (α ^ 2)
      have heq :
          (fun w : ℕ ↦ |-(a w * ((w : ℝ) * α) ^ 2)| / α ^ 2) =
            fun w : ℕ ↦ (w : ℝ) ^ 2 * |a w| := by
        ext w
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ((w : ℝ) * α)), mul_pow]
        have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
        field_simp [hα2]
      rwa [heq] at habs
    have hsum_u_all : ∀ z : ℝ,
        RealSums (Set.Ici 1) (fun w ↦ a w * Real.sin ((w : ℝ) * α * z)) (u (z, t)) := by
      intro z
      refine (hA1 z).congr fun w _ ↦ hterm_u z w
    have hderiv_u : ∀ y : ℝ, HasDerivAt (fun z ↦ u (z, t)) (u' (y, t)) y := by
      intro y
      have hsum_u'_y :
          RealSums (Set.Ici 1) (fun w ↦ a w * ((w : ℝ) * α) * Real.cos ((w : ℝ) * α * y))
            (u' (y, t)) :=
        (hA2 y).congr fun w _ ↦ hterm_u' y w
      exact hasDerivAt_fourierSine_of_sq_mul_tendsto_zero hα ha_sq hsum_u_all hsum_u'_y
    have hsol_eq_u : (fun y : ℝ ↦ heatSolution f y t c L) = fun y ↦ u (y, t) := by
      ext y
      rw [heatSolution_eq, (hA1 y).realInfsum_eq]
    have hfirst_eq : (deriv fun y : ℝ ↦ heatSolution f y t c L) = fun y ↦ u' (y, t) := by
      rw [hsol_eq_u]
      ext y
      exact (hderiv_u y).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst_eq, hA5.deriv, (hA4 x).realInfsum_eq]

/-- Orthogonality evaluation of the Fourier sine coefficients of `f(x) = sin x` on `[0, π]`:
`B_1 = 1` and `B_w = 0` for all `w ≥ 2`. -/
theorem fourierSineCoefficient_sin_pi (w : ℕ) (hw : 1 ≤ w) :
    fourierSineCoefficient Real.sin w Real.pi = if w = 1 then 1 else 0 := by
  rw [fourierSineCoefficient_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : ∀ x : ℝ, (w : ℝ) * Real.pi * x / Real.pi = (w : ℝ) * x := fun x ↦ by
    field_simp [hpi]
  simp only [harg]
  split_ifs with hw1
  · subst hw1
    simp only [Nat.cast_one, one_mul]
    have hint : ∫ x in (0 : ℝ)..Real.pi, Real.sin x * Real.sin x = Real.pi / 2 := by
      let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * x) / 4
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (Real.sin x * Real.sin x) x := by
        intro x _
        have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
        have hmul : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 x := by
          simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
        have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s) / 4) (Real.cos (2 * x) * 2 / 4) x :=
          (hmul.sin).div_const 4
        convert h1.sub h2 using 1
        have hcos : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
          rw [Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq x]
        rw [hcos]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
      simp only [F, Real.sin_two_pi, Real.sin_zero, zero_div, sub_zero, mul_zero]
    rw [hint]
    field_simp [hpi]
  · have hw_gt : 1 < w := by omega
    have hm_ne : ((w : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) < (w : ℝ) := by exact_mod_cast hw_gt
      linarith
    have hp_ne : ((w : ℝ) + 1) ≠ 0 := by positivity
    let F : ℝ → ℝ := fun x ↦
      Real.sin (((w : ℝ) - 1) * x) / (2 * ((w : ℝ) - 1)) -
        Real.sin (((w : ℝ) + 1) * x) / (2 * ((w : ℝ) + 1))
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt F (Real.sin x * Real.sin ((w : ℝ) * x)) x := by
      intro x _
      have hm : HasDerivAt (fun s : ℝ ↦ ((w : ℝ) - 1) * s) ((w : ℝ) - 1) x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((w : ℝ) - 1)
      have hp : HasDerivAt (fun s : ℝ ↦ ((w : ℝ) + 1) * s) ((w : ℝ) + 1) x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ((w : ℝ) + 1)
      have h1 := (hm.sin).div_const (2 * ((w : ℝ) - 1))
      have h2 := (hp.sin).div_const (2 * ((w : ℝ) + 1))
      convert h1.sub h2 using 1
      have hprod :
          Real.cos (x * ((w : ℝ) - 1)) - Real.cos (x * ((w : ℝ) + 1)) =
            2 * (Real.sin x * Real.sin ((w : ℝ) * x)) := by
        have hsub : x * ((w : ℝ) - 1) = (w : ℝ) * x - x := by ring
        have hadd : x * ((w : ℝ) + 1) = (w : ℝ) * x + x := by ring
        rw [hsub, hadd, Real.cos_sub, Real.cos_add]
        ring
      have hcomm1 : ((w : ℝ) - 1) * x = x * ((w : ℝ) - 1) := mul_comm _ _
      have hcomm2 : ((w : ℝ) + 1) * x = x * ((w : ℝ) + 1) := mul_comm _ _
      rw [hcomm1, hcomm2]
      field_simp [hm_ne, hp_ne]
      linarith
    have hint : ∫ x in (0 : ℝ)..Real.pi, Real.sin x * Real.sin ((w : ℝ) * x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
      have hsm : Real.sin (((w : ℝ) - 1) * Real.pi) = 0 := by
        have hcast : ((w : ℝ) - 1) * Real.pi = ((w - 1 : ℕ) : ℝ) * Real.pi := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast, Real.sin_nat_mul_pi]
      have hsp : Real.sin (((w : ℝ) + 1) * Real.pi) = 0 := by
        have hcast : ((w : ℝ) + 1) * Real.pi = ((w + 1 : ℕ) : ℝ) * Real.pi := by
          push_cast
          ring
        rw [hcast, Real.sin_nat_mul_pi]
      simp [F, hsm, hsp]
    rw [hint, mul_zero]

/-- Exact closed-form evaluation of `heatSolution` for `f(x) = sin x`, `L = π`, `c = 1`:
`heatSolution Real.sin x t 1 Real.pi = Real.exp (-t) * Real.sin x` for all `x, t ∈ ℝ`. -/
theorem heatSolution_sin_pi (x t : ℝ) :
    heatSolution Real.sin x t 1 Real.pi = Real.exp (-t) * Real.sin x := by
  rw [heatSolution_eq]
  have hzero : ∀ w > 1, heatSolutionTerm Real.sin x t 1 Real.pi w = 0 := by
    intro w hw
    rw [heatSolutionTerm_eq, fourierSineCoefficient_sin_pi w (by omega)]
    have hne : w ≠ 1 := by omega
    simp [hne]
  have hsum := realSums_of_eq_zero_of_gt (s := Set.Ici 1) hzero
  rw [hsum.realInfsum_eq, sum_range_succ_indicator_Ici_one]
  simp only [Finset.Icc_self, Finset.sum_singleton, heatSolutionTerm_eq,
    fourierSineCoefficient_sin_pi 1 le_rfl, ↓reduceIte, Nat.cast_one, one_mul,
    div_self Real.pi_ne_zero, one_pow, neg_one_mul,
    mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- Non-degenerate joint-hypothesis non-vacuity witness for Theorems 10–13 on the exact single
Fourier mode `f(x) = sin x`, `L = π`, `c = 1`, `u(x, t) = exp (-t) * sin x`: all hypotheses of
Theorems 10, 11, 12, and 13 hold simultaneously (even globally for all `(x, t) ∈ ℝ × ℝ`), and the
solution is strictly non-zero at `(π / 2, 1)`. -/
theorem heatSolution_joint_nonvacuity_witness :
    ∃ (f : ℝ → ℝ) (c L : ℝ) (u u_t u_x u_xx : ℝ × ℝ → ℝ),
      0 < L ∧ 0 < c ∧
      IntervalIntegrable f volume 0 L ∧
      (∀ x t, RealSums (Set.Ici 1) (heatSolutionTerm f x t c L) (u (x, t))) ∧
      (∀ x t, RealSums (Set.Ici 1) (heatSolutionTimeDerivTerm f x t c L) (u_t (x, t))) ∧
      (∀ x t, RealSums (Set.Ici 1) (heatSolutionSpaceDerivTerm f x t c L) (u_x (x, t))) ∧
      (∀ x t, RealSums (Set.Ici 1) (heatSolutionSpaceSecondDerivTerm f x t c L) (u_xx (x, t))) ∧
      (∀ x t, HasDerivAt (fun τ ↦ u (x, τ)) (u_t (x, t)) t) ∧
      (∀ x t, HasDerivAt (fun y ↦ u (y, t)) (u_x (x, t)) x) ∧
      (∀ x t, HasDerivAt (fun y ↦ u_x (y, t)) (u_xx (x, t)) x) ∧
      heatSolution f (Real.pi / 2) 1 c L ≠ 0 := by
  refine ⟨Real.sin, 1, Real.pi,
    fun p ↦ Real.exp (-p.2) * Real.sin p.1,
    fun p ↦ -Real.exp (-p.2) * Real.sin p.1,
    fun p ↦ Real.exp (-p.2) * Real.cos p.1,
    fun p ↦ -Real.exp (-p.2) * Real.sin p.1,
    Real.pi_pos, one_pos, Continuous.intervalIntegrable Real.continuous_sin 0 Real.pi,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t
    have hzero : ∀ w > 1, heatSolutionTerm Real.sin x t 1 Real.pi w = 0 := fun w hw ↦ by
      rw [heatSolutionTerm_eq, fourierSineCoefficient_sin_pi w (by omega)]
      simp [show w ≠ 1 by omega]
    have hsum := realSums_of_eq_zero_of_gt (s := Set.Ici 1) hzero
    rw [sum_range_succ_indicator_Ici_one, Finset.Icc_self, Finset.sum_singleton] at hsum
    convert hsum using 1
    simp [heatSolutionTerm_eq, fourierSineCoefficient_sin_pi 1 le_rfl,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  · intro x t
    have hzero : ∀ w > 1, heatSolutionTimeDerivTerm Real.sin x t 1 Real.pi w = 0 := fun w hw ↦ by
      rw [heatSolutionTimeDerivTerm_eq, fourierSineCoefficient_sin_pi w (by omega)]
      simp [show w ≠ 1 by omega]
    have hsum := realSums_of_eq_zero_of_gt (s := Set.Ici 1) hzero
    rw [sum_range_succ_indicator_Ici_one, Finset.Icc_self, Finset.sum_singleton] at hsum
    convert hsum using 1
    simp [heatSolutionTimeDerivTerm_eq, fourierSineCoefficient_sin_pi 1 le_rfl,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  · intro x t
    have hzero : ∀ w > 1, heatSolutionSpaceDerivTerm Real.sin x t 1 Real.pi w = 0 := fun w hw ↦ by
      rw [heatSolutionSpaceDerivTerm_eq, fourierSineCoefficient_sin_pi w (by omega)]
      simp [show w ≠ 1 by omega]
    have hsum := realSums_of_eq_zero_of_gt (s := Set.Ici 1) hzero
    rw [sum_range_succ_indicator_Ici_one, Finset.Icc_self, Finset.sum_singleton] at hsum
    convert hsum using 1
    simp [heatSolutionSpaceDerivTerm_eq, fourierSineCoefficient_sin_pi 1 le_rfl,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  · intro x t
    have hzero : ∀ w > 1, heatSolutionSpaceSecondDerivTerm Real.sin x t 1 Real.pi w = 0 :=
      fun w hw ↦ by
        rw [heatSolutionSpaceSecondDerivTerm_eq, fourierSineCoefficient_sin_pi w (by omega)]
        simp [show w ≠ 1 by omega]
    have hsum := realSums_of_eq_zero_of_gt (s := Set.Ici 1) hzero
    rw [sum_range_succ_indicator_Ici_one, Finset.Icc_self, Finset.sum_singleton] at hsum
    convert hsum using 1
    simp [heatSolutionSpaceSecondDerivTerm_eq, fourierSineCoefficient_sin_pi 1 le_rfl,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  · intro x t
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id' t).neg.exp
    convert h1.mul_const (Real.sin x) using 1
    ring
  · intro x t
    exact (Real.hasDerivAt_sin x).const_mul (Real.exp (-t))
  · intro x t
    convert (Real.hasDerivAt_cos x).const_mul (Real.exp (-t)) using 1
    ring
  · rw [heatSolution_sin_pi, Real.sin_pi_div_two, mul_one]
    exact (Real.exp_pos (-1)).ne'

/-- Non-degenerate infinite-series witness on constant initial profile `f(x) = 1` on `[0, π]`:
`fourierSineCoefficient (fun _ ↦ 1) 1 Real.pi = 4 / Real.pi ≠ 0`, and for every `t > 0` and
`x ∈ ℝ`, `heatSolution` converges, satisfies the heat equation, and obeys both boundary
conditions. -/
theorem heatSolution_const_one_witness (x t : ℝ) (ht : 0 < t) :
    fourierSineCoefficient (fun _ ↦ (1 : ℝ)) 1 Real.pi = 4 / Real.pi ∧
      RealSums (Set.Ici 1) (heatSolutionTerm (fun _ ↦ 1) x t 1 Real.pi)
        (heatSolution (fun _ ↦ 1) x t 1 Real.pi) ∧
      HeatEquation (fun p ↦ heatSolution (fun _ ↦ 1) p.1 p.2 1 Real.pi) (x, t) 1 ∧
      heatSolution (fun _ ↦ 1) 0 t 1 Real.pi = 0 ∧
      heatSolution (fun _ ↦ 1) Real.pi t 1 Real.pi = 0 := by
  have hint : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 Real.pi :=
    intervalIntegrable_const
  refine ⟨?_,
    convergence_heatSolution _ x 1 Real.pi t Real.pi_pos ht one_pos hint,
    heatEquation_heatSolution _ x Real.pi_pos ht one_pos hint,
    heatSolution_left_boundary _ t 1 Real.pi,
    heatSolution_right_boundary _ t 1 Real.pi Real.pi_ne_zero⟩
  rw [fourierSineCoefficient_eq]
  have harg : ∀ y : ℝ, ((1 : ℕ) : ℝ) * Real.pi * y / Real.pi = y := fun y ↦ by
    simp only [Nat.cast_one, one_mul, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  simp only [one_mul, harg]
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ ↦ -Real.cos s) (Real.sin y) y := fun y _ ↦ by
    simpa only [neg_neg] using (Real.hasDerivAt_cos y).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable Real.continuous_sin 0 Real.pi)]
  simp only [Real.cos_pi, Real.cos_zero]
  ring

end Papers.arxiv_2208_06642

end
