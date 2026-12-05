module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.LinearTrunc2D
import Mathlib.Analysis.Calculus.Taylor

/-!
# Section 2 (Remark I) & Section 3: CFL Stability, 9-Point Stencil, and Optimal Convergence

Formalizes Section 2 Remark (I) and Section 3 of `arXiv:2205.05864v1` under standard Lean axioms:

* Pure-diffusion local truncation error bounds for `\eqref{2Deqn5}` (`pureDiffLocalTruncErr2D`)
  and global second-order `O(τ + h_x^2 + h_y^2)` local truncation error bounds for the classical
  explicit Euler schemes `\eqref{2Deqn6}` and `\eqref{2Deqn8}` (`classicalLocalTruncErr2D`,
  `constConvClassicalLocalTruncErr2D`).
* Section 3 CFL stability conditions (`CFL2DConstConv` for `\eqref{CFL_cond}`, `CFL2DPureDiff`
  for `\eqref{CFL_cond1}`, and `ClassicalCFL2D`) and strict region improvement over
  `r_x + r_y ≤ 1/2`.
* Nine-point stencil decomposition `\eqref{2Deqn7bb}` (`stencilWeights9`, `constConv_stencil9_eq`,
  `stencilWeights9_sum`, `stencilWeights9_nonneg`) and `erratum3_counterexample` documenting the
  reciprocal-`r_x^2`/`r_y^2` typo in lines 349–351.
* Discrete maximum-norm a priori estimate (`thm1_apriori_estimate_2D_constConv`, ),
  optimal convergence rate `thm2_convergence_2D_constConv` with uniform constant
  `c₁`, and pure-diffusion specializations (`apriori_estimate_2D_pureDiff`,
  `convergence_2D_pureDiff`).

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 2 Remark (I) (lines 250–276, 293–306)
  and Section 3 (lines 309–399), `arXiv:2205.05864v1`.

## Formalization notes

See `Papers/arxiv_2205_05864/README.md` (`## Formalization Notes`, Note 3, lines 349--351).
-/

public section

namespace Papers.arxiv_2205_05864

open Set

/-! ### 1. Pure-Diffusion and Classical Explicit Euler Local Truncation Errors -/

/-- Local truncation error of the pure-diffusion corrected scheme `\eqref{2Deqn5a}`. -/
noncomputable def pureDiffLocalTruncErr2D (L₁ R₁ L₂ R₂ T a b : ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
    pureDiffCorrectedScheme2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k
      (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij

theorem pureDiffLocalTruncErr2D_def (L₁ R₁ L₂ R₂ T a b : ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) :
    pureDiffLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f u m₁ m₂ n k = fun ij ↦
      δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
        pureDiffCorrectedScheme2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k
          (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij := by rfl

/-- Exact equality between `pureDiffLocalTruncErr2D` and `constLocalTruncErr2D` at
`c₀ = d₀ = 0`. -/
theorem pureDiffLocalTruncErr2D_eq_const_zero (L₁ R₁ L₂ R₂ T a b : ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) :
    pureDiffLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f u m₁ m₂ n k ij =
      constLocalTruncErr2D L₁ R₁ L₂ R₂ T a b 0 0 f u m₁ m₂ n k ij := by
  rw [pureDiffLocalTruncErr2D_def, constLocalTruncErr2D_def]
  dsimp only
  rw [pureDiffCorrectedScheme2D_def, constConvCorrectedScheme2D_def,
    constConvSource2D_def, correctedSource2D_def, pureDiffSource2D_def]
  dsimp only
  ring

/-- Fourth-order local truncation error for the pure-diffusion scheme `\eqref{2Deqn5}` when
$r_x = r_y = 1/6$. -/
theorem pureDiffLocalTruncErr2D_order4 {L₁ R₁ L₂ R₂ T a b : ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hpde : SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b 0 0 f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 →
      stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6 →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        |pureDiffLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f u m₁ m₂ n k ij| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 + gridStep L₂ R₂ m₂ ^ 4) := by
  obtain ⟨C, hC0, h⟩ := constLocalTruncErr2D_order4 h₁ h₂ hT hu hf hpde
  exact ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij ↦ by
    rw [pureDiffLocalTruncErr2D_eq_const_zero]
    exact h m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij⟩

/-- Second-order local truncation error for the pure-diffusion scheme `\eqref{2Deqn5}` when
$r_x, r_y \le R_{\max}$. -/
theorem pureDiffLocalTruncErr2D_order2 {L₁ R₁ L₂ R₂ T a b Rmax : ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (ha : 0 < a) (hb : 0 < b) (hu : MemC664 L₁ R₁ L₂ R₂ T u)
    (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hpde : SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b 0 0 f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n →
      stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁) ≤ Rmax →
      stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂) ≤ Rmax →
      ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        |pureDiffLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f u m₁ m₂ n k ij| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  obtain ⟨C, hC0, h⟩ := constLocalTruncErr2D_order2 (Rmax := Rmax) h₁ h₂ hT ha hb hu hf hpde
  exact ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij ↦ by
    rw [pureDiffLocalTruncErr2D_eq_const_zero]
    exact h m₁ m₂ n hm₁ hm₂ hn hrx hry k hk ij hij⟩

/-- Local truncation error of the classical pure-diffusion explicit Euler scheme
`\eqref{2Deqn6a}`. -/
noncomputable def classicalLocalTruncErr2D (L₁ R₁ L₂ R₂ T a b : ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
    classicalEuler2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k
      (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij

theorem classicalLocalTruncErr2D_def (L₁ R₁ L₂ R₂ T a b : ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) :
    classicalLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f u m₁ m₂ n k = fun ij ↦
      δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
        classicalEuler2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n k
          (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij := by rfl

/-- Local truncation error of the classical constant-convection Euler scheme `\eqref{2Deqn8a}`. -/
noncomputable def constConvClassicalLocalTruncErr2D (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
    constConvClassicalEuler2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k
      (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij

theorem constConvClassicalLocalTruncErr2D_def (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f u : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) :
    constConvClassicalLocalTruncErr2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u m₁ m₂ n k = fun ij ↦
      δtFwd (tauStep T n) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) k ij -
        constConvClassicalEuler2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k
          (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) ij := by rfl

private lemma gridCoord_shift_pair' {L R : ℝ} (m : ℕ) (i : ℤ) :
    gridCoord L R m (i - 1) = gridCoord L R m i - gridStep L R m ∧
      gridCoord L R m (i + 1) = gridCoord L R m i + gridStep L R m :=
  ⟨by rw [show (i - 1 : ℤ) = i + (-1 : ℤ) by ring, gridCoord_add_int]; simp; ring,
   by rw [show (i + 1 : ℤ) = i + (1 : ℤ) by ring, gridCoord_add_int]; simp⟩

private lemma abs_mul_le_of' {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

/-- Global first-order in time, second-order in space local truncation error
$O(\tau + h_x^2 + h_y^2)$ for the classical explicit Euler scheme `\eqref{2Deqn8}`. -/
theorem constConvClassicalLocalTruncErr2D_order2 {L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 4 4 2 u)
    (hf : ContinuousOn (Function.uncurry f) (closedCylinder2D L₁ R₁ L₂ R₂ T))
    (hpde : SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
      |constConvClassicalLocalTruncErr2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u m₁ m₂ n k ij| ≤
        C * (tauStep T n + gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have wb := fun ds hx hy ht ↦ wordDeriv2D_bound hu ds hx hy ht
  obtain ⟨Mt2, hMt2_0, hMt2⟩ := wb [.t, .t] (by decide) (by decide) (by decide)
  obtain ⟨Mx4, hMx4_0, hMx4⟩ := wb [.x, .x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My4, hMy4_0, hMy4⟩ := wb [.y, .y, .y, .y] (by decide) (by decide) (by decide)
  obtain ⟨Mx3, hMx3_0, hMx3⟩ := wb [.x, .x, .x] (by decide) (by decide) (by decide)
  obtain ⟨My3, hMy3_0, hMy3⟩ := wb [.y, .y, .y] (by decide) (by decide) (by decide)
  let C := Mt2 + |a| * (Mx4 / 3) + |b| * (My4 / 3) + |c₀| * (Mx3 / 2) + |d₀| * (My3 / 2)
  have hpde_cl := satisfiesLinearPDE2D_on_closedCylinder2D h₁ h₂ hT
    (memSmooth2D_mono hu (by decide) (by decide) (by decide))
    continuousOn_const continuousOn_const hf (satisfiesConstLinearPDE2D_iff.mp hpde)
  refine ⟨C, by positivity, ?_⟩
  rintro m₁ m₂ n hm₁ hm₂ hn k hk ⟨i, j⟩ hij
  have hij' := mem_omega2D_iff.mp hij
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂
  set τ := tauStep T n; set t := gridTime T n k
  have hhx : 0 < hx := gridStep_pos h₁ hm₁
  have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hτ : 0 < τ := tauStep_pos hT hn
  obtain ⟨hxm, hx0, hxp⟩ := interior_gridCoord_triple h₁.le hij'.1.1 hij'.1.2
  obtain ⟨hym, hy0, hyp⟩ := interior_gridCoord_triple h₂.le hij'.2.1 hij'.2.2
  have ht0 : t ∈ Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
  have ht1 : t + τ ∈ Icc 0 T := by rw [← gridTime_succ]; exact gridTime_mem_Icc hT.le hn hk
  obtain ⟨hm1, hp1⟩ := gridCoord_shift_pair' (L := L₁) (R := R₁) m₁ i
  obtain ⟨hm2, hp2⟩ := gridCoord_shift_pair' (L := L₂) (R := R₂) m₂ j
  have memC : ∀ {s r w : ℝ}, s ∈ Icc L₁ R₁ → r ∈ Icc L₂ R₂ → w ∈ Icc 0 T →
      ((s, r), w) ∈ closedCylinder2D L₁ R₁ L₂ R₂ T :=
    fun hs hr hw ↦ mem_closedCylinder2D_iff.mpr ⟨⟨hs, hr⟩, hw⟩
  have hst := memSmooth2D_contDiffOn_t hT hu (ds := []) (m := 2)
    (by simp) (by simp) (by simp) hx0 hy0
  have hsx := memSmooth2D_contDiffOn_x h₁ hu (ds := []) (m := 4)
    (by simp) (by simp) (by simp) hy0 ht0
  have hsy := memSmooth2D_contDiffOn_y h₂ hu (ds := []) (m := 4)
    (by simp) (by simp) (by simp) hx0 ht0
  have hdt_tay := taylor_eval_shift_bound (n := 1) hst.1 (fun s hs ↦ by
    rw [hst.2 2 (by decide) s hs]; exact hMt2 ((x, y), s) (memC hx0 hy0 hs)) ht0 ht1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    add_sub_cancel_left, iteratedDerivWithin_zero, one_mul, mul_one,
    abs_of_pos hτ, div_one] at hdt_tay
  have hdt : |(u (x, y) (t + τ) - u (x, y) t) / τ -
      wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u (x, y) t| ≤ Mt2 * τ := by
    have hst1 := hst.2 1 (by decide) t ht0
    simp only [List.replicate_one, List.append_nil, wordDeriv2D_nil] at hst1
    have hdiff : (u (x, y) (t + τ) - u (x, y) t) / τ -
        wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u (x, y) t =
        (u (x, y) (t + τ) - (u (x, y) t +
          iteratedDerivWithin 1 (fun s ↦ u (x, y) s) (Icc 0 T) t * τ)) / τ := by
      dsimp only [x, y]
      rw [hst1]
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]
    calc |u (x, y) (t + τ) - (u (x, y) t + _)| ≤ Mt2 * τ ^ 2 := by
          simpa only [wordDeriv2D_nil, x, y] using hdt_tay
      _ = Mt2 * τ * τ := by ring
  have hdx := centeredSecondDiff_order2_bound hhx hxm hx0 hxp hsx.1 fun s hs ↦ by
    rw [hsx.2 4 (by decide) s hs]; exact hMx4 ((s, y), t) (memC hs hy0 ht0)
  have hdy := centeredSecondDiff_order2_bound hhy hym hy0 hyp hsy.1 fun s hs ↦ by
    rw [hsy.2 4 (by decide) s hs]; exact hMy4 ((x, s), t) (memC hx0 hs ht0)
  have hdx1 := centeredFirstDiff_order2_bound hhx hxm hx0 hxp (hsx.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsx.2 3 (by decide) s hs]; exact hMx3 ((s, y), t) (memC hs hy0 ht0)
  have hdy1 := centeredFirstDiff_order2_bound hhy hym hy0 hyp (hsy.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsy.2 3 (by decide) s hs]; exact hMy3 ((x, s), t) (memC hx0 hs ht0)
  rw [hsx.2 2 (by decide) x hx0] at hdx
  rw [hsy.2 2 (by decide) y hy0] at hdy
  rw [hsx.2 1 (by decide) x hx0] at hdx1
  rw [hsy.2 1 (by decide) y hy0] at hdy1
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
    wordDeriv2D_nil] at hdx hdy hdx1 hdy1
  have hp := hpde_cl ((x, y), t) (memC hx0 hy0 ht0)
  dsimp only at hp
  set U := sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u
  have hid : constConvClassicalLocalTruncErr2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u m₁ m₂ n k (i, j) =
      (δtFwd τ U k (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u (x, y) t) -
      a * (δxSq hx (U k) (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u (x, y) t) -
      b * (δySq hy (U k) (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u (x, y) t) -
      c₀ * (ΔxCentered hx (U k) (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (x, y) t) -
      d₀ * (ΔyCentered hy (U k) (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, y) t) := by
    rw [constConvClassicalLocalTruncErr2D_def]
    dsimp only
    rw [constConvClassicalEuler2D_def]
    dsimp only
    rw [show gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ (i, j) = (x, y) from gridPoint2D_def ..]
    rw [hp]
    ring
  have e0 : |δtFwd τ U k (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.t] u (x, y) t| ≤ Mt2 * τ := by
    simpa only [δtFwd_apply, U, sampleGrid2D_apply, gridPoint2D_def, gridTime_succ,
      x, y, t] using hdt
  have e1 : |a * (δxSq hx (U k) (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x] u (x, y) t)| ≤
      |a| * (Mx4 / 3) * hx ^ 2 := by
    have h := abs_mul_le_of' (le_refl |a|) hdx
    simpa only [δxSq_apply, U, sampleGrid2D_apply, gridPoint2D_def, hm1, hp1, hx, x, y, t,
      mul_assoc] using h
  have e2 : |b * (δySq hy (U k) (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y] u (x, y) t)| ≤
      |b| * (My4 / 3) * hy ^ 2 := by
    have h := abs_mul_le_of' (le_refl |b|) hdy
    simpa only [δySq_apply, U, sampleGrid2D_apply, gridPoint2D_def, hm2, hp2, hy, x, y, t,
      mul_assoc] using h
  have e3 : |c₀ * (ΔxCentered hx (U k) (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (x, y) t)| ≤
      |c₀| * (Mx3 / 2) * hx ^ 2 := by
    have h := abs_mul_le_of' (le_refl |c₀|) hdx1
    simpa only [ΔxCentered_apply, U, sampleGrid2D_apply, gridPoint2D_def, hm1, hp1, hx, x, y, t,
      mul_assoc] using h
  have e4 : |d₀ * (ΔyCentered hy (U k) (i, j) - wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, y) t)| ≤
      |d₀| * (My3 / 2) * hy ^ 2 := by
    have h := abs_mul_le_of' (le_refl |d₀|) hdy1
    simpa only [ΔyCentered_apply, U, sampleGrid2D_apply, gridPoint2D_def, hm2, hp2, hy, x, y, t,
      mul_assoc] using h
  have htri : ∀ x₀ x₁ x₂ x₃ x₄ : ℝ,
      |x₀ - x₁ - x₂ - x₃ - x₄| ≤ |x₀| + |x₁| + |x₂| + |x₃| + |x₄| := fun x₀ x₁ x₂ x₃ x₄ ↦ by
    have h1 := abs_sub (x₀ - x₁ - x₂ - x₃) x₄
    have h2 := abs_sub (x₀ - x₁ - x₂) x₃
    have h3 := abs_sub (x₀ - x₁) x₂
    have h4 := abs_sub x₀ x₁
    linarith
  have hm0 : Mt2 ≤ C := by dsimp only [C]; linarith [show 0 ≤ |a| * (Mx4 / 3) +
    |b| * (My4 / 3) + |c₀| * (Mx3 / 2) + |d₀| * (My3 / 2) by positivity]
  have hx_c : |a| * (Mx4 / 3) + |c₀| * (Mx3 / 2) ≤ C := by
    dsimp only [C]; linarith [show 0 ≤ Mt2 + |b| * (My4 / 3) + |d₀| * (My3 / 2) by positivity]
  have hy_c : |b| * (My4 / 3) + |d₀| * (My3 / 2) ≤ C := by
    dsimp only [C]; linarith [show 0 ≤ Mt2 + |a| * (Mx4 / 3) + |c₀| * (Mx3 / 2) by positivity]
  have s0 := mul_le_mul_of_nonneg_right hm0 hτ.le
  have s1 := mul_le_mul_of_nonneg_right hx_c (sq_nonneg hx)
  have s2 := mul_le_mul_of_nonneg_right hy_c (sq_nonneg hy)
  have hsum : Mt2 * τ + |a| * (Mx4 / 3) * hx ^ 2 + |b| * (My4 / 3) * hy ^ 2 +
      |c₀| * (Mx3 / 2) * hx ^ 2 + |d₀| * (My3 / 2) * hy ^ 2 ≤
      C * (τ + hx ^ 2 + hy ^ 2) := by
    calc Mt2 * τ + |a| * (Mx4 / 3) * hx ^ 2 + |b| * (My4 / 3) * hy ^ 2 +
          |c₀| * (Mx3 / 2) * hx ^ 2 + |d₀| * (My3 / 2) * hy ^ 2
        = Mt2 * τ + (|a| * (Mx4 / 3) + |c₀| * (Mx3 / 2)) * hx ^ 2 +
          (|b| * (My4 / 3) + |d₀| * (My3 / 2)) * hy ^ 2 := by ring
      _ ≤ C * τ + C * hx ^ 2 + C * hy ^ 2 := add_le_add (add_le_add s0 s1) s2
      _ = C * (τ + hx ^ 2 + hy ^ 2) := by ring
  rw [hid]
  refine (htri _ _ _ _ _).trans ?_
  linarith only [e0, e1, e2, e3, e4, hsum]

/-- Global first-order in time, second-order in space local truncation error
$O(\tau + h_x^2 + h_y^2)$ for the classical pure-diffusion explicit Euler scheme
`\eqref{2Deqn6}`. -/
theorem classicalLocalTruncErr2D_order2 {L₁ R₁ L₂ R₂ T a b : ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 4 4 2 u)
    (hf : ContinuousOn (Function.uncurry f) (closedCylinder2D L₁ R₁ L₂ R₂ T))
    (hpde : SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b 0 0 f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
      |classicalLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f u m₁ m₂ n k ij| ≤
        C * (tauStep T n + gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  obtain ⟨C, hC0, h⟩ := constConvClassicalLocalTruncErr2D_order2 h₁ h₂ hT hu hf hpde
  refine ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn k hk ij hij ↦ ?_⟩
  have heq : classicalLocalTruncErr2D L₁ R₁ L₂ R₂ T a b f u m₁ m₂ n k ij =
      constConvClassicalLocalTruncErr2D L₁ R₁ L₂ R₂ T a b 0 0 f u m₁ m₂ n k ij := by
    rw [classicalLocalTruncErr2D_def, constConvClassicalLocalTruncErr2D_def]
    dsimp only
    rw [classicalEuler2D_def, constConvClassicalEuler2D_def]
    dsimp only
    ring
  rw [heq]
  exact h m₁ m₂ n hm₁ hm₂ hn k hk ij hij

/-! ### 2. Section 3 CFL Conditions and Stability Region Comparison -/

/-- CFL stability condition `\eqref{CFL_cond}` for the constant-convection scheme
`\eqref{2Deqn7}`. -/
noncomputable def CFL2DConstConv (hx hy τ a b c₀ d₀ : ℝ) : Prop :=
  let rx := stepRatio a τ hx
  let ry := stepRatio b τ hy
  let S := Real.sqrt ((1 - 2 * rx) * (1 - 2 * ry) / 2)
  max rx ry ≤ 1 / 2 ∧ |c₀| * hx ≤ a * min 2 (S / rx) ∧ |d₀| * hy ≤ b * min 2 (S / ry)

theorem cfl2DConstConv_def (hx hy τ a b c₀ d₀ : ℝ) :
    CFL2DConstConv hx hy τ a b c₀ d₀ =
      (let rx := stepRatio a τ hx
       let ry := stepRatio b τ hy
       let S := Real.sqrt ((1 - 2 * rx) * (1 - 2 * ry) / 2)
       max rx ry ≤ 1 / 2 ∧ |c₀| * hx ≤ a * min 2 (S / rx) ∧
         |d₀| * hy ≤ b * min 2 (S / ry)) := by rfl

/-- CFL stability condition `\eqref{CFL_cond1}` for the pure-diffusion corrected scheme
`\eqref{2Deqn5}`. -/
def CFL2DPureDiff (rx ry : ℝ) : Prop :=
  max rx ry ≤ 1 / 2

theorem cfl2DPureDiff_def (rx ry : ℝ) :
    CFL2DPureDiff rx ry = (max rx ry ≤ 1 / 2) := by rfl

@[simp]
theorem cfl2DPureDiff_iff {rx ry : ℝ} :
    CFL2DPureDiff rx ry ↔ max rx ry ≤ 1 / 2 := by rfl

/-- Classical explicit Euler 2D CFL stability condition $r_x + r_y \le 1/2$ for
`\eqref{2Deqn6}`. -/
def ClassicalCFL2D (rx ry : ℝ) : Prop :=
  rx + ry ≤ 1 / 2

theorem classicalCFL2D_def (rx ry : ℝ) :
    ClassicalCFL2D rx ry = (rx + ry ≤ 1 / 2) := by rfl

@[simp]
theorem classicalCFL2D_iff {rx ry : ℝ} :
    ClassicalCFL2D rx ry ↔ rx + ry ≤ 1 / 2 := by rfl

/-- When $c_0 = d_0 = 0$ and $a, b, \tau \ge 0$, `CFL2DPureDiff` implies `CFL2DConstConv`. -/
theorem cfl2DConstConv_of_pureDiff {hx hy τ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hτ : 0 ≤ τ)
    (h : CFL2DPureDiff (stepRatio a τ hx) (stepRatio b τ hy)) :
    CFL2DConstConv hx hy τ a b 0 0 := by
  rw [cfl2DConstConv_def]
  rw [cfl2DPureDiff_iff] at h
  have hrx : 0 ≤ stepRatio a τ hx := by rw [stepRatio_def]; positivity
  have hry : 0 ≤ stepRatio b τ hy := by rw [stepRatio_def]; positivity
  have hS : 0 ≤ Real.sqrt ((1 - 2 * stepRatio a τ hx) * (1 - 2 * stepRatio b τ hy) / 2) :=
    Real.sqrt_nonneg _
  refine ⟨h, ?_, ?_⟩
  · simpa using mul_nonneg ha (le_min (by norm_num) (div_nonneg hS hrx))
  · simpa using mul_nonneg hb (le_min (by norm_num) (div_nonneg hS hry))

/-- For nonnegative parabolic mesh ratios, `ClassicalCFL2D` implies `CFL2DPureDiff`. -/
theorem classicalCFL2D_imp_cfl2DPureDiff {rx ry : ℝ} (hrx : 0 ≤ rx) (hry : 0 ≤ ry)
    (h : ClassicalCFL2D rx ry) : CFL2DPureDiff rx ry := by
  rw [classicalCFL2D_iff] at h
  rw [cfl2DPureDiff_iff]
  exact max_le (by linarith) (by linarith)

/-- Strict improvement of the corrected pure-diffusion CFL square over the classical simplex:
$(r_x, r_y) = (1/2, 1/2)$ satisfies `CFL2DPureDiff` while violating `ClassicalCFL2D`. -/
theorem cfl2DPureDiff_not_classical_witness :
    CFL2DPureDiff (1 / 2) (1 / 2) ∧ ¬ ClassicalCFL2D (1 / 2) (1 / 2) := by
  norm_num [CFL2DPureDiff, ClassicalCFL2D]

/-! ### 3. Nine-Point Stencil Decomposition `\eqref{2Deqn7bb}` and Erratum 3 -/

/-- Purely spatial interior discrete operator of `\eqref{2Deqn7a}` (without source `r_{ij}^k`). -/
noncomputable def constConvCorrectedOp2D (hx hy τ a b c₀ d₀ : ℝ) (w : ℤ × ℤ → ℝ)
    (ij : ℤ × ℤ) : ℝ :=
  (a + (τ / 2) * c₀ ^ 2) * δxSq hx w ij + (b + (τ / 2) * d₀ ^ 2) * δySq hy w ij +
    c₀ * ΔxCentered hx w ij + d₀ * ΔyCentered hy w ij +
    τ * c₀ * d₀ * ΔxCentered hx (fun p ↦ ΔyCentered hy w p) ij +
    τ * (a * b * δxSq hx (fun p ↦ δySq hy w p) ij +
      a * d₀ * δxSq hx (fun p ↦ ΔyCentered hy w p) ij +
      b * c₀ * δySq hy (fun p ↦ ΔxCentered hx w p) ij)

theorem constConvCorrectedOp2D_def (hx hy τ a b c₀ d₀ : ℝ) (w : ℤ × ℤ → ℝ) :
    constConvCorrectedOp2D hx hy τ a b c₀ d₀ w = fun ij ↦
      (a + (τ / 2) * c₀ ^ 2) * δxSq hx w ij + (b + (τ / 2) * d₀ ^ 2) * δySq hy w ij +
        c₀ * ΔxCentered hx w ij + d₀ * ΔyCentered hy w ij +
        τ * c₀ * d₀ * ΔxCentered hx (fun p ↦ ΔyCentered hy w p) ij +
        τ * (a * b * δxSq hx (fun p ↦ δySq hy w p) ij +
          a * d₀ * δxSq hx (fun p ↦ ΔyCentered hy w p) ij +
          b * c₀ * δySq hy (fun p ↦ ΔxCentered hx w p) ij) := by rfl

/-- Decomposition of `constConvCorrectedScheme2D` into `constConvCorrectedOp2D` plus
`constConvSource2D`. -/
theorem constConvCorrectedScheme2D_eq_op_add_source (L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ)
    (f : (ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    constConvCorrectedScheme2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k w ij =
      constConvCorrectedOp2D (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (tauStep T n)
        a b c₀ d₀ w ij +
        constConvSource2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n k ij := by
  rw [constConvCorrectedScheme2D_def, constConvCorrectedOp2D_def]

/-- Linearity (subtraction compatibility) of `constConvCorrectedOp2D`. -/
theorem constConvCorrectedOp2D_sub (hx hy τ a b c₀ d₀ : ℝ) (u v : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    constConvCorrectedOp2D hx hy τ a b c₀ d₀ (fun p ↦ u p - v p) ij =
      constConvCorrectedOp2D hx hy τ a b c₀ d₀ u ij -
        constConvCorrectedOp2D hx hy τ a b c₀ d₀ v ij := by
  simp only [constConvCorrectedOp2D_def, δxSq_sub, δySq_sub, ΔxCentered_sub, ΔyCentered_sub]
  ring

/-- Repaired nine-point stencil weights `S₁..S₉` and offsets for `\eqref{2Deqn7bb}`
(with `r_x^2`, `r_y^2` in the numerators of `S₁..S₄`). -/
noncomputable def stencilWeights9 (hx hy τ a b c₀ d₀ : ℝ) : List (ℝ × (ℤ × ℤ)) :=
  let rx := stepRatio a τ hx
  let ry := stepRatio b τ hy
  let sx := c₀ * hx / (2 * a)
  let sy := d₀ * hy / (2 * b)
  let cx := c₀ ^ 2 * rx ^ 2 * hx ^ 2 / (2 * a ^ 2)
  let cy := d₀ ^ 2 * ry ^ 2 * hy ^ 2 / (2 * b ^ 2)
  [ ((1 - 2 * ry) * (1 + sx) * rx + cx, (1, 0))
  , ((1 - 2 * ry) * (1 - sx) * rx + cx, (-1, 0))
  , ((1 - 2 * rx) * (1 + sy) * ry + cy, (0, 1))
  , ((1 - 2 * rx) * (1 - sy) * ry + cy, (0, -1))
  , ((1 - 2 * rx) * (1 - 2 * ry) - 2 * cx - 2 * cy, (0, 0))
  , ((1 + sx) * (1 + sy) * rx * ry, (1, 1))
  , ((1 + sx) * (1 - sy) * rx * ry, (1, -1))
  , ((1 - sx) * (1 + sy) * rx * ry, (-1, 1))
  , ((1 - sx) * (1 - sy) * rx * ry, (-1, -1)) ]

theorem stencilWeights9_def (hx hy τ a b c₀ d₀ : ℝ) :
    stencilWeights9 hx hy τ a b c₀ d₀ =
      let rx := stepRatio a τ hx
      let ry := stepRatio b τ hy
      let sx := c₀ * hx / (2 * a)
      let sy := d₀ * hy / (2 * b)
      let cx := c₀ ^ 2 * rx ^ 2 * hx ^ 2 / (2 * a ^ 2)
      let cy := d₀ ^ 2 * ry ^ 2 * hy ^ 2 / (2 * b ^ 2)
      [ ((1 - 2 * ry) * (1 + sx) * rx + cx, (1, 0))
      , ((1 - 2 * ry) * (1 - sx) * rx + cx, (-1, 0))
      , ((1 - 2 * rx) * (1 + sy) * ry + cy, (0, 1))
      , ((1 - 2 * rx) * (1 - sy) * ry + cy, (0, -1))
      , ((1 - 2 * rx) * (1 - 2 * ry) - 2 * cx - 2 * cy, (0, 0))
      , ((1 + sx) * (1 + sy) * rx * ry, (1, 1))
      , ((1 + sx) * (1 - sy) * rx * ry, (1, -1))
      , ((1 - sx) * (1 + sy) * rx * ry, (-1, 1))
      , ((1 - sx) * (1 - sy) * rx * ry, (-1, -1)) ] := by rfl

/-- Exact nine-point stencil identity `\eqref{2Deqn7bb}` for the explicit Euler update. -/
theorem constConv_stencil9_eq {hx hy τ a b c₀ d₀ : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    w ij + τ * constConvCorrectedOp2D hx hy τ a b c₀ d₀ w ij =
      ((stencilWeights9 hx hy τ a b c₀ d₀).map (fun p ↦ p.1 * w (ij + p.2))).sum := by
  rcases ij with ⟨i, j⟩
  rw [constConvCorrectedOp2D_def, stencilWeights9_def]
  dsimp only
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.mk_add_mk,
    add_zero, ← sub_eq_add_neg]
  simp only [δxSq_apply, δySq_apply, ΔxCentered_apply, ΔyCentered_apply, stepRatio_def]
  field_simp
  ring

/-- The nine repaired stencil weights sum identically to $1$. -/
theorem stencilWeights9_sum (hx hy τ a b c₀ d₀ : ℝ) :
    ((stencilWeights9 hx hy τ a b c₀ d₀).map Prod.fst).sum = 1 := by
  rw [stencilWeights9_def]
  dsimp only
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- Every weight in `stencilWeights9` is nonnegative under positive diffusion and mesh steps
satisfying `CFL2DConstConv`. -/
theorem stencilWeights9_nonneg {hx hy τ a b c₀ d₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hhx : 0 < hx) (hhy : 0 < hy) (hτ : 0 < τ)
    (hcfl : CFL2DConstConv hx hy τ a b c₀ d₀) :
    ∀ p ∈ stencilWeights9 hx hy τ a b c₀ d₀, 0 ≤ p.1 := by
  rw [cfl2DConstConv_def] at hcfl
  dsimp only at hcfl
  rcases hcfl with ⟨hmax, hcx, hcy⟩
  set rx := stepRatio a τ hx
  set ry := stepRatio b τ hy
  set S := Real.sqrt ((1 - 2 * rx) * (1 - 2 * ry) / 2)
  have hrx : 0 < rx := stepRatio_pos ha hτ hhx
  have hry : 0 < ry := stepRatio_pos hb hτ hhy
  have hrx_le : rx ≤ 1 / 2 := (le_max_left rx ry).trans hmax
  have hry_le : ry ≤ 1 / 2 := (le_max_right rx ry).trans hmax
  have h1rx : 0 ≤ 1 - 2 * rx := by linarith
  have h1ry : 0 ≤ 1 - 2 * ry := by linarith
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS_sq : S ^ 2 = (1 - 2 * rx) * (1 - 2 * ry) / 2 :=
    Real.sq_sqrt (by positivity)
  have hsx_bnd : |c₀ * hx / (2 * a)| ≤ 1 := by
    have hle : |c₀| * hx ≤ 2 * a := by
      have := hcx.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
      linarith
    rw [abs_div, abs_mul, abs_of_pos hhx, abs_of_pos (by positivity : 0 < 2 * a),
      div_le_one (by positivity)]
    linarith
  have hsy_bnd : |d₀ * hy / (2 * b)| ≤ 1 := by
    have hle : |d₀| * hy ≤ 2 * b := by
      have := hcy.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hb.le)
      linarith
    rw [abs_div, abs_mul, abs_of_pos hhy, abs_of_pos (by positivity : 0 < 2 * b),
      div_le_one (by positivity)]
    linarith
  have hsx_p : 0 ≤ 1 + c₀ * hx / (2 * a) := by linarith [(abs_le.mp hsx_bnd).1]
  have hsx_m : 0 ≤ 1 - c₀ * hx / (2 * a) := by linarith [(abs_le.mp hsx_bnd).2]
  have hsy_p : 0 ≤ 1 + d₀ * hy / (2 * b) := by linarith [(abs_le.mp hsy_bnd).1]
  have hsy_m : 0 ≤ 1 - d₀ * hy / (2 * b) := by linarith [(abs_le.mp hsy_bnd).2]
  have hcx_le : c₀ ^ 2 * rx ^ 2 * hx ^ 2 / a ^ 2 ≤ (1 - 2 * rx) * (1 - 2 * ry) / 2 := by
    have h1 : |c₀| * hx ≤ a * (S / rx) :=
      hcx.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
    have h2 : |c₀| * rx * hx ≤ a * S := by
      calc |c₀| * rx * hx = |c₀| * hx * rx := by ring
        _ ≤ a * (S / rx) * rx := mul_le_mul_of_nonneg_right h1 hrx.le
        _ = a * S := by field_simp
    have hsq : (|c₀| * rx * hx) ^ 2 ≤ (a * S) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg c₀) hrx.le) hhx.le, mul_nonneg ha.le hS0]
    have hsq' : c₀ ^ 2 * rx ^ 2 * hx ^ 2 ≤ a ^ 2 * ((1 - 2 * rx) * (1 - 2 * ry) / 2) := by
      calc c₀ ^ 2 * rx ^ 2 * hx ^ 2 = (|c₀| * rx * hx) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]
        _ ≤ (a * S) ^ 2 := hsq
        _ = a ^ 2 * ((1 - 2 * rx) * (1 - 2 * ry) / 2) := by rw [mul_pow, hS_sq]
    rw [div_le_iff₀ (sq_pos_of_pos ha)]
    linarith
  have hcy_le : d₀ ^ 2 * ry ^ 2 * hy ^ 2 / b ^ 2 ≤ (1 - 2 * rx) * (1 - 2 * ry) / 2 := by
    have h1 : |d₀| * hy ≤ b * (S / ry) :=
      hcy.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)
    have h2 : |d₀| * ry * hy ≤ b * S := by
      calc |d₀| * ry * hy = |d₀| * hy * ry := by ring
        _ ≤ b * (S / ry) * ry := mul_le_mul_of_nonneg_right h1 hry.le
        _ = b * S := by field_simp
    have hsq : (|d₀| * ry * hy) ^ 2 ≤ (b * S) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg d₀) hry.le) hhy.le, mul_nonneg hb.le hS0]
    have hsq' : d₀ ^ 2 * ry ^ 2 * hy ^ 2 ≤ b ^ 2 * ((1 - 2 * rx) * (1 - 2 * ry) / 2) := by
      calc d₀ ^ 2 * ry ^ 2 * hy ^ 2 = (|d₀| * ry * hy) ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]
        _ ≤ (b * S) ^ 2 := hsq
        _ = b ^ 2 * ((1 - 2 * rx) * (1 - 2 * ry) / 2) := by rw [mul_pow, hS_sq]
    rw [div_le_iff₀ (sq_pos_of_pos hb)]
    linarith
  have hS5 : 0 ≤ (1 - 2 * rx) * (1 - 2 * ry) -
      2 * (c₀ ^ 2 * rx ^ 2 * hx ^ 2 / (2 * a ^ 2)) -
      2 * (d₀ ^ 2 * ry ^ 2 * hy ^ 2 / (2 * b ^ 2)) := by
    have ha2 : 2 * (c₀ ^ 2 * rx ^ 2 * hx ^ 2 / (2 * a ^ 2)) =
        c₀ ^ 2 * rx ^ 2 * hx ^ 2 / a ^ 2 := by ring
    have hb2 : 2 * (d₀ ^ 2 * ry ^ 2 * hy ^ 2 / (2 * b ^ 2)) =
        d₀ ^ 2 * ry ^ 2 * hy ^ 2 / b ^ 2 := by ring
    rw [ha2, hb2]
    linarith
  intro p hp
  rw [stencilWeights9_def] at hp
  dsimp only at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact hS5 | positivity

private lemma stencilWeights9_offsets_bound (hx hy τ a b c₀ d₀ : ℝ) :
    ∀ p ∈ stencilWeights9 hx hy τ a b c₀ d₀, |p.2.1| ≤ 1 ∧ |p.2.2| ≤ 1 := by
  intro p hp
  rw [stencilWeights9_def] at hp
  dsimp only at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Counterexample witnessing Erratum 3 (reciprocal $r_x^2, r_y^2$ in `S₁..S₄` of
`\eqref{2Deqn7bb}`): on valid positive CFL parameters $a = b = c_0 = d_0 = h_x = h_y = 1$,
$\tau = 1/4$ (`r_x = r_y = 1/4 ≤ 1/2`), `CFL2DConstConv` holds, yet the verbatim `S₁..S₄` weights
with $r_x^2, r_y^2$ in the denominator sum to $263/8 \neq 1$ and fail `\eqref{2Deqn7bb}` on the
constant grid function $w \equiv 1$, whereas `stencilWeights9` satisfies both identities. -/
theorem erratum3_counterexample :
    let hx : ℝ := 1; let hy : ℝ := 1; let τ : ℝ := 1 / 4
    let a : ℝ := 1; let b : ℝ := 1; let c₀ : ℝ := 1; let d₀ : ℝ := 1
    let rx := stepRatio a τ hx; let ry := stepRatio b τ hy
    let S₁v := (1 - 2 * ry) * (1 + c₀ / (2 * a) * hx) * rx +
      c₀ ^ 2 / (2 * a ^ 2 * rx ^ 2) * hx ^ 2
    let S₂v := (1 - 2 * ry) * (1 - c₀ / (2 * a) * hx) * rx +
      c₀ ^ 2 / (2 * a ^ 2 * rx ^ 2) * hx ^ 2
    let S₃v := (1 - 2 * rx) * (1 + d₀ / (2 * b) * hy) * ry +
      d₀ ^ 2 / (2 * b ^ 2 * ry ^ 2) * hy ^ 2
    let S₄v := (1 - 2 * rx) * (1 - d₀ / (2 * b) * hy) * ry +
      d₀ ^ 2 / (2 * b ^ 2 * ry ^ 2) * hy ^ 2
    let S₅ := (1 - 2 * rx) * (1 - 2 * ry) - c₀ ^ 2 * rx ^ 2 / a ^ 2 * hx ^ 2 -
      d₀ ^ 2 * ry ^ 2 / b ^ 2 * hy ^ 2
    let S₆ := (1 + c₀ / (2 * a) * hx) * (1 + d₀ / (2 * b) * hy) * rx * ry
    let S₇ := (1 + c₀ / (2 * a) * hx) * (1 - d₀ / (2 * b) * hy) * rx * ry
    let S₈ := (1 - c₀ / (2 * a) * hx) * (1 + d₀ / (2 * b) * hy) * rx * ry
    let S₉ := (1 - c₀ / (2 * a) * hx) * (1 - d₀ / (2 * b) * hy) * rx * ry
    let verbatimWeights : List (ℝ × (ℤ × ℤ)) :=
      [(S₁v, (1, 0)), (S₂v, (-1, 0)), (S₃v, (0, 1)), (S₄v, (0, -1)), (S₅, (0, 0)),
       (S₆, (1, 1)), (S₇, (1, -1)), (S₈, (-1, 1)), (S₉, (-1, -1))]
    let w : ℤ × ℤ → ℝ := fun _ ↦ 1
    (0 < a ∧ 0 < b ∧ 0 < hx ∧ 0 < hy ∧ 0 < τ) ∧
      CFL2DConstConv hx hy τ a b c₀ d₀ ∧
      (verbatimWeights.map Prod.fst).sum = 263 / 8 ∧
      (verbatimWeights.map Prod.fst).sum ≠ 1 ∧
      w (1, 1) + τ * constConvCorrectedOp2D hx hy τ a b c₀ d₀ w (1, 1) = 1 ∧
      (verbatimWeights.map (fun p ↦ p.1 * w ((1, 1) + p.2))).sum = 263 / 8 ∧
      w (1, 1) + τ * constConvCorrectedOp2D hx hy τ a b c₀ d₀ w (1, 1) ≠
        (verbatimWeights.map (fun p ↦ p.1 * w ((1, 1) + p.2))).sum := by
  intro hx hy τ a b c₀ d₀ rx ry S₁v S₂v S₃v S₄v S₅ S₆ S₇ S₈ S₉ verbatimWeights w
  have hpos : 0 < a ∧ 0 < b ∧ 0 < hx ∧ 0 < hy ∧ 0 < τ := by norm_num
  have hrx : rx = 1 / 4 := by dsimp only [rx]; rw [stepRatio_def]; norm_num
  have hry : ry = 1 / 4 := by dsimp only [ry]; rw [stepRatio_def]; norm_num
  have hS : Real.sqrt ((1 - 2 * rx) * (1 - 2 * ry) / 2) / rx = Real.sqrt 2 := by
    rw [hrx, hry]
    have h8 : ((1 - 2 * (1 / 4 : ℝ)) * (1 - 2 * (1 / 4 : ℝ)) / 2) = 1 / 8 := by norm_num
    rw [h8, show (1 / 8 : ℝ) = (1 / 4) ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcfl : CFL2DConstConv hx hy τ a b c₀ d₀ := by
    rw [cfl2DConstConv_def]
    dsimp only
    change max rx ry ≤ 1 / 2 ∧
      |c₀| * hx ≤ a * min 2 (Real.sqrt ((1 - 2 * rx) * (1 - 2 * ry) / 2) / rx) ∧
      |d₀| * hy ≤ b * min 2 (Real.sqrt ((1 - 2 * rx) * (1 - 2 * ry) / 2) / ry)
    rw [hS, hrx, hry]
    refine ⟨by norm_num, ?_, ?_⟩
    · dsimp only [c₀, hx, a]
      rw [abs_one, one_mul, one_mul, le_min_iff]
      exact ⟨by norm_num, h1le⟩
    · dsimp only [d₀, hy, b]
      rw [abs_one, one_mul, one_mul, le_min_iff]
      exact ⟨by norm_num, h1le⟩
  have hsum : (verbatimWeights.map Prod.fst).sum = 263 / 8 := by
    simp only [verbatimWeights, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      S₁v, S₂v, S₃v, S₄v, S₅, S₆, S₇, S₈, S₉, hrx, hry]
    norm_num
  have hlhs : w (1, 1) + τ * constConvCorrectedOp2D hx hy τ a b c₀ d₀ w (1, 1) = 1 := by
    rw [constConvCorrectedOp2D_def]
    dsimp only
    simp only [δxSq_apply, δySq_apply, ΔxCentered_apply, ΔyCentered_apply, w]
    norm_num
  have hrhs : (verbatimWeights.map (fun p ↦ p.1 * w ((1, 1) + p.2))).sum = 263 / 8 := by
    simp only [verbatimWeights, w, mul_one, ← hsum, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
  refine ⟨hpos, hcfl, hsum, by rw [hsum]; norm_num, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-! ### 4. Theorem 1 (A Priori Estimate) and Theorem 2 (Optimal Convergence) -/

private lemma abs_list_sum_weighted_le {l : List (ℝ × (ℤ × ℤ))} {w : ℤ × ℤ → ℝ}
    {ij : ℤ × ℤ} {B : ℝ} (hw : ∀ p ∈ l, 0 ≤ p.1) (hB : ∀ p ∈ l, |w (ij + p.2)| ≤ B) :
    |(l.map (fun p ↦ p.1 * w (ij + p.2))).sum| ≤ (l.map Prod.fst).sum * B := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    have hp0 : 0 ≤ p.1 := hw p List.mem_cons_self
    have hpB : |w (ij + p.2)| ≤ B := hB p List.mem_cons_self
    have hps := ih (fun q hq ↦ hw q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hB q (List.mem_cons_of_mem p hq))
    have hhead : |p.1 * w (ij + p.2)| ≤ p.1 * B := by
      rw [abs_mul, abs_of_nonneg hp0]
      exact mul_le_mul_of_nonneg_left hpB hp0
    exact (abs_add_le _ _).trans (add_le_add hhead hps)

/-- Raw discrete maximum-norm a priori estimate for `\eqref{2Deqn7}` under `CFL2DConstConv`. -/
theorem apriori_estimate_2D_constConv_raw {m₁ m₂ n : ℕ} {hx hy τ a b c₀ d₀ : ℝ}
    {φ : ℤ × ℤ → ℝ} {p v : ℕ → ℤ × ℤ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hhx : 0 < hx) (hhy : 0 < hy) (hτ : 0 < τ)
    (hcfl : CFL2DConstConv hx hy τ a b c₀ d₀)
    (hstep : ∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
      δtFwd τ v k ij = constConvCorrectedOp2D hx hy τ a b c₀ d₀ (v k) ij + p k ij)
    (hinit : ∀ ij ∈ barOmega2D m₁ m₂, v 0 ij = φ ij)
    (hbdy : ∀ k, 1 ≤ k → k ≤ n → ∀ ij ∈ gamma2D m₁ m₂, v k ij = 0) :
    ∀ k ≤ n, gridSupNorm2D m₁ m₂ (v k) ≤
      gridSupNorm2D m₁ m₂ φ + τ * ∑ l ∈ Finset.range k, gridSupNorm2D m₁ m₂ (p l) := by
  have hone : ∀ k < n,
      gridSupNorm2D m₁ m₂ (v (k + 1)) ≤
        gridSupNorm2D m₁ m₂ (v k) + τ * gridSupNorm2D m₁ m₂ (p k) := by
    intro k hk
    rw [gridSupNorm2D_le_iff]
    intro ij hij
    by_cases hin : ij ∈ omega2D m₁ m₂
    · have hs := hstep k hk ij hin
      rw [δtFwd_apply] at hs
      have hupd : v (k + 1) ij =
          (v k ij + τ * constConvCorrectedOp2D hx hy τ a b c₀ d₀ (v k) ij) + τ * p k ij := by
        have := congrArg (· * τ) hs
        rw [div_mul_cancel₀ _ hτ.ne'] at this
        linarith
      rw [hupd, constConv_stencil9_eq ha.ne' hb.ne' hhx.ne' hhy.ne']
      have hw1 : |((stencilWeights9 hx hy τ a b c₀ d₀).map
          (fun q ↦ q.1 * v k (ij + q.2))).sum| ≤ gridSupNorm2D m₁ m₂ (v k) := by
        have hsum_le := abs_list_sum_weighted_le
          (l := stencilWeights9 hx hy τ a b c₀ d₀) (w := v k) (ij := ij)
          (B := gridSupNorm2D m₁ m₂ (v k))
          (stencilWeights9_nonneg ha hb hhx hhy hτ hcfl)
          fun q hq ↦ by
            obtain ⟨hdx, hdy⟩ := stencilWeights9_offsets_bound hx hy τ a b c₀ d₀ q hq
            have hmem : ij + q.2 ∈ barOmega2D m₁ m₂ := by
              rw [show ij + q.2 = (ij.1 + q.2.1, ij.2 + q.2.2) from rfl]
              exact shift_mem_barOmega2D_of_mem_omega2D hin hdx hdy
            exact abs_le_gridSupNorm2D (v k) hmem
        simpa only [stencilWeights9_sum, one_mul] using hsum_le
      have hw2 : |τ * p k ij| ≤ τ * gridSupNorm2D m₁ m₂ (p k) := by
        rw [abs_mul, abs_of_pos hτ]
        exact mul_le_mul_of_nonneg_left (abs_le_gridSupNorm2D (p k) hij) hτ.le
      exact (abs_add_le _ _).trans (add_le_add hw1 hw2)
    · have hbd : ij ∈ gamma2D m₁ m₂ := mem_gamma2D_iff.mpr ⟨hij, hin⟩
      have h0 : v (k + 1) ij = 0 := hbdy (k + 1) (by omega) hk ij hbd
      rw [h0, abs_zero]
      exact add_nonneg (gridSupNorm2D_nonneg m₁ m₂ (v k))
        (mul_nonneg hτ.le (gridSupNorm2D_nonneg m₁ m₂ (p k)))
  intro k hk
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    rw [gridSupNorm2D_le_iff]
    intro ij hij
    rw [hinit ij hij]
    exact abs_le_gridSupNorm2D φ hij
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    calc gridSupNorm2D m₁ m₂ (v (k + 1))
        ≤ gridSupNorm2D m₁ m₂ (v k) + τ * gridSupNorm2D m₁ m₂ (p k) := hone k hk
      _ ≤ (gridSupNorm2D m₁ m₂ φ + τ * ∑ l ∈ Finset.range k, gridSupNorm2D m₁ m₂ (p l)) +
          τ * gridSupNorm2D m₁ m₂ (p k) := add_le_add ih' le_rfl
      _ = gridSupNorm2D m₁ m₂ φ +
          τ * ∑ l ∈ Finset.range (k + 1), gridSupNorm2D m₁ m₂ (p l) := by
        rw [Finset.sum_range_succ]; ring

/-- Theorem 1: Discrete maximum-norm a priori estimate for the
constant-convection corrected scheme `\eqref{2Deqn7}` with homogeneous Dirichlet boundary data
$\alpha \equiv 0$. -/
theorem thm1_apriori_estimate_2D_constConv {L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ}
    {f : (ℝ × ℝ) → ℝ → ℝ} {φ : (ℝ × ℝ) → ℝ} {m₁ m₂ n : ℕ} {u_num : ℕ → ℤ × ℤ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn : 0 < n)
    (hsol : IsConstConvCorrectedSol L₁ R₁ L₂ R₂ T a b c₀ d₀ f φ (fun _ _ ↦ 0) m₁ m₂ n u_num)
    (hcfl : CFL2DConstConv (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (tauStep T n) a b c₀ d₀) :
    ∀ k ≤ n,
      gridSupNorm2D m₁ m₂ (u_num k) ≤
        gridSupNorm2D m₁ m₂ (fun ij ↦ φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) +
          tauStep T n * ∑ l ∈ Finset.range k,
            gridSupNorm2D m₁ m₂ (constConvSource2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n l) := by
  rw [isConstConvCorrectedSol_iff, isGridIBVP2DSol_def] at hsol
  refine apriori_estimate_2D_constConv_raw ha hb (gridStep_pos h₁ hm₁) (gridStep_pos h₂ hm₂)
    (tauStep_pos hT hn) hcfl (fun k hk ij hij ↦ ?_) hsol.2.1 hsol.2.2
  rw [hsol.1 k hk ij hij, constConvCorrectedScheme2D_eq_op_add_source]

/-- Pure-diffusion specialization of the discrete maximum-norm a priori estimate for
`\eqref{2Deqn5}` under `CFL2DPureDiff`. -/
theorem apriori_estimate_2D_pureDiff {L₁ R₁ L₂ R₂ T a b : ℝ}
    {f : (ℝ × ℝ) → ℝ → ℝ} {φ : (ℝ × ℝ) → ℝ} {m₁ m₂ n : ℕ} {u_num : ℕ → ℤ × ℤ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn : 0 < n)
    (hsol : IsPureDiffCorrectedSol L₁ R₁ L₂ R₂ T a b f φ (fun _ _ ↦ 0) m₁ m₂ n u_num)
    (hcfl : CFL2DPureDiff (stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁))
      (stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂))) :
    ∀ k ≤ n,
      gridSupNorm2D m₁ m₂ (u_num k) ≤
        gridSupNorm2D m₁ m₂ (fun ij ↦ φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) +
          tauStep T n * ∑ l ∈ Finset.range k,
            gridSupNorm2D m₁ m₂ (pureDiffSource2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n l) := by
  have hsol' : IsConstConvCorrectedSol L₁ R₁ L₂ R₂ T a b 0 0 f φ (fun _ _ ↦ 0) m₁ m₂ n u_num := by
    rw [isPureDiffCorrectedSol_iff, isGridIBVP2DSol_def] at hsol
    rw [isConstConvCorrectedSol_iff, isGridIBVP2DSol_def]
    refine ⟨fun k hk ij hij ↦ ?_, hsol.2.1, hsol.2.2⟩
    rw [hsol.1 k hk ij hij, pureDiffCorrectedScheme2D_def, constConvCorrectedScheme2D_def,
      constConvSource2D_def, correctedSource2D_def, pureDiffSource2D_def]
    dsimp only; ring
  have hcfl' := cfl2DConstConv_of_pureDiff ha.le hb.le (tauStep_pos hT hn).le hcfl
  have h := thm1_apriori_estimate_2D_constConv h₁ h₂ hT ha hb hm₁ hm₂ hn hsol' hcfl'
  have hsrc : ∀ l, constConvSource2D L₁ R₁ L₂ R₂ T a b 0 0 f m₁ m₂ n l =
      pureDiffSource2D L₁ R₁ L₂ R₂ T a b f m₁ m₂ n l := fun l ↦ by
    ext ij
    rw [constConvSource2D_def, correctedSource2D_def, pureDiffSource2D_def]
    dsimp only; ring
  simpa only [hsrc] using h

/-- Theorem 2: Optimal global $L^\infty$ convergence of the constant-convection
corrected explicit Euler scheme `\eqref{2Deqn7}` under `CFL2DConstConv`, with uniform constant
$c_1$ independent of $(m_1, m_2, n, k, u_{\mathrm{num}})$. -/
theorem thm2_convergence_2D_constConv {L₁ R₁ L₂ R₂ T a b c₀ d₀ : ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} {φ : (ℝ × ℝ) → ℝ} {α : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hibvp : SatisfiesConstLinearIBVP2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f φ α u) :
    ∃ c₁ ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ u_num,
      IsConstConvCorrectedSol L₁ R₁ L₂ R₂ T a b c₀ d₀ f φ α m₁ m₂ n u_num →
      CFL2DConstConv (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (tauStep T n) a b c₀ d₀ →
      ∀ k ≤ n,
        gridSupNorm2D m₁ m₂ (fun ij ↦ sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k ij - u_num k ij) ≤
          if stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 ∧
              stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6
          then c₁ * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 + gridStep L₂ R₂ m₂ ^ 4)
          else c₁ * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  have hibvp' := satisfiesConstLinearIBVP2D_iff.mp hibvp
  rw [satisfiesLinearIBVP2D_def] at hibvp'
  have hpde : SatisfiesConstLinearPDE2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u :=
    satisfiesConstLinearPDE2D_iff.mpr hibvp'.1
  obtain ⟨C4, hC4_0, hC4⟩ := constLocalTruncErr2D_order4 h₁ h₂ hT hu hf hpde
  obtain ⟨C2, hC2_0, hC2⟩ := constLocalTruncErr2D_order2 (Rmax := 1 / 2) h₁ h₂ hT ha hb hu hf hpde
  refine ⟨T * max C4 C2, mul_nonneg hT.le (le_max_of_le_left hC4_0), ?_⟩
  intro m₁ m₂ n hm₁ hm₂ hn u_num hu_num hcfl k hk
  rw [isConstConvCorrectedSol_iff, isGridIBVP2DSol_def] at hu_num
  set hx := gridStep L₁ R₁ m₁
  set hy := gridStep L₂ R₂ m₂
  set τ := tauStep T n
  have hhx : 0 < hx := gridStep_pos h₁ hm₁
  have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hτ : 0 < τ := tauStep_pos hT hn
  let e : ℕ → ℤ × ℤ → ℝ := fun l ij ↦ sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u l ij - u_num l ij
  let p : ℕ → ℤ × ℤ → ℝ := fun l ij ↦
    if ij ∈ omega2D m₁ m₂ then constLocalTruncErr2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u m₁ m₂ n l ij
    else 0
  have he_step : ∀ l < n, ∀ ij ∈ omega2D m₁ m₂,
      δtFwd τ e l ij = constConvCorrectedOp2D hx hy τ a b c₀ d₀ (e l) ij + p l ij := by
    intro l hl ij hij
    have hloc : constLocalTruncErr2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f u m₁ m₂ n l ij =
        δtFwd τ (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u) l ij -
          constConvCorrectedScheme2D L₁ R₁ L₂ R₂ T a b c₀ d₀ f m₁ m₂ n l
            (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u l) ij := by
      rw [constLocalTruncErr2D_def]
    dsimp only [e, p]
    rw [δtFwd_sub, hu_num.1 l hl ij hij, constConvCorrectedOp2D_sub,
      constConvCorrectedScheme2D_eq_op_add_source, hloc,
      constConvCorrectedScheme2D_eq_op_add_source]
    simp only [hij, ↓reduceIte]
    ring
  have he_init : ∀ ij ∈ barOmega2D m₁ m₂, e 0 ij = 0 := by
    intro ij hij
    have hb := mem_barOmega2D_iff.mp hij
    have hxy : gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂ := by
      rw [gridPoint2D_def]
      exact ⟨gridCoord_mem_Icc h₁.le hb.1.1 hb.1.2, gridCoord_mem_Icc h₂.le hb.2.1 hb.2.2⟩
    dsimp only [e]
    rw [sampleGrid2D_apply, gridTime_zero, hibvp'.2.1 _ hxy, hu_num.2.1 ij hij, sub_self]
  have he_bdy : ∀ l, 1 ≤ l → l ≤ n → ∀ ij ∈ gamma2D m₁ m₂, e l ij = 0 := by
    intro l hl1 hln ij hij
    have hbar : ij ∈ barOmega2D m₁ m₂ := (mem_gamma2D_iff.mp hij).1
    have hfr := (mem_gamma2D_iff_gridPoint2D_mem_frontier h₁ h₂ hm₁ hm₂ hbar).mp hij
    have ht_mem : gridTime T n l ∈ Ioc 0 T := by
      have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
      refine ⟨?_, (gridTime_mem_Icc hT.le hn hln).2⟩
      rw [gridTime_def]
      exact mul_pos hl_pos hτ
    dsimp only [e]
    rw [sampleGrid2D_apply, hibvp'.2.2 _ hfr _ ht_mem, hu_num.2.2 l hl1 hln ij hij, sub_self]
  have hest := apriori_estimate_2D_constConv_raw ha hb hhx hhy hτ hcfl
    he_step he_init he_bdy k hk
  simp only [gridSupNorm2D_zero, zero_add] at hest
  have hτk : τ * (k : ℝ) ≤ T := by
    have hk' : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
    calc τ * (k : ℝ) ≤ τ * (n : ℝ) := mul_le_mul_of_nonneg_left hk' hτ.le
      _ = gridTime T n n := by rw [gridTime_def]; ring
      _ = T := gridTime_end T hn
  split_ifs with hratio
  · have hp_bnd : ∀ l ∈ Finset.range k,
        gridSupNorm2D m₁ m₂ (p l) ≤ max C4 C2 * (τ ^ 2 + hx ^ 4 + hy ^ 4) := by
      intro l hl
      have hln : l < n := (Finset.mem_range.mp hl).trans_le hk
      rw [gridSupNorm2D_le_iff]
      intro ij _
      dsimp only [p]
      by_cases hij : ij ∈ omega2D m₁ m₂
      · simp only [hij, ↓reduceIte]
        exact (hC4 m₁ m₂ n hm₁ hm₂ hn hratio.1 hratio.2 l hln ij hij).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · simp only [hij, ↓reduceIte, abs_zero]
        exact mul_nonneg (le_max_of_le_left hC4_0) (by positivity)
    calc gridSupNorm2D m₁ m₂ (e k)
        ≤ τ * ∑ l ∈ Finset.range k, gridSupNorm2D m₁ m₂ (p l) := hest
      _ ≤ τ * ∑ _l ∈ Finset.range k, max C4 C2 * (τ ^ 2 + hx ^ 4 + hy ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp_bnd) hτ.le
      _ = (τ * (k : ℝ)) * (max C4 C2 * (τ ^ 2 + hx ^ 4 + hy ^ 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ T * (max C4 C2 * (τ ^ 2 + hx ^ 4 + hy ^ 4)) :=
          mul_le_mul_of_nonneg_right hτk (mul_nonneg (le_max_of_le_left hC4_0) (by positivity))
      _ = T * max C4 C2 * (τ ^ 2 + hx ^ 4 + hy ^ 4) := by ring
  · have hcfl' := hcfl
    rw [cfl2DConstConv_def] at hcfl'
    dsimp only at hcfl'
    have hrx_le : stepRatio a τ hx ≤ 1 / 2 := (le_max_left _ _).trans hcfl'.1
    have hry_le : stepRatio b τ hy ≤ 1 / 2 := (le_max_right _ _).trans hcfl'.1
    have hp_bnd : ∀ l ∈ Finset.range k,
        gridSupNorm2D m₁ m₂ (p l) ≤ max C4 C2 * (τ ^ 2 + hx ^ 2 + hy ^ 2) := by
      intro l hl
      have hln : l < n := (Finset.mem_range.mp hl).trans_le hk
      rw [gridSupNorm2D_le_iff]
      intro ij _
      dsimp only [p]
      by_cases hij : ij ∈ omega2D m₁ m₂
      · simp only [hij, ↓reduceIte]
        exact (hC2 m₁ m₂ n hm₁ hm₂ hn hrx_le hry_le l hln ij hij).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · simp only [hij, ↓reduceIte, abs_zero]
        exact mul_nonneg (le_max_of_le_right hC2_0) (by positivity)
    calc gridSupNorm2D m₁ m₂ (e k)
        ≤ τ * ∑ l ∈ Finset.range k, gridSupNorm2D m₁ m₂ (p l) := hest
      _ ≤ τ * ∑ _l ∈ Finset.range k, max C4 C2 * (τ ^ 2 + hx ^ 2 + hy ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp_bnd) hτ.le
      _ = (τ * (k : ℝ)) * (max C4 C2 * (τ ^ 2 + hx ^ 2 + hy ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ T * (max C4 C2 * (τ ^ 2 + hx ^ 2 + hy ^ 2)) :=
          mul_le_mul_of_nonneg_right hτk (mul_nonneg (le_max_of_le_right hC2_0) (by positivity))
      _ = T * max C4 C2 * (τ ^ 2 + hx ^ 2 + hy ^ 2) := by ring

/-- Pure-diffusion specialization of Theorem 2: optimal $L^\infty$ convergence of
`\eqref{2Deqn5}` under `CFL2DPureDiff`. -/
theorem convergence_2D_pureDiff {L₁ R₁ L₂ R₂ T a b : ℝ}
    {f u : (ℝ × ℝ) → ℝ → ℝ} {φ : (ℝ × ℝ) → ℝ} {α : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (ha : 0 < a) (hb : 0 < b)
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) (hf : MemSmooth2D L₁ R₁ L₂ R₂ T 2 2 1 f)
    (hibvp : SatisfiesConstLinearIBVP2D L₁ R₁ L₂ R₂ T a b 0 0 f φ α u) :
    ∃ c₁ ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < n → ∀ u_num,
      IsPureDiffCorrectedSol L₁ R₁ L₂ R₂ T a b f φ α m₁ m₂ n u_num →
      CFL2DPureDiff (stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁))
        (stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂)) →
      ∀ k ≤ n,
        gridSupNorm2D m₁ m₂ (fun ij ↦ sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k ij - u_num k ij) ≤
          if stepRatio a (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 ∧
              stepRatio b (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6
          then c₁ * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 + gridStep L₂ R₂ m₂ ^ 4)
          else c₁ * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 + gridStep L₂ R₂ m₂ ^ 2) := by
  obtain ⟨c₁, hc₁0, h⟩ := thm2_convergence_2D_constConv h₁ h₂ hT ha hb hu hf hibvp
  refine ⟨c₁, hc₁0, fun m₁ m₂ n hm₁ hm₂ hn u_num hsol hcfl k hk ↦ ?_⟩
  have hsol' : IsConstConvCorrectedSol L₁ R₁ L₂ R₂ T a b 0 0 f φ α m₁ m₂ n u_num := by
    rw [isPureDiffCorrectedSol_iff, isGridIBVP2DSol_def] at hsol
    rw [isConstConvCorrectedSol_iff, isGridIBVP2DSol_def]
    refine ⟨fun l hl ij hij ↦ ?_, hsol.2.1, hsol.2.2⟩
    rw [hsol.1 l hl ij hij, pureDiffCorrectedScheme2D_def, constConvCorrectedScheme2D_def,
      constConvSource2D_def, correctedSource2D_def, pureDiffSource2D_def]
    dsimp only; ring
  have hcfl' := cfl2DConstConv_of_pureDiff ha.le hb.le (tauStep_pos hT hn).le hcfl
  exact h m₁ m₂ n hm₁ hm₂ hn u_num hsol' hcfl' k hk

end Papers.arxiv_2205_05864
