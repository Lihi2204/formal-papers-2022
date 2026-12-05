module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Calculus.JumpCalculus
public import Papers.arxiv_2205_04084.BarrierDecay

import Papers.arxiv_2205_04084.SharpLowerBarrier
import Papers.arxiv_2205_04084.SharpUpperBarrier

/-!
# Sharp Fractional Allen–Cahn Two-Sided Asymptotics and Tail Limits

Formalization of the sharp two-sided Heaviside-defect expansion and rescaled tail limits for
Section 3, Surprise 1 (Theorem 3.1, Eq. (3.1), lines 148–155) of
Debajyoti Choudhuri, *A quick sneak-peek at the $s$-fractional Laplacian operator*
(`arXiv:2205.04084`).

## Main declarations

* `Papers.arxiv_2205_04084.exists_sharp_asymptotic_right`,
  `Papers.arxiv_2205_04084.exists_sharp_asymptotic_left`: Pass 2 two-barrier proofs of the sharp
  leading power-law asymptotics
  `1 - u x = (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1)) * x ^ (-2 * s) +
    O(x ^ (-(2 * s + θ)))` as `x → +∞` and
  `u x = (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 0)) * |x| ^ (-2 * s) +
    O(|x| ^ (-(2 * s + θ)))` as `x → -∞`.
* `Papers.arxiv_2205_04084.allen_cahn_heaviside_asymptotic`,
  `Papers.arxiv_2205_04084.allen_cahn_heaviside_asymptotic_symm`,
  `Papers.arxiv_2205_04084.tendsto_rpow_mul_one_sub_atTop`,
  `Papers.arxiv_2205_04084.tendsto_abs_rpow_mul_atBot`: combined Heaviside-defect expansion on
  `(-∞, -1]` and `[1, ∞)` (unifying globally on `|x| ≥ 1` when `W''(0) = W''(1)`) and exact
  rescaled tail limits.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Section 3, Surprise 1 (Theorem 3.1, Eq. (3.1), lines 148–155):
    `Papers.arxiv_2205_04084.exists_sharp_asymptotic_right`,
    `Papers.arxiv_2205_04084.exists_sharp_asymptotic_left`,
    `Papers.arxiv_2205_04084.allen_cahn_heaviside_asymptotic`,
    `Papers.arxiv_2205_04084.allen_cahn_heaviside_asymptotic_symm`,
    `Papers.arxiv_2205_04084.tendsto_rpow_mul_one_sub_atTop`,
    `Papers.arxiv_2205_04084.tendsto_abs_rpow_mul_atBot`.
  - See `README.md` (`## Formalization Notes`) for remarks on the PDE sign convention and
    normalization constant in Eq. (3.1) and Theorem 3.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

section SharpAsymptotics

/-- Sharp right-tail power-law asymptotic for fractional Allen–Cahn kinks (`0 < s < 1`):
`1 - u x = (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1)) * x ^ (-2 * s) +
O(x ^ (-(2 * s + θ)))` for all `x ≥ 1`. -/
theorem exists_sharp_asymptotic_right {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    ∃ C > 0, ∃ θ > 0, ∀ x ≥ 1,
      |(1 - u x) - (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1)) * x ^ (-2 * s)| ≤
        C * x ^ (-(2 * s + θ)) := by
  obtain ⟨C₁, hC₁_pos, hup⟩ :=
    exists_sharp_upper_bound_one_sub_right hs₀ hs₁ hW hW1 hW1'' hu_range hu_diff hu_eq hu_top
  obtain ⟨C₂, hC₂_pos, hlow⟩ :=
    exists_sharp_lower_bound_one_sub_right hs₀ hs₁ hW hW0 hW0'' hW1 hW1'' hu_range hu_diff hu_eq
      hu_bot hu_top
  set θ : ℝ := min s (1 / 3)
  have hθ_pos : 0 < θ := lt_min hs₀ (by norm_num)
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left _ _), θ, hθ_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hm1 := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
    (Real.rpow_nonneg hx_pos.le (-(2 * s + θ)))
  have hm2 := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
    (Real.rpow_nonneg hx_pos.le (-(2 * s + θ)))
  exact abs_le.mpr ⟨by linarith [hlow x hx], by linarith [hup x hx]⟩

/-- Sharp left-tail power-law asymptotic for fractional Allen–Cahn kinks (`0 < s < 1`):
`u x = (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 0)) * |x| ^ (-2 * s) +
O(|x| ^ (-(2 * s + θ)))` for all `x ≤ -1`. -/
theorem exists_sharp_asymptotic_left {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    ∃ C > 0, ∃ θ > 0, ∀ x ≤ -1,
      |u x - (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 0)) * |x| ^ (-2 * s)| ≤
        C * |x| ^ (-(2 * s + θ)) := by
  obtain ⟨hW_r_d1, hW_r_d2_0, hW_r_d2_1, hu_r_eq⟩ :=
    reflect_well_deriv_and_eq (hW.of_le (by norm_num)) hu_eq
  let W_r : ℝ → ℝ := fun z ↦ W (1 - z)
  let u_r : ℝ → ℝ := fun z ↦ 1 - u (-z)
  have hW_r : ContDiff ℝ 3 W_r := hW.comp (contDiff_const.sub contDiff_id)
  have hW_r0 : deriv W_r 0 = 0 := by
    dsimp only [W_r]; rw [hW_r_d1, sub_zero, hW1, neg_zero]
  have hW_r0'' : 0 < deriv (deriv W_r) 0 := by
    dsimp only [W_r]; rw [hW_r_d2_0]; exact hW1''
  have hW_r1 : deriv W_r 1 = 0 := by
    dsimp only [W_r]; rw [hW_r_d1, sub_self, hW0, neg_zero]
  have hW_r1'' : 0 < deriv (deriv W_r) 1 := by
    dsimp only [W_r]; rw [hW_r_d2_1]; exact hW0''
  have hu_r_range : ∀ y, 0 ≤ u_r y ∧ u_r y ≤ 1 := fun y ↦
    ⟨by dsimp only [u_r]; linarith [(hu_range (-y)).2],
     by dsimp only [u_r]; linarith [(hu_range (-y)).1]⟩
  have hu_r_diff : ∀ y, ContDiffAt ℝ 2 u_r y := fun y ↦
    contDiffAt_const.sub ((hu_diff (-y)).comp y contDiffAt_id.neg)
  have hu_r_bot : Tendsto u_r atBot (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ (1 : ℝ) - u (-y)) atBot (𝓝 ((1 : ℝ) - 1)) :=
      tendsto_const_nhds.sub (hu_top.comp tendsto_neg_atBot_atTop)
    simpa [u_r] using h1
  have hu_r_top : Tendsto u_r atTop (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ ↦ (1 : ℝ) - u (-y)) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub (hu_bot.comp tendsto_neg_atTop_atBot)
    simpa [u_r] using h1
  obtain ⟨C, hC_pos, θ, hθ_pos, hright⟩ := exists_sharp_asymptotic_right hs₀ hs₁ hW_r
    hW_r0 hW_r0'' hW_r1 hW_r1'' hu_r_range hu_r_diff hu_r_eq hu_r_bot hu_r_top
  refine ⟨C, hC_pos, θ, hθ_pos, fun x hx ↦ ?_⟩
  have hnx : 1 ≤ -x := by linarith
  have h2 := hright (-x) hnx
  dsimp only [u_r, W_r] at h2
  rw [neg_neg, sub_sub_cancel, hW_r_d2_1, ← abs_of_pos (by linarith : 0 < -x), abs_neg] at h2
  exact h2

end SharpAsymptotics

section HeavisideAsymptotics

/-- Two-sided Heaviside-defect expansion for classical solutions of `(-Δ)^s u + W'(u) = 0`
(`0 < s < 1`) connecting the wells `0` and `1`: on `[1, ∞)`,
`u x - H(x) + (c_{1, 2s} / (2 s W''(1))) * (x / |x|^{1 + 2s}) = O(|x|^{-(\theta + 2s)})`,
and on `(-∞, -1]`,
`u x - H(x) + (c_{1, 2s} / (2 s W''(0))) * (x / |x|^{1 + 2s}) = O(|x|^{-(\theta + 2s)})`. -/
theorem allen_cahn_heaviside_asymptotic {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hW_neg : ∀ t < 0, deriv W t < 0) (hW_pos : ∀ t > 1, 0 < deriv W t)
    (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    ∃ C > 0, ∃ θ > 0,
      (∀ x ≥ 1,
        |u x - heavisideStep x +
          (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1)) *
            (x / |x| ^ (1 + 2 * s))| ≤ C / |x| ^ (θ + 2 * s)) ∧
      (∀ x ≤ -1,
        |u x - heavisideStep x +
          (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 0)) *
            (x / |x| ^ (1 + 2 * s))| ≤ C / |x| ^ (θ + 2 * s)) := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu_diff x).continuousAt
  have hu_range := range_subset_Icc_zero_one_of_well hs₀ hs₁ hu_cont hu_eq hu_bot hu_top
    hW_neg hW_pos
  obtain ⟨C_R, hCR_pos, θ_R, hθR_pos, hR⟩ := exists_sharp_asymptotic_right hs₀ hs₁ hW
    hW0 hW0'' hW1 hW1'' hu_range hu_diff hu_eq hu_bot hu_top
  obtain ⟨C_L, hCL_pos, θ_L, hθL_pos, hL⟩ := exists_sharp_asymptotic_left hs₀ hs₁ hW
    hW0 hW0'' hW1 hW1'' hu_range hu_diff hu_eq hu_bot hu_top
  set C : ℝ := max C_R C_L
  set θ : ℝ := min θ_R θ_L
  refine ⟨C, lt_of_lt_of_le hCR_pos (le_max_left _ _), θ, lt_min hθR_pos hθL_pos, ⟨?_, ?_⟩⟩
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hx_ker : x / |x| ^ (1 + 2 * s) = x ^ (-2 * s) := by
      rw [abs_of_pos hx_pos, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
        ← Real.rpow_one_add' hx_pos.le (by linarith)]
      congr 1; ring
    rw [heavisideStep_of_nonneg hx_pos.le, hx_ker, abs_of_pos hx_pos,
      show C / x ^ (θ + 2 * s) = C * x ^ (-(2 * s + θ)) by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]; congr 2; ring,
      show u x - 1 + (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1)) * x ^ (-2 * s) =
        -((1 - u x) - (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1)) * x ^ (-2 * s)) by
        ring, abs_neg]
    exact (hR x hx).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hx (by dsimp only [θ]; linarith [min_le_left θ_R θ_L]))
      (Real.rpow_nonneg hx_pos.le _) (by positivity))
  · intro x hx
    have hx_neg : x < 0 := lt_of_le_of_lt hx (by norm_num)
    have habs_ge1 : 1 ≤ |x| := by rw [abs_of_neg hx_neg]; linarith
    have habs_pos : 0 < |x| := lt_of_lt_of_le zero_lt_one habs_ge1
    have hx_ker : x / |x| ^ (1 + 2 * s) = -(|x| ^ (-2 * s)) := by
      have hneg_eq : x = -|x| := by rw [abs_of_neg hx_neg, neg_neg]
      nth_rw 1 [hneg_eq]
      rw [neg_div, div_eq_mul_inv, ← Real.rpow_neg habs_pos.le,
        ← Real.rpow_one_add' habs_pos.le (by linarith)]
      congr 2; ring
    rw [heavisideStep_of_neg hx_neg, sub_zero, hx_ker, mul_neg, ← sub_eq_add_neg,
      show C / |x| ^ (θ + 2 * s) = C * |x| ^ (-(2 * s + θ)) by
        rw [div_eq_mul_inv, ← Real.rpow_neg habs_pos.le]; congr 2; ring]
    exact (hL x hx).trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le habs_ge1
        (by dsimp only [θ]; linarith [min_le_right θ_R θ_L]))
      (Real.rpow_nonneg habs_pos.le _) (by positivity))

/-- Global Heaviside-defect expansion on `{x | 1 ≤ |x|}` when the double-well curvatures match
(`deriv (deriv W) 0 = deriv (deriv W) 1`). -/
theorem allen_cahn_heaviside_asymptotic_symm {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW_symm : deriv (deriv W) 0 = deriv (deriv W) 1)
    (hW_neg : ∀ t < 0, deriv W t < 0) (hW_pos : ∀ t > 1, 0 < deriv W t)
    (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    ∃ C > 0, ∃ θ > 0, ∀ x : ℝ, 1 ≤ |x| →
      |u x - heavisideStep x +
        (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 0)) *
          (x / |x| ^ (1 + 2 * s))| ≤ C / |x| ^ (θ + 2 * s) := by
  obtain ⟨C, hC_pos, θ, hθ_pos, hR, hL⟩ := allen_cahn_heaviside_asymptotic hs₀ hs₁ hW
    hW0 hW0'' hW1 (hW_symm ▸ hW0'') hW_neg hW_pos hu_diff hu_eq hu_bot hu_top
  refine ⟨C, hC_pos, θ, hθ_pos, fun x hx ↦ ?_⟩
  rcases le_abs.mp hx with hx_ge | hx_le
  · rw [hW_symm]; exact hR x hx_ge
  · exact hL x (by linarith)

/-- Exact rescaled right-tail limit `x ^ (2 * s) * (1 - u x) → c_{1, 2s} / (2 * s * W''(1))`
as `x → +∞`. -/
theorem tendsto_rpow_mul_one_sub_atTop {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ x ^ (2 * s) * (1 - u x)) atTop
      (𝓝 (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1))) := by
  obtain ⟨C, _, θ, hθ_pos, hR⟩ := exists_sharp_asymptotic_right hs₀ hs₁ hW
    hW0 hW0'' hW1 hW1'' hu_range hu_diff hu_eq hu_bot hu_top
  set κ₁ : ℝ := fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht0 : Tendsto (fun x : ℝ ↦ C * x ^ (-θ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hθ_pos).const_mul C
  refine squeeze_zero_norm' ?_ ht0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
  have hid : x ^ (2 * s) * (1 - u x) - κ₁ = x ^ (2 * s) * ((1 - u x) - κ₁ * x ^ (-2 * s)) := by
    calc x ^ (2 * s) * (1 - u x) - κ₁
        = x ^ (2 * s) * (1 - u x) - κ₁ * (x ^ (2 * s) * x ^ (-2 * s)) := by
            rw [← Real.rpow_add hx_pos, show 2 * s + -2 * s = 0 by ring, Real.rpow_zero, mul_one]
      _ = x ^ (2 * s) * ((1 - u x) - κ₁ * x ^ (-2 * s)) := by ring
  rw [hid, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
  exact (mul_le_mul_of_nonneg_left (hR x hx) (Real.rpow_nonneg hx_pos.le _)).trans_eq (by
    rw [mul_left_comm, ← Real.rpow_add hx_pos, show 2 * s + -(2 * s + θ) = -θ by ring])

/-- Exact rescaled left-tail limit `|x| ^ (2 * s) * u x → c_{1, 2s} / (2 * s * W''(0))`
as `x → -∞`. -/
theorem tendsto_abs_rpow_mul_atBot {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ |x| ^ (2 * s) * u x) atBot
      (𝓝 (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 0))) := by
  obtain ⟨C, _, θ, hθ_pos, hL⟩ := exists_sharp_asymptotic_left hs₀ hs₁ hW
    hW0 hW0'' hW1 hW1'' hu_range hu_diff hu_eq hu_bot hu_top
  set κ₀ : ℝ := fracLaplacianConst1D s / (2 * s * deriv (deriv W) 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht0 : Tendsto (fun x : ℝ ↦ C * (-x) ^ (-θ)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using
      ((tendsto_rpow_neg_atTop hθ_pos).const_mul C).comp tendsto_neg_atBot_atTop
  refine squeeze_zero_norm' ?_ ht0
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  have hx_neg : x < 0 := lt_of_le_of_lt hx (by norm_num)
  have habs_pos : 0 < |x| := abs_pos.mpr hx_neg.ne
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
  have hid : |x| ^ (2 * s) * u x - κ₀ = |x| ^ (2 * s) * (u x - κ₀ * |x| ^ (-2 * s)) := by
    calc |x| ^ (2 * s) * u x - κ₀
        = |x| ^ (2 * s) * u x - κ₀ * (|x| ^ (2 * s) * |x| ^ (-2 * s)) := by
            rw [← Real.rpow_add habs_pos, show 2 * s + -2 * s = 0 by ring, Real.rpow_zero, mul_one]
      _ = |x| ^ (2 * s) * (u x - κ₀ * |x| ^ (-2 * s)) := by ring
  rw [hid, abs_mul, abs_of_pos (Real.rpow_pos_of_pos habs_pos _)]
  refine (mul_le_mul_of_nonneg_left (hL x hx) (Real.rpow_nonneg habs_pos.le _)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add habs_pos, show 2 * s + -(2 * s + θ) = -θ by ring,
    abs_of_neg hx_neg]

end HeavisideAsymptotics

end Papers.arxiv_2205_04084
