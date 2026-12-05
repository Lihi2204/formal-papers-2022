module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2205_04084.BarrierDecay

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Pass 2 Sharp Upper Barrier for Fractional Allen–Cahn Tails

Construction of the subsolution lower barrier `lowerSharpBarrier` and proof of the Pass 2 sharp
upper bound on `1 - u x` for classical `[0, 1]`-valued solutions of `(-Δ)^s u + W'(u) = 0`
(`0 < s < 1`) as `x → +∞`.

## Main declarations

* `Papers.arxiv_2205_04084.exists_sharp_upper_bound_one_sub_right`: sharp right-tail upper bound
  `1 - u x ≤ (c_{1, 2s} / (2 * s * W''(1))) * x ^ (-2 * s) + C₁ * x ^ (-(2 * s + θ))` for all
  `x ≥ 1` with `θ = min s (1 / 3)`.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Section 3, Surprise 1 (`\label{asyp_res1}`, lines 149–155):
    `Papers.arxiv_2205_04084.exists_sharp_upper_bound_one_sub_right`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

section SharpUpperBarrier

private def lowerSharpBarrier (s θ κ B y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else max 0 (twoTermTail s θ κ B y)

private lemma lowerSharpBarrier_props {s θ κ B : ℝ} (hs₀ : 0 < s) (hθ₀ : 0 < θ)
    (hκ : 0 < κ) (hB : 0 < B) :
    Continuous (lowerSharpBarrier s θ κ B) ∧
    (∀ y, 0 ≤ lowerSharpBarrier s θ κ B y ∧ lowerSharpBarrier s θ κ B y ≤ 1) ∧
    Tendsto (lowerSharpBarrier s θ κ B) atTop (𝓝 1) := by
  set r₀ : ℝ := min 1 ((κ / 2) ^ (1 / (2 * s)))
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
  have hzero_near : ∀ y ≤ r₀, lowerSharpBarrier s θ κ B y = 0 := fun y hy ↦ by
    by_cases hy0 : y ≤ 0
    · simp [lowerSharpBarrier, hy0]
    · replace hy0 : 0 < y := not_le.mp hy0
      have hy_rpow : (r₀ : ℝ) ^ (-2 * s) ≤ y ^ (-2 * s) :=
        Real.rpow_le_rpow_of_nonpos hy0 hy (by linarith)
      have hr₀_le : r₀ ≤ (κ / 2) ^ (1 / (2 * s)) := min_le_right _ _
      have hr₀_rpow : ((κ / 2) ^ (1 / (2 * s))) ^ (-2 * s) ≤ r₀ ^ (-2 * s) :=
        Real.rpow_le_rpow_of_nonpos hr₀_pos hr₀_le (by linarith)
      rw [← Real.rpow_mul (by positivity),
        show (1 / (2 * s)) * (-2 * s) = -1 by field_simp [hs₀.ne'],
        Real.rpow_neg_one] at hr₀_rpow
      have hκy : 2 ≤ κ * y ^ (-2 * s) := by
        have hm := mul_le_mul_of_nonneg_left (hr₀_rpow.trans hy_rpow) hκ.le
        have h2 : κ * (κ / 2)⁻¹ = 2 := by field_simp [hκ.ne']
        linarith
      have hBy : 0 ≤ B * y ^ (-(2 * s + θ)) := mul_nonneg hB.le (Real.rpow_nonneg hy0.le _)
      simp only [lowerSharpBarrier, not_le.mpr hy0, ↓reduceIte, twoTermTail_apply, max_eq_left_iff]
      linarith
  have hcont_pos : ContinuousOn (fun y : ℝ ↦ max (0 : ℝ) (twoTermTail s θ κ B y)) (Ioi 0) := by
    refine continuousOn_const.sup ?_
    refine (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne'))).sub
      (continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne'))
  have hcont : Continuous (lowerSharpBarrier s θ κ B) := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases lt_trichotomy y (r₀ / 2) with hlt | rfl | hgt
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) y).congr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : y < r₀)) fun z hz ↦
          (hzero_near z (le_of_lt hz)).symm)
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) (r₀ / 2)).congr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith : r₀ / 2 < r₀)) fun z hz ↦
          (hzero_near z (le_of_lt hz)).symm)
    · have hy_pos : 0 < y := by linarith
      exact (hcont_pos.continuousAt (Ioi_mem_nhds hy_pos)).congr
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hy_pos) fun z hz ↦ by
          simp [lowerSharpBarrier, not_le.mpr (mem_Ioi.mp hz)])
  have hmem : ∀ y, 0 ≤ lowerSharpBarrier s θ κ B y ∧ lowerSharpBarrier s θ κ B y ≤ 1 := fun y ↦ by
    dsimp only [lowerSharpBarrier]
    split_ifs with hy
    · exact ⟨le_rfl, zero_le_one⟩
    · replace hy : 0 < y := not_le.mp hy
      refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      rw [twoTermTail_apply]
      have h1 : 0 ≤ κ * y ^ (-2 * s) := mul_nonneg hκ.le (Real.rpow_nonneg hy.le _)
      have h2 : 0 ≤ B * y ^ (-(2 * s + θ)) := mul_nonneg hB.le (Real.rpow_nonneg hy.le _)
      linarith
  have htop : Tendsto (lowerSharpBarrier s θ κ B) atTop (𝓝 1) := by
    have ht1 : Tendsto (fun y : ℝ ↦ κ * y ^ (-(2 * s))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s)).const_mul κ
    have ht2 : Tendsto (fun y : ℝ ↦ B * y ^ (-(2 * s + θ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s + θ)).const_mul B
    have htail : Tendsto (twoTermTail s θ κ B) atTop (𝓝 1) := by
      have hsub : Tendsto (fun y : ℝ ↦ 1 - κ * y ^ (-(2 * s)) - B * y ^ (-(2 * s + θ)))
          atTop (𝓝 (1 - 0 - 0)) := (tendsto_const_nhds.sub ht1).sub ht2
      rw [show (1 : ℝ) - 0 - 0 = 1 by ring] at hsub
      exact hsub.congr fun y ↦ by
        rw [twoTermTail_apply, show (-2 * s : ℝ) = -(2 * s) by ring]
    have hmax : Tendsto (fun y : ℝ ↦ max (0 : ℝ) (twoTermTail s θ κ B y)) atTop (𝓝 (max 0 1)) :=
      tendsto_const_nhds.max htail
    rw [max_eq_right zero_le_one] at hmax
    exact hmax.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      simp [lowerSharpBarrier, not_le.mpr hy])
  exact ⟨hcont, hmem, htop⟩

private lemma lowerSharpBarrier_eq_twoTermTail {s θ κ B y : ℝ} (hy_pos : 0 < y)
    (htail_nn : 0 ≤ twoTermTail s θ κ B y) :
    lowerSharpBarrier s θ κ B y = twoTermTail s θ κ B y := by
  dsimp only [lowerSharpBarrier]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hy_pos (not_lt.mpr h), max_eq_right htail_nn]

private lemma lowerSharpBarrier_contDiffAt {s θ κ B x : ℝ} (hx_pos : 0 < x)
    (htail_pos : 0 < twoTermTail s θ κ B x) :
    ContDiffAt ℝ 2 (lowerSharpBarrier s θ κ B) x := by
  have hcd_tail : ContDiffAt ℝ 2 (twoTermTail s θ κ B) x := twoTermTail_contDiffAt hx_pos
  have hev : lowerSharpBarrier s θ κ B =ᶠ[𝓝 x] twoTermTail s θ κ B := by
    have hnhds : ∀ᶠ y in 𝓝 x, 0 < y ∧ 0 < twoTermTail s θ κ B y :=
      Filter.inter_mem (Ioi_mem_nhds hx_pos)
        (hcd_tail.continuousAt.eventually (Ioi_mem_nhds htail_pos))
    filter_upwards [hnhds] with y hy
    exact lowerSharpBarrier_eq_twoTermTail hy.1 hy.2.le
  exact hcd_tail.congr_of_eventuallyEq hev

/-- Upper bound on `fracLaplacian1D s (lowerSharpBarrier s θ κ B) x` for Pass 2 lower barrier
comparison with `B = M_B * R₁ ^ θ`. -/
private lemma lowerSharpBarrier_fracLaplacian1D_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {κ M_B : ℝ} (hκ : 0 < κ) (hMB : 1 ≤ M_B) :
    let θ : ℝ := min s (1 / 3)
    let q : ℝ := (θ + min (2 * s) 1) / 2
    ∃ C_err > 0, ∀ R₁ ≥ 2,
      (κ + M_B) * (R₁ / 2) ^ (-2 * s) ≤ 1 / 2 →
      ∀ x > R₁,
        fracLaplacian1D s (lowerSharpBarrier s θ κ (M_B * R₁ ^ θ)) x ≤
          (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) +
          C_err * (x ^ (-4 * s) + R₁ ^ (θ / (2 * s + θ)) * x ^ (-(1 + 2 * s)) +
            (1 + M_B * R₁ ^ θ) * x ^ (-(2 * s + q))) := by
  intro θ q
  have hθ_pos : 0 < θ := lt_min hs₀ (by norm_num)
  have hθ_lt_min : θ < min (2 * s) 1 := lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hq_gt_θ : θ < q := by dsimp only [q]; linarith
  have hq_lt_min : q < min (2 * s) 1 := by dsimp only [q]; linarith
  have hq_lt_one : q < 1 := hq_lt_min.trans_le (min_le_right _ _)
  have hq_lt_2s : q < 2 * s := hq_lt_min.trans_le (min_le_left _ _)
  have hc_pos : 0 < fracLaplacianConst1D s := fracLaplacianConst1D_pos hs₀ hs₁
  set C_in : ℝ := (fracLaplacianConst1D s / 2) *
    (2 * ((2 * s + θ) * (2 * s + θ + 1) * 2 ^ (2 * s + θ + 2) * (κ + M_B)) / (1 - s))
  set K₀ : ℝ := (2 * M_B) ^ (1 / (2 * s + θ)) + (2 * κ) ^ (1 / (2 * s)) + 1
  have hK₀_ge1 : 1 ≤ K₀ := by
    dsimp only [K₀]
    have hp1 : 0 ≤ (2 * M_B) ^ (1 / (2 * s + θ)) := Real.rpow_nonneg (by linarith) _
    have hp2 : 0 ≤ (2 * κ) ^ (1 / (2 * s)) := Real.rpow_nonneg (by linarith) _
    linarith
  set C_B : ℝ := fracLaplacianConst1D s * (K₀ * 2 ^ (1 + 2 * s))
  set C_C : ℝ := fracLaplacianConst1D s * (2 ^ (1 + 2 * s) * max κ 1 / (1 - q))
  have hC_in_pos : 0 < C_in := by
    dsimp only [C_in]; have := sub_pos.mpr hs₁; have := add_pos hκ (lt_of_lt_of_le zero_lt_one hMB)
    positivity
  have hC_B_pos : 0 < C_B := by dsimp only [C_B]; positivity
  have hC_C_pos : 0 < C_C := by
    dsimp only [C_C]; have := sub_pos.mpr hq_lt_one; positivity
  refine ⟨C_in + C_B + C_C + 1, by linarith, fun R₁ hR₁ hsmall x hx ↦ ?_⟩
  set B : ℝ := M_B * R₁ ^ θ
  have hR₁_pos : 0 < R₁ := by linarith
  have hB_pos : 0 < B := mul_pos (by linarith) (Real.rpow_pos_of_pos hR₁_pos _)
  have hx_pos : 0 < x := by linarith
  have hx_ge2 : 2 ≤ x := by linarith
  obtain ⟨hv_cont, hv_mem, _⟩ := lowerSharpBarrier_props hs₀ hθ_pos hκ hB_pos
  have hv_bdd : ∀ y, |lowerSharpBarrier s θ κ B y| ≤ (1 : ℝ) := fun y ↦
    abs_le.mpr ⟨by linarith [(hv_mem y).1], (hv_mem y).2⟩
  have htail_qtr : ∀ y ≥ R₁ / 2, 1 / 4 ≤ twoTermTail s θ κ B y := fun y hy ↦ by
    have hp1 : y ^ (-2 * s) ≤ (R₁ / 2) ^ (-2 * s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hy (by linarith)
    have hp2 : B * y ^ (-(2 * s + θ)) ≤ M_B * 2 ^ θ * (R₁ / 2) ^ (-2 * s) := by
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hy (by linarith : -(2 * s + θ) ≤ 0)
      calc B * y ^ (-(2 * s + θ)) ≤ M_B * R₁ ^ θ * (R₁ / 2) ^ (-(2 * s + θ)) :=
            mul_le_mul_of_nonneg_left hle hB_pos.le
        _ = M_B * R₁ ^ θ * (2 ^ (2 * s + θ) * R₁ ^ (-(2 * s + θ))) := by
            rw [Real.div_rpow hR₁_pos.le zero_le_two, Real.rpow_neg zero_le_two,
              div_inv_eq_mul, mul_comm (R₁ ^ (-(2 * s + θ)))]
        _ = M_B * 2 ^ θ * (2 ^ (2 * s) * R₁ ^ (-2 * s)) := by
            rw [Real.rpow_add two_pos (2 * s) θ,
              show M_B * R₁ ^ θ * (2 ^ (2 * s) * 2 ^ θ * R₁ ^ (-(2 * s + θ))) =
                M_B * 2 ^ θ * 2 ^ (2 * s) * (R₁ ^ θ * R₁ ^ (-(2 * s + θ))) by ring,
              ← Real.rpow_add hR₁_pos, show θ + -(2 * s + θ) = -2 * s by ring]; ring
        _ = M_B * 2 ^ θ * (R₁ / 2) ^ (-2 * s) := by
            rw [Real.div_rpow hR₁_pos.le zero_le_two, show (-2 * s : ℝ) = -(2 * s) by ring,
              Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm (R₁ ^ (-(2 * s)))]
    have h2_lt : (2 : ℝ) ^ θ ≤ 3 / 2 := by
      have h32 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ (3 : ℝ) := by norm_num
      have hp := Real.rpow_le_rpow zero_le_two h32 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at hp
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two (min_le_right s (1 / 3))).trans hp
    rw [twoTermTail_apply]
    have hm1 := mul_le_mul_of_nonneg_left hp1 hκ.le
    have hm2 : M_B * 2 ^ θ * (R₁ / 2) ^ (-2 * s) ≤ (3 / 2) * M_B * (R₁ / 2) ^ (-2 * s) := by
      have h3 := mul_le_mul_of_nonneg_left h2_lt (by linarith : 0 ≤ M_B)
      exact (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by positivity) _)).trans_eq (by ring)
    have hsum : κ * y ^ (-2 * s) + B * y ^ (-(2 * s + θ)) ≤
        (3 / 2) * ((κ + M_B) * (R₁ / 2) ^ (-2 * s)) := by
      have hκ_half : 0 ≤ κ * (R₁ / 2) ^ (-2 * s) :=
        mul_nonneg hκ.le (Real.rpow_nonneg (by positivity) _)
      linarith
    linarith
  have hv_cd : ContDiffAt ℝ 2 (lowerSharpBarrier s θ κ B) x :=
    lowerSharpBarrier_contDiffAt hx_pos (by linarith [htail_qtr x (by linarith)])
  have hsplit := fracLaplacian1D_eq_inner_add_outer hs₀ hs₁ (r := x / 2) (by positivity)
    hv_cont.aestronglyMeasurable hv_bdd hv_cd
  -- 1. Inner ball bound
  have hquad : ∀ h ∈ Metric.ball (0 : ℝ) (x / 2),
      |2 * lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B (x + h) -
        lowerSharpBarrier s θ κ B (x - h)| ≤
      2 * ((2 * s + θ) * (2 * s + θ + 1) * 2 ^ (2 * s + θ + 2) * (κ + M_B) *
        x ^ (-(2 * s + 2))) * h ^ 2 := fun h hh ↦ by
    have hh_lt : |h| < x / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hx1 : R₁ / 2 ≤ x + h := by linarith [(abs_lt.mp hh_lt).1]
    have hx2 : R₁ / 2 ≤ x - h := by linarith [(abs_lt.mp hh_lt).2]
    rw [lowerSharpBarrier_eq_twoTermTail hx_pos (by linarith [htail_qtr x (by linarith)]),
      lowerSharpBarrier_eq_twoTermTail (by linarith) (by linarith [htail_qtr (x + h) hx1]),
      lowerSharpBarrier_eq_twoTermTail (by linarith) (by linarith [htail_qtr (x - h) hx2])]
    have hB_le : |B| ≤ M_B * x ^ θ := by
      rw [abs_of_pos hB_pos]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₁_pos.le hx.le hθ_pos.le) (by linarith)
    exact abs_secondDiff_twoTermTail_le hs₀ hθ_pos hκ.le (by linarith) hB_le hx_ge2 hh
  have hinner : (fracLaplacianConst1D s / 2) * ∫ h in Metric.ball (0 : ℝ) (x / 2),
      (2 * lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B (x + h) -
        lowerSharpBarrier s θ κ B (x - h)) / |h| ^ (1 + 2 * s) ≤
      C_in * x ^ (-4 * s) := by
    have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (abs_integral_ball_secondDiff_le hs₀ hs₁ (by positivity)
        (by have := add_pos hκ (lt_of_lt_of_le zero_lt_one hMB); positivity) hquad))
      (by positivity : 0 ≤ fracLaplacianConst1D s / 2)
    have hpow : x ^ (-(2 * s + 2)) * (x / 2) ^ (2 - 2 * s) ≤ x ^ (-4 * s) := by
      have hr := Real.rpow_le_rpow (by positivity) (by linarith : x / 2 ≤ x)
        (by linarith : 0 ≤ 2 - 2 * s)
      refine (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hx_pos.le _)).trans_eq ?_
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    exact hmul.trans ((by dsimp only [C_in]; ring :
      (fracLaplacianConst1D s / 2) * ((2 * ((2 * s + θ) * (2 * s + θ + 1) * 2 ^ (2 * s + θ + 2) *
        (κ + M_B) * x ^ (-(2 * s + 2))) / (1 - s)) * (x / 2) ^ (2 - 2 * s)) =
      C_in * (x ^ (-(2 * s + 2)) * (x / 2) ^ (2 - 2 * s))).le.trans
      (mul_le_mul_of_nonneg_left hpow hC_in_pos.le))
  -- 2. Outer integral decomposition
  have hcompl_eq : (Metric.ball x (x / 2))ᶜ = Iic (x / 2) ∪ Ici (3 * x / 2) := by
    convert compl_ball_eq_Iic_union_Ici (x := x) (r := x / 2) using 2 <;> ring
  have hcompl_int : IntegrableOn (fun y : ℝ ↦
      (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s))
      (Iic (x / 2) ∪ Ici (3 * x / 2)) volume := by
    rw [← hcompl_eq]
    simpa [Module.finrank_self ℝ, Real.norm_eq_abs] using
      integrableOn_sub_div_norm_compl_ball (E := ℝ) hs₀ hv_cont.aestronglyMeasurable hv_bdd x
        (by positivity : 0 < x / 2)
  -- Region D: `y ≥ 3 * x / 2` gives `≤ 0`
  have hright_nonpos : ∫ y in Ici (3 * x / 2),
      (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s) ≤ 0 :=
    setIntegral_nonpos measurableSet_Ici fun y hy ↦ by
      have hy_ge : 3 * x / 2 ≤ y := mem_Ici.mp hy
      rw [lowerSharpBarrier_eq_twoTermTail hx_pos (by linarith [htail_qtr x (by linarith)]),
        lowerSharpBarrier_eq_twoTermTail (by linarith) (by linarith [htail_qtr y (by linarith)]),
        twoTermTail_apply, twoTermTail_apply]
      have hp1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx_pos (by linarith : x ≤ y) (by linarith : -2 * s ≤ 0)) hκ.le
      have hp2 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx_pos (by linarith : x ≤ y)
          (by linarith : -(2 * s + θ) ≤ 0)) hB_pos.le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _)
  -- Split `Iic (x / 2) = Iic 0 ∪ Ioc 0 (x / 2)`
  have hIic_split : Iic (x / 2) = Iic 0 ∪ Ioc 0 (x / 2) :=
    (Iic_union_Ioc_eq_Iic (by positivity)).symm
  have hleft_int := hcompl_int.mono_set subset_union_left
  -- Region A: `Iic 0`
  have hRegA : ∫ y in Iic (0 : ℝ),
      (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s) ≤
      x ^ (-2 * s) / (2 * s) := by
    refine (setIntegral_mono_on (hleft_int.mono_set (by rw [hIic_split]; exact subset_union_left))
      (integrableOn_Iic_sub_rpow hs₀ hx_pos) measurableSet_Iic fun y hy ↦ ?_).trans_eq
      (integral_Iic_zero_sub_rpow hs₀ hx_pos)
    have hxy : 0 < x - y := by linarith [mem_Iic.mp hy]
    rw [abs_of_pos hxy, Real.rpow_neg hxy.le, ← one_div,
      show lowerSharpBarrier s θ κ B y = 0 by simp [lowerSharpBarrier, mem_Iic.mp hy], sub_zero]
    exact div_le_div_of_nonneg_right (hv_mem x).2 (Real.rpow_nonneg hxy.le _)
  -- Cutoff `R_cut0 := min (x / 2) (K₀ * R₁ ^ (θ / (2 * s + θ)))` for `Ioc 0 (x / 2)`
  set R_z : ℝ := K₀ * R₁ ^ (θ / (2 * s + θ))
  have hRz_ge1 : 1 ≤ R_z := by
    have hp : 1 ≤ R₁ ^ (θ / (2 * s + θ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ K₀ * R₁ ^ (θ / (2 * s + θ)) := mul_le_mul hK₀_ge1 hp zero_le_one (by linarith)
  have htail_pos_of_gt : ∀ y > R_z, 0 < twoTermTail s θ κ B y := fun y hy ↦ by
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (hRz_ge1.trans hy.le)
    have hy_gt_κ : (2 * κ) ^ (1 / (2 * s)) < y := by
      have h1 : (2 * κ) ^ (1 / (2 * s)) < K₀ := by
        dsimp only [K₀]
        linarith [Real.rpow_nonneg (by linarith : 0 ≤ 2 * M_B) (1 / (2 * s + θ))]
      have h2 : K₀ ≤ R_z := le_mul_of_one_le_right (by linarith)
        (Real.one_le_rpow (by linarith) (by positivity))
      linarith
    have hκ_half : κ * y ^ (-2 * s) < 1 / 2 := by
      have hp := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos (by positivity) _) hy_gt_κ
        (by linarith : -2 * s < 0)
      rw [← Real.rpow_mul (by positivity),
        show (1 / (2 * s)) * (-2 * s) = -1 by field_simp [hs₀.ne'],
        Real.rpow_neg_one] at hp
      have hm := mul_lt_mul_of_pos_left hp hκ
      have h2 : κ * (2 * κ)⁻¹ = 1 / 2 := by field_simp [hκ.ne']
      linarith
    have hy_gt_B : (2 * M_B) ^ (1 / (2 * s + θ)) * R₁ ^ (θ / (2 * s + θ)) < y := by
      have h1 : (2 * M_B) ^ (1 / (2 * s + θ)) < K₀ := by
        dsimp only [K₀]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * κ) (1 / (2 * s))]
      exact (mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hR₁_pos _)).trans hy
    have hB_half : B * y ^ (-(2 * s + θ)) < 1 / 2 := by
      have hbase_pos : 0 < (2 * M_B) ^ (1 / (2 * s + θ)) * R₁ ^ (θ / (2 * s + θ)) :=
        mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos hR₁_pos _)
      have hp := Real.rpow_lt_rpow_of_neg hbase_pos hy_gt_B (by linarith : -(2 * s + θ) < 0)
      rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hR₁_pos.le _),
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul hR₁_pos.le,
        show (1 / (2 * s + θ)) * -(2 * s + θ) = -1 by field_simp [(by linarith : 2 * s + θ ≠ 0)],
        show (θ / (2 * s + θ)) * -(2 * s + θ) = -θ by field_simp [(by linarith : 2 * s + θ ≠ 0)],
        Real.rpow_neg_one] at hp
      have hm := mul_lt_mul_of_pos_left hp hB_pos
      have h2 : B * ((2 * M_B)⁻¹ * R₁ ^ (-θ)) = 1 / 2 := by
        dsimp only [B]
        rw [Real.rpow_neg hR₁_pos.le]
        have hne : R₁ ^ θ ≠ 0 := (Real.rpow_pos_of_pos hR₁_pos _).ne'
        field_simp [hne, (by linarith : M_B ≠ 0)]
      linarith
    rw [twoTermTail_apply]; linarith
  -- Bound on `Ioc 0 (x / 2)` by splitting at `R_m := min (x / 2) R_z`
  set R_m : ℝ := min (x / 2) R_z
  have hRm_pos : 0 < R_m := lt_min (by positivity) (lt_of_lt_of_le zero_lt_one hRz_ge1)
  have hRm_le : R_m ≤ x / 2 := min_le_left _ _
  have hIoc_split : Ioc 0 (x / 2) = Ioc 0 R_m ∪ Ioc R_m (x / 2) :=
    (Ioc_union_Ioc_eq_Ioc hRm_pos.le hRm_le).symm
  have hIoc_int : IntegrableOn (fun y : ℝ ↦
      (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s))
      (Ioc 0 (x / 2)) volume :=
    hleft_int.mono_set (hIic_split ▸ subset_union_right)
  -- Region B: `Ioc 0 R_m`
  have hRegB : ∫ y in Ioc 0 R_m,
      (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s) ≤
      (K₀ * 2 ^ (1 + 2 * s)) * (R₁ ^ (θ / (2 * s + θ)) * x ^ (-(1 + 2 * s))) := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (x / 2) ^ (-(1 + 2 * s))) (Ioc 0 R_m) volume := by
      simp
    refine (setIntegral_mono_on (hIoc_int.mono_set (hIoc_split ▸ subset_union_left))
      hconst_int measurableSet_Ioc fun y hy ↦ ?_).trans ?_
    · have hy_le : y ≤ x / 2 := hy.2.trans hRm_le
      have hxy : x / 2 ≤ x - y := by linarith
      rw [abs_of_pos (by linarith : 0 < x - y)]
      calc (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / (x - y) ^ (1 + 2 * s)
          ≤ 1 / (x - y) ^ (1 + 2 * s) :=
            div_le_div_of_nonneg_right (by linarith [(hv_mem x).2, (hv_mem y).1])
              (Real.rpow_nonneg (by linarith) _)
        _ ≤ 1 / (x / 2) ^ (1 + 2 * s) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) hxy (by linarith))
        _ = (x / 2) ^ (-(1 + 2 * s)) := by rw [one_div, Real.rpow_neg (by positivity)]
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le hRm_pos.le, smul_eq_mul, sub_zero,
        Real.div_rpow hx_pos.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul]
      have hRm_Rz : R_m ≤ K₀ * R₁ ^ (θ / (2 * s + θ)) := min_le_right _ _
      exact (mul_le_mul_of_nonneg_right hRm_Rz (by positivity)).trans_eq (by ring)
  -- Region C: `Ioc R_m (x / 2)`
  have hRegC : ∫ y in Ioc R_m (x / 2),
      (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s) ≤
      (2 ^ (1 + 2 * s) * max κ 1 / (1 - q)) * ((1 + B) * x ^ (-(2 * s + q))) := by
    rcases le_or_gt (x / 2) R_z with hcase | hcase
    · rw [show R_m = x / 2 from min_eq_left hcase, Ioc_self, setIntegral_empty]
      have := sub_pos.mpr hq_lt_one; positivity
    · have hRm_eq : R_m = R_z := min_eq_right hcase.le
      have hint_q : IntegrableOn
          (fun y : ℝ ↦ (2 ^ (1 + 2 * s) * max κ 1 * (1 + B) * x ^ (-(1 + 2 * s))) * y ^ (-q))
          (Ioc R_m (x / 2)) volume :=
        (integrableOn_Ioc_rpow_neg hRm_pos).const_mul _
      refine (setIntegral_mono_on (hIoc_int.mono_set (hIoc_split ▸ subset_union_right))
        hint_q measurableSet_Ioc fun y hy ↦ ?_).trans ?_
      · have hy_gt_Rz : R_z < y := hRm_eq ▸ hy.1
        have hy_ge1 : 1 ≤ y := hRz_ge1.trans hy_gt_Rz.le
        have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
        have hxy_ge : x / 2 ≤ x - y := by linarith [hy.2]
        rw [abs_of_pos (by linarith : 0 < x - y),
          lowerSharpBarrier_eq_twoTermTail hy_pos (htail_pos_of_gt y hy_gt_Rz).le,
          twoTermTail_apply]
        have hnum : lowerSharpBarrier s θ κ B x -
            (1 - κ * y ^ (-2 * s) - B * y ^ (-(2 * s + θ))) ≤
            max κ 1 * (1 + B) * y ^ (-q) := by
          have hp1 : y ^ (-2 * s) ≤ y ^ (-q) :=
            Real.rpow_le_rpow_of_exponent_le hy_ge1 (by linarith)
          have hp2 : y ^ (-(2 * s + θ)) ≤ y ^ (-q) :=
            Real.rpow_le_rpow_of_exponent_le hy_ge1 (by linarith)
          have hm1 : κ * y ^ (-2 * s) ≤ max κ 1 * y ^ (-q) :=
            mul_le_mul (le_max_left _ _) hp1 (Real.rpow_nonneg hy_pos.le _) (by positivity)
          have hm2 : B * y ^ (-(2 * s + θ)) ≤ max κ 1 * B * y ^ (-q) := by
            have h1 : B ≤ max κ 1 * B := le_mul_of_one_le_left hB_pos.le (le_max_right _ _)
            exact mul_le_mul h1 hp2 (Real.rpow_nonneg hy_pos.le _) (by positivity)
          linarith [(hv_mem x).2]
        have hden : (x - y) ^ (-(1 + 2 * s)) ≤ 2 ^ (1 + 2 * s) * x ^ (-(1 + 2 * s)) := by
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) hxy_ge (by linarith)).trans_eq ?_
          rw [Real.div_rpow hx_pos.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
            mul_comm]
        rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith : 0 ≤ x - y)]
        exact (mul_le_mul hnum hden (Real.rpow_nonneg (by linarith) _) (by positivity)).trans_eq
          (by ring)
      · rw [integral_const_mul]
        have hint_le := integral_Ioc_rpow_neg_le hq_lt_one (hRm_eq ▸ hRz_ge1) hRm_le
        have hxhalf : (x / 2) ^ (1 - q) ≤ x ^ (1 - q) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (sub_pos.mpr hq_lt_one).le
        have hint_le2 : ∫ y in Ioc R_m (x / 2), y ^ (-q) ≤ x ^ (1 - q) / (1 - q) :=
          hint_le.trans (div_le_div_of_nonneg_right hxhalf (sub_pos.mpr hq_lt_one).le)
        refine (mul_le_mul_of_nonneg_left hint_le2 (by positivity)).trans_eq ?_
        have hpow_eq : x ^ (-(1 + 2 * s)) * x ^ (1 - q) = x ^ (-(2 * s + q)) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        calc (2 ^ (1 + 2 * s) * max κ 1 * (1 + B) * x ^ (-(1 + 2 * s))) * (x ^ (1 - q) / (1 - q))
            = (2 ^ (1 + 2 * s) * max κ 1 / (1 - q)) * (1 + B) *
                (x ^ (-(1 + 2 * s)) * x ^ (1 - q)) := by ring
          _ = (2 ^ (1 + 2 * s) * max κ 1 / (1 - q)) * ((1 + B) * x ^ (-(2 * s + q))) := by
              rw [hpow_eq]; ring
  -- Combine all pieces
  have hdisj_compl : Disjoint (Iic (x / 2)) (Ici (3 * x / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]
  have hdisj_Iic : Disjoint (Iic (0 : ℝ)) (Ioc 0 (x / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, h2.1]
  have hdisj_Ioc : Disjoint (Ioc 0 R_m) (Ioc R_m (x / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have houter_eq : ∫ y in (Metric.ball x (x / 2))ᶜ,
      (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s) =
      (∫ y in Iic 0,
        (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s)) +
      ((∫ y in Ioc 0 R_m,
        (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s)) +
      (∫ y in Ioc R_m (x / 2),
        (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s))) +
      (∫ y in Ici (3 * x / 2),
        (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s)) := by
    rw [hcompl_eq, setIntegral_union hdisj_compl measurableSet_Ici hleft_int
      (hcompl_int.mono_set subset_union_right)]
    congr 1
    rw [hIic_split, setIntegral_union hdisj_Iic measurableSet_Ioc
      (hleft_int.mono_set (hIic_split ▸ subset_union_left)) hIoc_int]
    congr 1
    rw [hIoc_split, setIntegral_union hdisj_Ioc measurableSet_Ioc
      (hIoc_int.mono_set (hIoc_split ▸ subset_union_left))
      (hIoc_int.mono_set (hIoc_split ▸ subset_union_right))]
  rw [hsplit, houter_eq]
  have houter_le : fracLaplacianConst1D s *
      ((∫ y in Iic 0,
        (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s)) +
      ((∫ y in Ioc 0 R_m,
        (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s)) +
      (∫ y in Ioc R_m (x / 2),
        (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s))) +
      (∫ y in Ici (3 * x / 2),
        (lowerSharpBarrier s θ κ B x - lowerSharpBarrier s θ κ B y) / |x - y| ^ (1 + 2 * s))) ≤
      (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) +
      C_B * (R₁ ^ (θ / (2 * s + θ)) * x ^ (-(1 + 2 * s))) +
      C_C * ((1 + B) * x ^ (-(2 * s + q))) := by
    have hsum := add_le_add (add_le_add hRegA (add_le_add hRegB hRegC)) hright_nonpos
    exact (mul_le_mul_of_nonneg_left hsum hc_pos.le).trans_eq (by dsimp only [C_B, C_C]; ring)
  set C_tot : ℝ := C_in + C_B + C_C + 1
  have hle1 : C_in * x ^ (-4 * s) ≤ C_tot * x ^ (-4 * s) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (Real.rpow_nonneg hx_pos.le _)
  have hle2 : C_B * (R₁ ^ (θ / (2 * s + θ)) * x ^ (-(1 + 2 * s))) ≤
      C_tot * (R₁ ^ (θ / (2 * s + θ)) * x ^ (-(1 + 2 * s))) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith)
      (mul_nonneg (Real.rpow_nonneg hR₁_pos.le _) (Real.rpow_nonneg hx_pos.le _))
  have hle3 : C_C * ((1 + B) * x ^ (-(2 * s + q))) ≤
      C_tot * ((1 + B) * x ^ (-(2 * s + q))) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith)
      (mul_nonneg (by linarith) (Real.rpow_nonneg hx_pos.le _))
  dsimp only [B] at houter_le hle3 ⊢
  linarith

/-- Pass 2 sharp upper bound on `1 - u x` via `lowerSharpBarrier`. -/
theorem exists_sharp_upper_bound_one_sub_right {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W) (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_top : Tendsto u atTop (𝓝 1)) :
    let θ : ℝ := min s (1 / 3)
    ∃ C₁ > 0, ∀ x ≥ 1,
      1 - u x ≤ (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1)) * x ^ (-2 * s) +
        C₁ * x ^ (-(2 * s + θ)) := by
  intro θ
  have hθ_pos : 0 < θ := lt_min hs₀ (by norm_num)
  have hθ_lt_min : θ < min (2 * s) 1 := lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  set q : ℝ := (θ + min (2 * s) 1) / 2
  have hq_gt_θ : θ < q := by dsimp only [q]; linarith
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu_diff x).continuousAt
  have hu_bdd : ∀ y, |u y| ≤ (1 : ℝ) := fun y ↦
    abs_le.mpr ⟨by linarith [(hu_range y).1], (hu_range y).2⟩
  obtain ⟨C₀, hC₀_pos, hdecay₀⟩ := exists_rpow_decay_right hs₀ hs₁
    (hW.of_le (by norm_num)) hW1 hW1'' hu_range hu_diff hu_eq hu_top
  obtain ⟨δ₀, K_W, hδ₀_pos, _, hKW_nn, hW_mono, hW_taylor⟩ :=
    exists_well_taylor_params hW hW1 hW1''
  set a₁ : ℝ := deriv (deriv W) 1
  have ha₁_pos : 0 < a₁ := hW1''
  set κ : ℝ := fracLaplacianConst1D s / (2 * s * a₁)
  have hc_pos : 0 < fracLaplacianConst1D s := fracLaplacianConst1D_pos hs₀ hs₁
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  set M_B : ℝ := max 1 C₀
  have hMB_ge1 : 1 ≤ M_B := le_max_left _ _
  have hMB_geC₀ : C₀ ≤ M_B := le_max_right _ _
  obtain ⟨R_u, hR_u⟩ := eventually_atTop.mp
    (hu_top.eventually (Ici_mem_nhds (by linarith : 1 - δ₀ < 1)))
  obtain ⟨C_err, hCerr_pos, hfl_est⟩ :=
    lowerSharpBarrier_fracLaplacian1D_le hs₀ hs₁ hκ_pos hMB_ge1
  -- Choose `R₁` large enough simultaneously for all smallness conditions via `Tendsto` at `atTop`
  have ht_small1 : Tendsto (fun R : ℝ ↦ (κ + M_B) * (R / 2) ^ (-(2 * s))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s)).comp
      (tendsto_id.atTop_div_const two_pos)).const_mul (κ + M_B)
  have ht_small2 : Tendsto (fun R : ℝ ↦ (κ + M_B) * R ^ (-(2 * s))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s)).const_mul (κ + M_B)
  have ht_err1 : Tendsto (fun R : ℝ ↦
      (C_err + K_W * (κ + M_B) ^ 2) / (a₁ * M_B) * R ^ (-(2 * s))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s)).const_mul _
  have ht_err2 : Tendsto (fun R : ℝ ↦
      (C_err / (a₁ * M_B)) * R ^ (-(2 * s / (2 * s + θ)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * s / (2 * s + θ))).const_mul _
  have ht_err3 : Tendsto (fun R : ℝ ↦
      (2 * C_err / a₁) * R ^ (-(q - θ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hq_gt_θ)).const_mul _
  have hev : ∀ᶠ R : ℝ in atTop,
      max 2 R_u ≤ R ∧
      (κ + M_B) * (R / 2) ^ (-(2 * s)) < 1 / 2 ∧
      (κ + M_B) * R ^ (-(2 * s)) < δ₀ ∧
      (C_err + K_W * (κ + M_B) ^ 2) / (a₁ * M_B) * R ^ (-(2 * s)) < 1 / 4 ∧
      (C_err / (a₁ * M_B)) * R ^ (-(2 * s / (2 * s + θ))) < 1 / 4 ∧
      (2 * C_err / a₁) * R ^ (-(q - θ)) < 1 / 4 :=
    (eventually_ge_atTop (max 2 R_u)).and <|
      (ht_small1.eventually (gt_mem_nhds (by norm_num))).and <|
      (ht_small2.eventually (gt_mem_nhds hδ₀_pos)).and <|
      (ht_err1.eventually (gt_mem_nhds (by norm_num))).and <|
      (ht_err2.eventually (gt_mem_nhds (by norm_num))).and <|
      (ht_err3.eventually (gt_mem_nhds (by norm_num)))
  obtain ⟨R₁, hR₁_ge, hsm1, hsm2, herr1, herr2, herr3⟩ := hev.exists
  have hR₁_ge2 : 2 ≤ R₁ := (le_max_left 2 R_u).trans hR₁_ge
  have hR₁_pos : 0 < R₁ := by linarith
  set B : ℝ := M_B * R₁ ^ θ
  have hB_pos : 0 < B := mul_pos (by linarith) (Real.rpow_pos_of_pos hR₁_pos _)
  have hB_ge1 : 1 ≤ B := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ M_B * R₁ ^ θ := mul_le_mul hMB_ge1
          (Real.one_le_rpow (by linarith) hθ_pos.le) zero_le_one (by linarith)
  obtain ⟨hv_cont, hv_mem, hv_top⟩ := lowerSharpBarrier_props hs₀ hθ_pos hκ_pos hB_pos
  have hv_bdd : ∀ y, |lowerSharpBarrier s θ κ B y| ≤ (1 : ℝ) := fun y ↦
    abs_le.mpr ⟨by linarith [(hv_mem y).1], (hv_mem y).2⟩
  have hsm1' : (κ + M_B) * (R₁ / 2) ^ (-2 * s) ≤ 1 / 2 := by
    rw [show (-2 * s : ℝ) = -(2 * s) by ring]; exact hsm1.le
  have hv_eq_tail : ∀ x ≥ R₁, lowerSharpBarrier s θ κ B x = twoTermTail s θ κ B x := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith
    have ht : κ * x ^ (-2 * s) + B * x ^ (-(2 * s + θ)) ≤ (κ + M_B) * R₁ ^ (-(2 * s)) := by
      have hp1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR₁_pos hx (by linarith : -2 * s ≤ 0)) hκ_pos.le
      have hp2 : B * x ^ (-(2 * s + θ)) ≤ M_B * R₁ ^ (-2 * s) := by
        have hle := Real.rpow_le_rpow_of_nonpos hR₁_pos hx (by linarith : -(2 * s + θ) ≤ 0)
        calc B * x ^ (-(2 * s + θ)) ≤ M_B * R₁ ^ θ * R₁ ^ (-(2 * s + θ)) :=
              mul_le_mul_of_nonneg_left hle hB_pos.le
          _ = M_B * (R₁ ^ θ * R₁ ^ (-(2 * s + θ))) := by ring
          _ = M_B * R₁ ^ (-2 * s) := by
              rw [← Real.rpow_add hR₁_pos, show θ + -(2 * s + θ) = -2 * s by ring]
      rw [show -(2 * s) = -2 * s by ring]; linarith
    exact lowerSharpBarrier_eq_twoTermTail hx_pos
      (by rw [twoTermTail_apply]; linarith [hsm2, ‹δ₀ ≤ 1 / 4›])
  -- Apply `barrier_lower_le` on `(R₁, ∞)`
  have hv_le_u : ∀ y : ℝ, lowerSharpBarrier s θ κ B y ≤ u y :=
    barrier_lower_le hs₀ hs₁ hv_cont hu_cont hv_bdd hu_bdd hv_top hu_top (R_cut := R₁)
      (fun y hy ↦ by
        by_cases hy0 : y ≤ 0
        · simp [lowerSharpBarrier, hy0, (hu_range y).1]
        · replace hy0 : 0 < y := not_le.mp hy0
          rcases lt_or_ge y 1 with hy1 | hy1
          · have hBy : 1 ≤ B * y ^ (-(2 * s + θ)) := by
              have hp : 1 ≤ y ^ (-(2 * s + θ)) :=
                Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy1.le (by linarith)
              calc (1 : ℝ) = 1 * 1 := by ring
                _ ≤ B * y ^ (-(2 * s + θ)) := mul_le_mul hB_ge1 hp zero_le_one hB_pos.le
            have hκy : 0 ≤ κ * y ^ (-2 * s) := mul_nonneg hκ_pos.le (Real.rpow_nonneg hy0.le _)
            simp only [lowerSharpBarrier, not_le.mpr hy0, ↓reduceIte, twoTermTail_apply]
            exact max_le (hu_range y).1 (by linarith [(hu_range y).1])
          · have hBy : C₀ * y ^ (-2 * s) ≤ B * y ^ (-(2 * s + θ)) := by
              have hratio : 1 ≤ (R₁ / y) ^ θ :=
                Real.one_le_rpow ((one_le_div hy0).mpr hy) hθ_pos.le
              rw [Real.div_rpow hR₁_pos.le hy0.le, div_eq_mul_inv, ← Real.rpow_neg hy0.le] at hratio
              calc C₀ * y ^ (-2 * s) ≤ M_B * 1 * y ^ (-2 * s) := by
                    rw [mul_one]
                    exact mul_le_mul_of_nonneg_right hMB_geC₀ (Real.rpow_nonneg hy0.le _)
                _ ≤ M_B * (R₁ ^ θ * y ^ (-θ)) * y ^ (-2 * s) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hratio (by linarith))
                      (Real.rpow_nonneg hy0.le _)
                _ = B * (y ^ (-θ) * y ^ (-2 * s)) := by dsimp only [B]; ring
                _ = B * y ^ (-(2 * s + θ)) := by
                    rw [← Real.rpow_add hy0, show -θ + -2 * s = -(2 * s + θ) by ring]
            have hκy : 0 ≤ κ * y ^ (-2 * s) := mul_nonneg hκ_pos.le (Real.rpow_nonneg hy0.le _)
            have hu_ge : 1 - C₀ * y ^ (-2 * s) ≤ u y := by linarith [hdecay₀ y hy1]
            simp only [lowerSharpBarrier, not_le.mpr hy0, ↓reduceIte, twoTermTail_apply]
            exact max_le (hu_range y).1 (by linarith))
      (fun x hx ↦ lowerSharpBarrier_contDiffAt (by linarith) (by
        have heq := hv_eq_tail x hx.le
        have hpos : 0 < twoTermTail s θ κ B x := by
          rw [twoTermTail_apply]
          have hp1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hR₁_pos hx.le (by linarith : -2 * s ≤ 0)) hκ_pos.le
          have hp2 : B * x ^ (-(2 * s + θ)) ≤ M_B * R₁ ^ (-2 * s) := by
            have hle := Real.rpow_le_rpow_of_nonpos hR₁_pos hx.le (by linarith : -(2 * s + θ) ≤ 0)
            calc B * x ^ (-(2 * s + θ)) ≤ M_B * R₁ ^ θ * R₁ ^ (-(2 * s + θ)) :=
                  mul_le_mul_of_nonneg_left hle hB_pos.le
              _ = M_B * (R₁ ^ θ * R₁ ^ (-(2 * s + θ))) := by ring
              _ = M_B * R₁ ^ (-2 * s) := by
                  rw [← Real.rpow_add hR₁_pos, show θ + -(2 * s + θ) = -2 * s by ring]
          have hsm : (κ + M_B) * R₁ ^ (-2 * s) < δ₀ := by
            simpa [show (-2 * s : ℝ) = -(2 * s) by ring] using hsm2
          linarith [‹δ₀ ≤ 1 / 4›]
        exact hpos))
      (fun x _ ↦ hu_diff x)
      (fun x hx hux ↦ by
        have hx_pos : 0 < x := by linarith
        set t : ℝ := κ * x ^ (-2 * s) + B * x ^ (-(2 * s + θ))
        have ht_pos : 0 < t := by
          dsimp only [t]
          exact add_pos (mul_pos hκ_pos (Real.rpow_pos_of_pos hx_pos _))
            (mul_pos hB_pos (Real.rpow_pos_of_pos hx_pos _))
        have ht_le_x : t ≤ (κ + M_B) * x ^ (-2 * s) := by
          dsimp only [t, B]
          have hrat : R₁ ^ θ * x ^ (-(2 * s + θ)) ≤ x ^ (-2 * s) := by
            have hrp : R₁ ^ θ ≤ x ^ θ := Real.rpow_le_rpow hR₁_pos.le hx.le hθ_pos.le
            calc R₁ ^ θ * x ^ (-(2 * s + θ)) ≤ x ^ θ * x ^ (-(2 * s + θ)) :=
                  mul_le_mul_of_nonneg_right hrp (Real.rpow_nonneg hx_pos.le _)
              _ = x ^ (-2 * s) := by
                  rw [← Real.rpow_add hx_pos, show θ + -(2 * s + θ) = -2 * s by ring]
          have hm := mul_le_mul_of_nonneg_left hrat (by linarith : 0 ≤ M_B)
          linarith
        have ht_lt_δ₀ : t < δ₀ := by
          refine ht_le_x.trans_lt ?_
          have hle := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hR₁_pos hx.le (by linarith : -2 * s ≤ 0))
            (by linarith : 0 ≤ κ + M_B)
          exact hle.trans_lt (by simpa [show (-2 * s : ℝ) = -(2 * s) by ring] using hsm2)
        have hv_x : lowerSharpBarrier s θ κ B x = 1 - t := by
          rw [hv_eq_tail x hx.le, twoTermTail_apply]; dsimp only [t]; ring
        -- Taylor lower bound on `-deriv W (v x)`
        have hW_v : (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) +
            a₁ * B * x ^ (-(2 * s + θ)) - K_W * (κ + M_B) ^ 2 * x ^ (-4 * s) ≤
            -deriv W (lowerSharpBarrier s θ κ B x) := by
          rw [hv_x]
          have htay := (abs_le.mp (hW_taylor t ⟨ht_pos.le, ht_lt_δ₀.le⟩)).2
          have ht_sq : t ^ 2 ≤ (κ + M_B) ^ 2 * x ^ (-4 * s) := by
            have hsq := mul_le_mul ht_le_x ht_le_x ht_pos.le (by positivity)
            refine (by ring_nf : t ^ 2 = t * t) ▸ hsq.trans_eq ?_
            calc ((κ + M_B) * x ^ (-2 * s)) * ((κ + M_B) * x ^ (-2 * s))
                = (κ + M_B) ^ 2 * (x ^ (-2 * s) * x ^ (-2 * s)) := by ring
              _ = (κ + M_B) ^ 2 * x ^ (-4 * s) := by
                  rw [← Real.rpow_add hx_pos, show -2 * s + -2 * s = -4 * s by ring]
          have hKW_sq := mul_le_mul_of_nonneg_left ht_sq hKW_nn
          have ha₁_t : a₁ * t = (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) +
              a₁ * B * x ^ (-(2 * s + θ)) := by
            dsimp only [t, κ]
            have hcancel : a₁ * (fracLaplacianConst1D s / (2 * s * a₁)) =
                fracLaplacianConst1D s / (2 * s) := by field_simp [ha₁_pos.ne', hs₀.ne']
            calc a₁ * (fracLaplacianConst1D s / (2 * s * a₁) * x ^ (-2 * s) +
                  B * x ^ (-(2 * s + θ)))
                = a₁ * (fracLaplacianConst1D s / (2 * s * a₁)) * x ^ (-2 * s) +
                  a₁ * B * x ^ (-(2 * s + θ)) := by ring
              _ = (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) +
                  a₁ * B * x ^ (-(2 * s + θ)) := by rw [hcancel]
          linarith
        -- Bound each error term against `(1 / 4) * a₁ * B * x ^ (-(2 * s + θ))`
        have hfl := hfl_est R₁ hR₁_ge2 hsm1' x hx
        have he1 : (C_err + K_W * (κ + M_B) ^ 2) * x ^ (-4 * s) <
            (1 / 4) * (a₁ * B * x ^ (-(2 * s + θ))) := by
          have hexp' : x ^ (-4 * s) ≤ R₁ ^ (-(2 * s)) * R₁ ^ θ * x ^ (-(2 * s + θ)) := by
            have h1 : x ^ (-4 * s) = x ^ (-(2 * s - θ)) * x ^ (-(2 * s + θ)) := by
              rw [← Real.rpow_add hx_pos]; congr 1; ring
            have h2 : x ^ (-(2 * s - θ)) ≤ R₁ ^ (-(2 * s - θ)) :=
              Real.rpow_le_rpow_of_nonpos hR₁_pos hx.le
                (by have := min_le_left s (1 / 3); linarith)
            have h3 : R₁ ^ (-(2 * s - θ)) = R₁ ^ (-(2 * s)) * R₁ ^ θ := by
              rw [← Real.rpow_add hR₁_pos]; congr 1; ring
            rw [h1]; exact mul_le_mul_of_nonneg_right (h3 ▸ h2) (Real.rpow_nonneg hx_pos.le _)
          have hm1 := mul_le_mul_of_nonneg_left hexp'
            (by positivity : 0 ≤ C_err + K_W * (κ + M_B) ^ 2)
          have hm2 : (C_err + K_W * (κ + M_B) ^ 2) * (R₁ ^ (-(2 * s)) * R₁ ^ θ) <
              (1 / 4) * (a₁ * B) := by
            have hlt := mul_lt_mul_of_pos_right herr1
              (mul_pos (mul_pos ha₁_pos (by linarith : 0 < M_B)) (Real.rpow_pos_of_pos hR₁_pos θ))
            have hsimp : (C_err + K_W * (κ + M_B) ^ 2) / (a₁ * M_B) * R₁ ^ (-(2 * s)) *
                (a₁ * M_B * R₁ ^ θ) =
                (C_err + K_W * (κ + M_B) ^ 2) * (R₁ ^ (-(2 * s)) * R₁ ^ θ) := by
              have hne : a₁ * M_B ≠ 0 := (mul_pos ha₁_pos (by linarith)).ne'
              field_simp [hne]
            rw [hsimp] at hlt
            dsimp only [B]; linarith
          exact (hm1.trans_lt ((by ring :
            (C_err + K_W * (κ + M_B) ^ 2) * (R₁ ^ (-(2 * s)) * R₁ ^ θ * x ^ (-(2 * s + θ))) =
            ((C_err + K_W * (κ + M_B) ^ 2) * (R₁ ^ (-(2 * s)) * R₁ ^ θ)) *
              x ^ (-(2 * s + θ))) ▸
            mul_lt_mul_of_pos_right hm2 (Real.rpow_pos_of_pos hx_pos _))).trans_eq (by ring)
        have he2 : C_err * (R₁ ^ (θ / (2 * s + θ)) * x ^ (-(1 + 2 * s))) <
            (1 / 4) * (a₁ * B * x ^ (-(2 * s + θ))) := by
          have h1θ : 0 < 1 - θ := by have := min_le_right s (1 / 3); linarith
          have hx_pow : x ^ (-(1 + 2 * s)) ≤ R₁ ^ (-(1 - θ)) * x ^ (-(2 * s + θ)) := by
            have h1 : x ^ (-(1 + 2 * s)) = x ^ (-(1 - θ)) * x ^ (-(2 * s + θ)) := by
              rw [← Real.rpow_add hx_pos]; congr 1; ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hR₁_pos hx.le (by linarith))
              (Real.rpow_nonneg hx_pos.le _)
          have hR_pow : R₁ ^ (θ / (2 * s + θ)) * R₁ ^ (-(1 - θ)) =
              R₁ ^ (-(2 * s / (2 * s + θ))) * R₁ ^ θ := by
            rw [← Real.rpow_add hR₁_pos, ← Real.rpow_add hR₁_pos]; congr 1
            have hne : 2 * s + θ ≠ 0 := by linarith
            field_simp [hne]; ring
          have hm1 : C_err * (R₁ ^ (θ / (2 * s + θ)) * x ^ (-(1 + 2 * s))) ≤
              (C_err * (R₁ ^ (-(2 * s / (2 * s + θ))) * R₁ ^ θ)) * x ^ (-(2 * s + θ)) := by
            have hmul := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hx_pow (Real.rpow_nonneg hR₁_pos.le (θ / (2 * s + θ))))
              hCerr_pos.le
            exact hmul.trans_eq (by
              calc C_err * (R₁ ^ (θ / (2 * s + θ)) * (R₁ ^ (-(1 - θ)) * x ^ (-(2 * s + θ))))
                  = C_err * (R₁ ^ (θ / (2 * s + θ)) * R₁ ^ (-(1 - θ))) * x ^ (-(2 * s + θ)) := by
                      ring
                _ = (C_err * (R₁ ^ (-(2 * s / (2 * s + θ))) * R₁ ^ θ)) * x ^ (-(2 * s + θ)) := by
                      rw [hR_pow])
          have hm2 : C_err * (R₁ ^ (-(2 * s / (2 * s + θ))) * R₁ ^ θ) < (1 / 4) * (a₁ * B) := by
            have hlt := mul_lt_mul_of_pos_right herr2
              (mul_pos (mul_pos ha₁_pos (by linarith : 0 < M_B)) (Real.rpow_pos_of_pos hR₁_pos θ))
            have hsimp : C_err / (a₁ * M_B) * R₁ ^ (-(2 * s / (2 * s + θ))) *
                (a₁ * M_B * R₁ ^ θ) = C_err * (R₁ ^ (-(2 * s / (2 * s + θ))) * R₁ ^ θ) := by
              have hne : a₁ * M_B ≠ 0 := (mul_pos ha₁_pos (by linarith)).ne'
              field_simp [hne]
            rw [hsimp] at hlt; dsimp only [B]; linarith
          exact (hm1.trans_lt (mul_lt_mul_of_pos_right hm2
            (Real.rpow_pos_of_pos hx_pos _))).trans_eq (by ring)
        have he3 : C_err * ((1 + B) * x ^ (-(2 * s + q))) <
            (1 / 4) * (a₁ * B * x ^ (-(2 * s + θ))) := by
          have h1B : 1 + B ≤ 2 * B := by linarith
          have hx_pow : x ^ (-(2 * s + q)) ≤ R₁ ^ (-(q - θ)) * x ^ (-(2 * s + θ)) := by
            have h1 : x ^ (-(2 * s + q)) = x ^ (-(q - θ)) * x ^ (-(2 * s + θ)) := by
              rw [← Real.rpow_add hx_pos]; congr 1; ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hR₁_pos hx.le (by linarith))
              (Real.rpow_nonneg hx_pos.le _)
          have hm1 : C_err * ((1 + B) * x ^ (-(2 * s + q))) ≤
              (2 * C_err * R₁ ^ (-(q - θ)) * B) * x ^ (-(2 * s + θ)) := by
            have hp := mul_le_mul h1B hx_pow (Real.rpow_nonneg hx_pos.le _) (by linarith)
            exact (mul_le_mul_of_nonneg_left hp hCerr_pos.le).trans_eq (by ring)
          have hm2 : 2 * C_err * R₁ ^ (-(q - θ)) * B < (1 / 4) * (a₁ * B) := by
            have hlt := mul_lt_mul_of_pos_right herr3 (mul_pos ha₁_pos hB_pos)
            have hsimp : 2 * C_err / a₁ * R₁ ^ (-(q - θ)) * (a₁ * B) =
                2 * C_err * R₁ ^ (-(q - θ)) * B := by field_simp [ha₁_pos.ne']
            rw [hsimp] at hlt; linarith
          exact (hm1.trans_lt (mul_lt_mul_of_pos_right hm2
            (Real.rpow_pos_of_pos hx_pos _))).trans_eq (by ring)
        have hfl_lt : fracLaplacian1D s (lowerSharpBarrier s θ κ B) x <
            -deriv W (lowerSharpBarrier s θ κ B x) := by
          have haB_pos : 0 < a₁ * B * x ^ (-(2 * s + θ)) :=
            mul_pos (mul_pos ha₁_pos hB_pos) (Real.rpow_pos_of_pos hx_pos _)
          change fracLaplacian1D s (lowerSharpBarrier s θ κ B) x ≤
            fracLaplacianConst1D s / (2 * s) * x ^ (-2 * s) +
            C_err * (x ^ (-4 * s) + R₁ ^ (θ / (2 * s + θ)) * x ^ (-(1 + 2 * s)) +
              (1 + B) * x ^ (-(2 * s + q))) at hfl
          linarith
        have hu_ge_1mδ : 1 - δ₀ ≤ u x :=
          hR_u x ((le_max_right 2 R_u).trans (hR₁_ge.trans hx.le))
        have hw_lt : deriv W (u x) < deriv W (lowerSharpBarrier s θ κ B x) :=
          hW_mono (u x) (lowerSharpBarrier s θ κ B x) hu_ge_1mδ hux
            (by linarith [(hv_mem x).2])
        linarith [hu_eq x])
  refine ⟨max B (R₁ ^ (2 * s + θ)), lt_of_lt_of_le hB_pos (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt x R₁ with hx_le | hx_gt
  · have h1 : 1 ≤ R₁ ^ (2 * s + θ) * x ^ (-(2 * s + θ)) := by
      rw [show (1 : ℝ) = R₁ ^ (2 * s + θ) * R₁ ^ (-(2 * s + θ)) by
        rw [← Real.rpow_add hR₁_pos, show 2 * s + θ + -(2 * s + θ) = 0 by ring, Real.rpow_zero]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith))
        (Real.rpow_nonneg hR₁_pos.le _)
    have hκ_nn : 0 ≤ κ * x ^ (-2 * s) := mul_nonneg hκ_pos.le (Real.rpow_nonneg hx_pos.le _)
    have hC_ge : R₁ ^ (2 * s + θ) * x ^ (-(2 * s + θ)) ≤
        max B (R₁ ^ (2 * s + θ)) * x ^ (-(2 * s + θ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)
    dsimp only [κ, a₁] at hκ_nn
    linarith [(hu_range x).1]
  · have hle := hv_le_u x
    rw [hv_eq_tail x hx_gt.le, twoTermTail_apply] at hle
    have hB_le : B * x ^ (-(2 * s + θ)) ≤ max B (R₁ ^ (2 * s + θ)) * x ^ (-(2 * s + θ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _)
    dsimp only [κ, a₁] at hle
    linarith

end SharpUpperBarrier

end Papers.arxiv_2205_04084
