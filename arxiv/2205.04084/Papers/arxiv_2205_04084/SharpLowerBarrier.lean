module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2205_04084.BarrierDecay

/-!
# Pass 2 Sharp Lower Barrier for Fractional Allen–Cahn Tails

Construction of the supersolution upper barrier `upperSharpBarrier` and proof of the Pass 2 sharp
lower bound on `1 - u x` for classical `[0, 1]`-valued solutions of `(-Δ)^s u + W'(u) = 0`
(`0 < s < 1`) as `x → +∞`.

## Main declarations

* `Papers.arxiv_2205_04084.exists_sharp_lower_bound_one_sub_right`: sharp right-tail lower bound
  `(c_{1, 2s} / (2 * s * W''(1))) * x ^ (-2 * s) - C₂ * x ^ (-(2 * s + θ)) ≤ 1 - u x` for all
  `x ≥ 1` with `θ = min s (1 / 3)`.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Section 3, Surprise 1 (`\label{asyp_res1}`, lines 149–155):
    `Papers.arxiv_2205_04084.exists_sharp_lower_bound_one_sub_right`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

section SharpLowerBarrier

private def upperSharpBarrier (s θ κ C_L R_L R_z y : ℝ) : ℝ :=
  if y ≤ -R_L then C_L * (-y) ^ (-2 * s)
  else if y ≤ R_z then 1
  else twoTermTail s θ κ (-(κ * R_z ^ θ)) y

private lemma upperSharpBarrier_props {s θ κ C_L R_z : ℝ} (hs₀ : 0 < s) (hθ₀ : 0 < θ)
    (hκ : 0 < κ) (hCL : 1 ≤ C_L) (hRz : 2 ≤ R_z) (hκRz : κ * R_z ^ (-2 * s) ≤ 1 / 2) :
    let R_L : ℝ := C_L ^ (1 / (2 * s))
    Continuous (upperSharpBarrier s θ κ C_L R_L R_z) ∧
    (∀ y, 0 ≤ upperSharpBarrier s θ κ C_L R_L R_z y ∧
      upperSharpBarrier s θ κ C_L R_L R_z y ≤ 1) ∧
    Tendsto (upperSharpBarrier s θ κ C_L R_L R_z) atTop (𝓝 1) ∧
    (∀ y > 0, upperSharpBarrier s θ κ C_L R_L R_z y ≤
      twoTermTail s θ κ (-(κ * R_z ^ θ)) y) := by
  intro R_L
  have hCL_pos : 0 < C_L := lt_of_lt_of_le zero_lt_one hCL
  have hRL_ge1 : 1 ≤ R_L := Real.one_le_rpow hCL (by positivity)
  have hRL_pos : 0 < R_L := lt_of_lt_of_le zero_lt_one hRL_ge1
  have hRz_pos : 0 < R_z := by linarith
  have hRL_pow : C_L * R_L ^ (-2 * s) = 1 := by
    dsimp only [R_L]
    rw [← Real.rpow_mul hCL_pos.le, show (1 / (2 * s)) * (-2 * s) = -1 by field_simp [hs₀.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hCL_pos.ne']
  have hRz_val : twoTermTail s θ κ (-(κ * R_z ^ θ)) R_z = 1 := by
    rw [twoTermTail_apply,
      show -(κ * R_z ^ θ) * R_z ^ (-(2 * s + θ)) = -(κ * (R_z ^ θ * R_z ^ (-(2 * s + θ)))) by ring,
      ← Real.rpow_add hRz_pos, show θ + -(2 * s + θ) = -2 * s by ring]; ring
  have hcont_inner : Continuous (fun y : ℝ ↦
      if y ≤ R_z then (1 : ℝ) else twoTermTail s θ κ (-(κ * R_z ^ θ)) y) := by
    refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
    · have hfn : twoTermTail s θ κ (-(κ * R_z ^ θ)) =
          fun y ↦ 1 - κ * y ^ (-2 * s) - -(κ * R_z ^ θ) * y ^ (-(2 * s + θ)) :=
        funext (twoTermTail_apply _ _ _ _)
      rw [hfn]
      exact (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_id.rpow_const fun y (hy : R_z ≤ y) ↦
          Or.inl (by dsimp only [id_eq]; linarith)))).sub
        (continuousOn_const.mul
          (continuousOn_id.rpow_const fun y (hy : R_z ≤ y) ↦
            Or.inl (by dsimp only [id_eq]; linarith)))
    · intro y hy; rw [hy, hRz_val]
  have hcont : Continuous (upperSharpBarrier s θ κ C_L R_L R_z) := by
    refine continuous_if_le continuous_id continuous_const ?_ hcont_inner.continuousOn ?_
    · exact continuousOn_const.mul
        (continuousOn_id.neg.rpow_const fun y (hy : y ≤ -R_L) ↦
          Or.inl (by dsimp only [Pi.neg_apply, id_eq]; linarith))
    · intro y hy
      rw [hy, neg_neg, hRL_pow, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : -R_L ≤ R_z) h]
  have hmem : ∀ y, 0 ≤ upperSharpBarrier s θ κ C_L R_L R_z y ∧
      upperSharpBarrier s θ κ C_L R_L R_z y ≤ 1 := fun y ↦ by
    dsimp only [upperSharpBarrier]
    split_ifs with h1 h2
    · have hy_ge : R_L ≤ -y := by linarith
      refine ⟨mul_nonneg hCL_pos.le (Real.rpow_nonneg (by linarith) _), ?_⟩
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hRL_pos hy_ge (by linarith : -2 * s ≤ 0)) hCL_pos.le).trans_eq
        hRL_pow
    · exact ⟨zero_le_one, le_rfl⟩
    · replace h2 : R_z < y := not_le.mp h2
      have hy_pos : 0 < y := hRz_pos.trans h2
      rw [twoTermTail_apply, neg_mul, show (-(2 * s) : ℝ) = -2 * s by ring]
      have hdiff_pos : 0 < κ * y ^ (-2 * s) - κ * R_z ^ θ * y ^ (-(2 * s + θ)) := by
        have hlt : R_z ^ θ < y ^ θ := Real.rpow_lt_rpow hRz_pos.le h2 hθ₀
        have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hκ)
          (Real.rpow_pos_of_pos hy_pos (-(2 * s + θ)))
        have hy_eq : κ * y ^ θ * y ^ (-(2 * s + θ)) = κ * y ^ (-2 * s) := by
          rw [mul_assoc, ← Real.rpow_add hy_pos, show θ + -(2 * s + θ) = -2 * s by ring]
        linarith
      have hκy_le : κ * y ^ (-2 * s) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hRz_pos h2.le (by linarith : -2 * s ≤ 0)) hκ.le).trans hκRz
      have hBy_nn : 0 ≤ κ * R_z ^ θ * y ^ (-(2 * s + θ)) :=
        mul_nonneg (mul_nonneg hκ.le (Real.rpow_nonneg hRz_pos.le _)) (Real.rpow_nonneg hy_pos.le _)
      exact ⟨by linarith, by linarith⟩
  have htop : Tendsto (upperSharpBarrier s θ κ C_L R_L R_z) atTop (𝓝 1) := by
    have ht1 : Tendsto (fun y : ℝ ↦ κ * y ^ (-(2 * s))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s)).const_mul κ
    have ht2 : Tendsto (fun y : ℝ ↦ -(κ * R_z ^ θ) * y ^ (-(2 * s + θ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s + θ)).const_mul
        (-(κ * R_z ^ θ))
    have htail : Tendsto (twoTermTail s θ κ (-(κ * R_z ^ θ))) atTop (𝓝 1) := by
      have hsub : Tendsto
          (fun y : ℝ ↦ 1 - κ * y ^ (-(2 * s)) - -(κ * R_z ^ θ) * y ^ (-(2 * s + θ)))
          atTop (𝓝 (1 - 0 - 0)) := (tendsto_const_nhds.sub ht1).sub ht2
      rw [show (1 : ℝ) - 0 - 0 = 1 by ring] at hsub
      exact hsub.congr fun y ↦ by
        rw [twoTermTail_apply, show (-2 * s : ℝ) = -(2 * s) by ring]
    refine htail.congr' ?_
    filter_upwards [eventually_gt_atTop R_z] with y hy
    dsimp only [upperSharpBarrier]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (by linarith : -R_L < y) (not_lt.mpr h),
      ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.mpr h)]
  have hle_tail : ∀ y > 0, upperSharpBarrier s θ κ C_L R_L R_z y ≤
      twoTermTail s θ κ (-(κ * R_z ^ θ)) y := fun y hy ↦ by
    dsimp only [upperSharpBarrier]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (by linarith : -R_L < y) (not_lt.mpr h)]
    split_ifs with h2
    · rw [twoTermTail_apply, neg_mul, show (-(2 * s) : ℝ) = -2 * s by ring]
      have hle : y ^ θ ≤ R_z ^ θ := Real.rpow_le_rpow hy.le h2 hθ₀.le
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hκ.le)
        (Real.rpow_nonneg hy.le (-(2 * s + θ)))
      have hy_eq : κ * y ^ θ * y ^ (-(2 * s + θ)) = κ * y ^ (-2 * s) := by
        rw [mul_assoc, ← Real.rpow_add hy, show θ + -(2 * s + θ) = -2 * s by ring]
      linarith
    · exact le_rfl
  exact ⟨hcont, hmem, htop, hle_tail⟩

private lemma upperSharpBarrier_contDiffAt {s θ κ C_L R_L R_z x : ℝ}
    (hRL_pos : 0 < R_L) (hRz_pos : 0 < R_z) (hx : R_z < x) :
    ContDiffAt ℝ 2 (upperSharpBarrier s θ κ C_L R_L R_z) x := by
  have hx_pos : 0 < x := hRz_pos.trans hx
  have hcd_tail : ContDiffAt ℝ 2 (twoTermTail s θ κ (-(κ * R_z ^ θ))) x :=
    twoTermTail_contDiffAt hx_pos
  refine hcd_tail.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  replace hy : R_z < y := mem_Ioi.mp hy
  dsimp only [upperSharpBarrier]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (by linarith : -R_L < y) (not_lt.mpr h),
    ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.mpr h)]

/-- Lower bound on `fracLaplacian1D s (upperSharpBarrier ...) x` for Pass 2 upper barrier
comparison with `B = κ * R_z ^ θ` and constants independent of `R_z`. -/
private lemma upperSharpBarrier_fracLaplacian1D_ge {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {κ C_L : ℝ} (hκ : 0 < κ) (hCL : 1 ≤ C_L) :
    let θ : ℝ := min s (1 / 3)
    let q : ℝ := (θ + min (2 * s) 1) / 2
    let R_L : ℝ := C_L ^ (1 / (2 * s))
    ∃ C_err > 0, ∀ R_z ≥ max 4 R_L,
      κ * R_z ^ (-2 * s) ≤ 1 / 2 →
      ∀ x > R_z,
        (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) -
          C_err * (x ^ (-4 * s) + x ^ (-(1 + 2 * s)) + x ^ (-(2 * s + q))) ≤
          fracLaplacian1D s (upperSharpBarrier s θ κ C_L R_L R_z) x := by
  intro θ q R_L
  have hθ_pos : 0 < θ := lt_min hs₀ (by norm_num)
  have hθ_lt_min : θ < min (2 * s) 1 := lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hq_gt_θ : θ < q := by dsimp only [q]; linarith
  have hq_lt_min : q < min (2 * s) 1 := by dsimp only [q]; linarith
  have hq_lt_one : q < 1 := hq_lt_min.trans_le (min_le_right _ _)
  have hCL_pos : 0 < C_L := lt_of_lt_of_le zero_lt_one hCL
  have hRL_ge1 : 1 ≤ R_L := Real.one_le_rpow hCL (by positivity)
  have hRL_pos : 0 < R_L := lt_of_lt_of_le zero_lt_one hRL_ge1
  have hc_pos : 0 < fracLaplacianConst1D s := fracLaplacianConst1D_pos hs₀ hs₁
  set C_in : ℝ := (fracLaplacianConst1D s / 2) *
    (2 * ((2 * s + θ) * (2 * s + θ + 1) * 2 ^ (2 * s + θ + 2) * (κ + κ)) / (1 - s))
  set C_4s : ℝ := C_in + fracLaplacianConst1D s *
    (κ / (2 * s) + C_L / (2 * s) + κ * 2 ^ (2 * s) / (2 * s) + κ * 2 ^ (2 * s) / (2 * s))
  set C_12s : ℝ := fracLaplacianConst1D s * R_L
  set C_2sq : ℝ := fracLaplacianConst1D s * (C_L / (1 - q))
  have hC_in_pos : 0 < C_in := by
    dsimp only [C_in]; have := sub_pos.mpr hs₁; positivity
  refine ⟨C_4s + C_12s + C_2sq + 1, by
    dsimp only [C_4s, C_12s, C_2sq]; have := sub_pos.mpr hq_lt_one; positivity,
    fun R_z hRz hκRz x hx ↦ ?_⟩
  have hRz_ge4 : 4 ≤ R_z := (le_max_left 4 R_L).trans hRz
  have hRz_ge_RL : R_L ≤ R_z := (le_max_right 4 R_L).trans hRz
  have hRz_pos : 0 < R_z := by linarith
  have hx_pos : 0 < x := hRz_pos.trans hx
  have hx_gt_RL : R_L < x := hRz_ge_RL.trans_lt hx
  set v : ℝ → ℝ := upperSharpBarrier s θ κ C_L R_L R_z
  obtain ⟨hv_cont, hv_mem, _, hv_le_tail⟩ :=
    upperSharpBarrier_props hs₀ hθ_pos hκ hCL (by linarith) hκRz
  have hv_bdd : ∀ y, |v y| ≤ (1 : ℝ) := fun y ↦
    abs_le.mpr ⟨by linarith [(hv_mem y).1], (hv_mem y).2⟩
  have hv_cd : ContDiffAt ℝ 2 v x := upperSharpBarrier_contDiffAt hRL_pos hRz_pos hx
  have hsplit := fracLaplacian1D_eq_inner_add_outer hs₀ hs₁ (r := x / 2) (by positivity)
    hv_cont.aestronglyMeasurable hv_bdd hv_cd
  have hv_x_eq : v x = twoTermTail s θ κ (-(κ * R_z ^ θ)) x := by
    dsimp only [v, upperSharpBarrier]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (by linarith : -R_L < x) (not_lt.mpr h),
      ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
  -- 1. Inner ball lower bound via `neg_le_integral_ball_secondDiff`
  have hv_ball_int : IntegrableOn
      (fun h : ℝ ↦ (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s))
      (Metric.ball (0 : ℝ) (x / 2)) volume :=
    (integrable_fracLaplacian1D_integrand hs₀ hs₁ hv_cont.aestronglyMeasurable hv_bdd
      (exists_second_diff_bound_of_contDiffAt_real hv_cd)).integrableOn
  have hinner : -(C_in * x ^ (-4 * s)) ≤ (fracLaplacianConst1D s / 2) *
      ∫ h in Metric.ball (0 : ℝ) (x / 2),
        (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s) := by
    set M₂ : ℝ := (2 * s + θ) * (2 * s + θ + 1) * 2 ^ (2 * s + θ + 2) * (κ + κ) *
      x ^ (-(2 * s + 2))
    have hlow : ∀ h ∈ Metric.ball (0 : ℝ) (x / 2),
        -(2 * M₂ * h ^ 2) ≤ 2 * v x - v (x + h) - v (x - h) := fun h hh ↦ by
      have hh_lt : |h| < x / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hh
      have hx1 : 0 < x + h := by linarith [(abs_lt.mp hh_lt).1]
      have hx2 : 0 < x - h := by linarith [(abs_lt.mp hh_lt).2]
      have hle1 := hv_le_tail (x + h) hx1
      have hle2 := hv_le_tail (x - h) hx2
      have hβ_le : |-(κ * R_z ^ θ)| ≤ κ * x ^ θ := by
        rw [abs_neg, abs_of_pos (mul_pos hκ (Real.rpow_pos_of_pos hRz_pos _))]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRz_pos.le hx.le hθ_pos.le) hκ.le
      have habs := abs_secondDiff_twoTermTail_le hs₀ hθ_pos hκ.le hκ.le hβ_le
        (by linarith : 2 ≤ x) hh
      have hge := (abs_le.mp habs).1
      rw [hv_x_eq]; dsimp only [M₂] at hge ⊢; linarith
    have hneg_le := neg_le_integral_ball_secondDiff hs₁ (by positivity : 0 < x / 2)
      (by dsimp only [M₂]; positivity) hv_ball_int hlow
    have hmul := mul_le_mul_of_nonneg_left hneg_le (by positivity : 0 ≤ fracLaplacianConst1D s / 2)
    have hpow : x ^ (-(2 * s + 2)) * (x / 2) ^ (2 - 2 * s) ≤ x ^ (-4 * s) := by
      have hr := Real.rpow_le_rpow (by positivity) (by linarith : x / 2 ≤ x)
        (by linarith : 0 ≤ 2 - 2 * s)
      refine (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hx_pos.le _)).trans_eq ?_
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hpow_le : -(C_in * x ^ (-4 * s)) ≤
        (fracLaplacianConst1D s / 2) * (-((2 * M₂ / (1 - s)) * (x / 2) ^ (2 - 2 * s))) := by
      have hm := mul_le_mul_of_nonneg_left hpow hC_in_pos.le
      have heq : (fracLaplacianConst1D s / 2) * (-((2 * M₂ / (1 - s)) * (x / 2) ^ (2 - 2 * s))) =
          -(C_in * (x ^ (-(2 * s + 2)) * (x / 2) ^ (2 - 2 * s))) := by
        dsimp only [C_in, M₂]; ring
      linarith
    exact hpow_le.trans hmul
  -- 2. Outer integral decomposition into `Iic 0`, `Ioc 0 (x / 2)`, `Ici (3 * x / 2)`
  have hcompl_eq : (Metric.ball x (x / 2))ᶜ = Iic (x / 2) ∪ Ici (3 * x / 2) := by
    convert compl_ball_eq_Iic_union_Ici (x := x) (r := x / 2) using 2 <;> ring
  have hcompl_int : IntegrableOn
      (fun y : ℝ ↦ (v x - v y) / |x - y| ^ (1 + 2 * s))
      (Iic (x / 2) ∪ Ici (3 * x / 2)) volume := by
    rw [← hcompl_eq]
    have h1 : (1 : ℝ) / (2 * s) = s⁻¹ * 2⁻¹ := by ring
    have hint0 := integrableOn_sub_div_norm_compl_ball (E := ℝ) hs₀
      hv_cont.aestronglyMeasurable hv_bdd x (by positivity : 0 < x / 2)
    simpa [v, R_L, h1, Module.finrank_self ℝ, Real.norm_eq_abs] using hint0
  have hIic_split : Iic (x / 2) = Iic 0 ∪ Ioc 0 (x / 2) :=
    (Iic_union_Ioc_eq_Iic (by positivity)).symm
  have hleft_int := hcompl_int.mono_set subset_union_left
  -- Useful lower bound `1 - κ * x ^ (-2 * s) ≤ v x`
  have hv_x_ge : 1 - κ * x ^ (-2 * s) ≤ v x := by
    rw [hv_x_eq, twoTermTail_apply, neg_mul]
    have hnn : 0 ≤ κ * R_z ^ θ * x ^ (-(2 * s + θ)) :=
      mul_nonneg (mul_nonneg hκ.le (Real.rpow_nonneg hRz_pos.le _)) (Real.rpow_nonneg hx_pos.le _)
    linarith
  -- Region 2a: `Ioc 0 (x / 2)`
  have hIoc_ge : -(κ * 2 ^ (2 * s) / (2 * s) * x ^ (-4 * s)) ≤
      ∫ y in Ioc 0 (x / 2), (v x - v y) / |x - y| ^ (1 + 2 * s) := by
    have hdom_int : IntegrableOn
        (fun y : ℝ ↦ -(κ * x ^ (-2 * s)) * (x - y) ^ (-(1 + 2 * s)))
        (Ioc 0 (x / 2)) volume :=
      ((integrableOn_Iic_sub_rpow hs₀ (by linarith : x / 2 < x)).mono_set
        Ioc_subset_Iic_self).const_mul _
    have hdisj0 : Disjoint (Iic (0 : ℝ)) (Ioc 0 (x / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, h2.1]
    have hsub_le : ∫ y in Ioc 0 (x / 2), (x - y) ^ (-(1 + 2 * s)) ≤
        (x / 2) ^ (-2 * s) / (2 * s) := by
      have hint_half := integrableOn_Iic_sub_rpow hs₀ (by linarith : x / 2 < x)
      have h0_nn : 0 ≤ ∫ y in Iic (0 : ℝ), (x - y) ^ (-(1 + 2 * s)) :=
        setIntegral_nonneg measurableSet_Iic fun y hy ↦
          Real.rpow_nonneg (by linarith [mem_Iic.mp hy]) _
      have hunion := setIntegral_union hdisj0 measurableSet_Ioc
        (hint_half.mono_set (hIic_split ▸ subset_union_left))
        (hint_half.mono_set (hIic_split ▸ subset_union_right))
      rw [← hIic_split, integral_Iic_sub_rpow hs₀ (by linarith : x / 2 < x),
        show x - x / 2 = x / 2 by ring] at hunion
      linarith
    have hlow_int : -(κ * 2 ^ (2 * s) / (2 * s) * x ^ (-4 * s)) ≤
        ∫ y in Ioc 0 (x / 2), -(κ * x ^ (-2 * s)) * (x - y) ^ (-(1 + 2 * s)) := by
      rw [integral_const_mul]
      have hm := mul_le_mul_of_nonneg_left hsub_le
        (mul_nonneg hκ.le (Real.rpow_nonneg hx_pos.le (-2 * s)))
      have heq : κ * x ^ (-2 * s) * ((x / 2) ^ (-2 * s) / (2 * s)) =
          κ * 2 ^ (2 * s) / (2 * s) * x ^ (-4 * s) := by
        rw [Real.div_rpow hx_pos.le zero_le_two, show (-2 * s : ℝ) = -(2 * s) by ring,
          Real.rpow_neg zero_le_two, div_inv_eq_mul]
        calc κ * x ^ (-(2 * s)) * (x ^ (-(2 * s)) * 2 ^ (2 * s) / (2 * s))
            = κ * 2 ^ (2 * s) / (2 * s) * (x ^ (-(2 * s)) * x ^ (-(2 * s))) := by ring
          _ = κ * 2 ^ (2 * s) / (2 * s) * x ^ (-4 * s) := by
              rw [← Real.rpow_add hx_pos]; congr 2; ring
      have heq_neg : -(κ * x ^ (-2 * s)) *
            (∫ y in Ioc 0 (x / 2), (x - y) ^ (-(1 + 2 * s))) =
          -(κ * x ^ (-2 * s) *
            ∫ y in Ioc 0 (x / 2), (x - y) ^ (-(1 + 2 * s))) := by ring
      linarith
    exact hlow_int.trans (setIntegral_mono_on hdom_int
      (hleft_int.mono_set (hIic_split ▸ subset_union_right)) measurableSet_Ioc fun y hy ↦ by
        have hxy : 0 < x - y := by linarith [hy.2]
        rw [abs_of_pos hxy, div_eq_mul_inv, ← Real.rpow_neg hxy.le]
        exact mul_le_mul_of_nonneg_right (by linarith [(hv_mem y).2]) (Real.rpow_nonneg hxy.le _))
  -- Region 2b: `Ici (3 * x / 2)`
  have hIci_ge : -(κ * 2 ^ (2 * s) / (2 * s) * x ^ (-4 * s)) ≤
      ∫ y in Ici (3 * x / 2), (v x - v y) / |x - y| ^ (1 + 2 * s) := by
    have hdom_int : IntegrableOn
        (fun y : ℝ ↦ -(κ * x ^ (-2 * s)) * (y - x) ^ (-(1 + 2 * s)))
        (Ici (3 * x / 2)) volume :=
      (integrableOn_Ici_sub_rpow hs₀ (by linarith : x < 3 * x / 2)).const_mul _
    have hlow_int : -(κ * 2 ^ (2 * s) / (2 * s) * x ^ (-4 * s)) =
        ∫ y in Ici (3 * x / 2), -(κ * x ^ (-2 * s)) * (y - x) ^ (-(1 + 2 * s)) := by
      rw [integral_const_mul, integral_Ici_sub_rpow hs₀ (by linarith : x < 3 * x / 2),
        show 3 * x / 2 - x = x / 2 by ring, Real.div_rpow hx_pos.le zero_le_two,
        show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg zero_le_two, div_inv_eq_mul]
      calc -(κ * 2 ^ (2 * s) / (2 * s) * x ^ (-4 * s))
          = -(κ * 2 ^ (2 * s) / (2 * s) * (x ^ (-(2 * s)) * x ^ (-(2 * s)))) := by
              rw [← Real.rpow_add hx_pos]; congr 3; ring
        _ = -(κ * x ^ (-(2 * s))) * (x ^ (-(2 * s)) * 2 ^ (2 * s) / (2 * s)) := by ring
    exact hlow_int.le.trans (setIntegral_mono_on hdom_int
      (hcompl_int.mono_set subset_union_right) measurableSet_Ici fun y hy ↦ by
        have hyx : 0 < y - x := by linarith [mem_Ici.mp hy]
        rw [abs_sub_comm, abs_of_pos hyx, div_eq_mul_inv, ← Real.rpow_neg hyx.le]
        exact mul_le_mul_of_nonneg_right (by linarith [(hv_mem y).2]) (Real.rpow_nonneg hyx.le _))
  -- Region 2c: `Iic 0`
  have hIic0_ge : x ^ (-2 * s) / (2 * s) -
      (κ / (2 * s) + C_L / (2 * s)) * x ^ (-4 * s) -
      R_L * x ^ (-(1 + 2 * s)) - (C_L / (1 - q)) * x ^ (-(2 * s + q)) ≤
      ∫ y in Iic 0, (v x - v y) / |x - y| ^ (1 + 2 * s) := by
    have hint_ker := integrableOn_Iic_sub_rpow hs₀ hx_pos
    have hint_vx : IntegrableOn (fun y : ℝ ↦ v x * (x - y) ^ (-(1 + 2 * s))) (Iic 0) volume :=
      hint_ker.const_mul (v x)
    have hint_vy : IntegrableOn (fun y : ℝ ↦ v y * (x - y) ^ (-(1 + 2 * s))) (Iic 0) volume := by
      refine hint_ker.mono'
        (hv_cont.aestronglyMeasurable.restrict.mul hint_ker.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Iic fun y hy ↦ ?_)
      have hxy : 0 ≤ x - y := by linarith [mem_Iic.mp hy]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hxy _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hxy _) (hv_bdd y)
    have hdiff_eq : ∫ y in Iic 0, (v x - v y) / |x - y| ^ (1 + 2 * s) =
        v x * (x ^ (-2 * s) / (2 * s)) - ∫ y in Iic 0, v y * (x - y) ^ (-(1 + 2 * s)) := by
      have hcongr : ∫ y in Iic 0, (v x - v y) / |x - y| ^ (1 + 2 * s) =
          ∫ y in Iic 0, (v x * (x - y) ^ (-(1 + 2 * s)) - v y * (x - y) ^ (-(1 + 2 * s))) :=
        setIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
          have hxy : 0 < x - y := by linarith [mem_Iic.mp hy]
          rw [abs_of_pos hxy, div_eq_mul_inv, ← Real.rpow_neg hxy.le, sub_mul]
      rw [hcongr, integral_sub hint_vx hint_vy, integral_const_mul,
        integral_Iic_zero_sub_rpow hs₀ hx_pos]
    have hvx_part : x ^ (-2 * s) / (2 * s) - (κ / (2 * s)) * x ^ (-4 * s) ≤
        v x * (x ^ (-2 * s) / (2 * s)) := by
      have hm := mul_le_mul_of_nonneg_right hv_x_ge
        (div_nonneg (Real.rpow_nonneg hx_pos.le (-2 * s)) (by positivity : 0 ≤ 2 * s))
      have heq : x ^ (-2 * s) / (2 * s) - (κ / (2 * s)) * x ^ (-4 * s) =
          (1 - κ * x ^ (-2 * s)) * (x ^ (-2 * s) / (2 * s)) := by
        calc x ^ (-2 * s) / (2 * s) - (κ / (2 * s)) * x ^ (-4 * s)
            = x ^ (-2 * s) / (2 * s) - (κ / (2 * s)) * (x ^ (-2 * s) * x ^ (-2 * s)) := by
                rw [← Real.rpow_add hx_pos]; congr 3; ring
          _ = (1 - κ * x ^ (-2 * s)) * (x ^ (-2 * s) / (2 * s)) := by ring
      linarith
    -- Split `Iic 0` at `-R_L` and `-x`
    have hsplit1 : Iic (0 : ℝ) = Iic (-R_L) ∪ Ioc (-R_L) 0 :=
      (Iic_union_Ioc_eq_Iic (by linarith)).symm
    have hsplit2 : Iic (-R_L) = Iic (-x) ∪ Ioc (-x) (-R_L) :=
      (Iic_union_Ioc_eq_Iic (by linarith)).symm
    have hdisj1 : Disjoint (Iic (-R_L)) (Ioc (-R_L) 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, h2.1]
    have hdisj2 : Disjoint (Iic (-x)) (Ioc (-x) (-R_L)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, h2.1]
    have hint_vy_RL := hint_vy.mono_set (hsplit1 ▸ subset_union_left)
    -- Sub-piece 1: `Ioc (-R_L) 0`
    have hvy_1 : ∫ y in Ioc (-R_L) 0, v y * (x - y) ^ (-(1 + 2 * s)) ≤
        R_L * x ^ (-(1 + 2 * s)) := by
      have hc_int : IntegrableOn (fun _ : ℝ ↦ x ^ (-(1 + 2 * s))) (Ioc (-R_L) 0) volume := by simp
      refine (setIntegral_mono_on (hint_vy.mono_set (hsplit1 ▸ subset_union_right)) hc_int
        measurableSet_Ioc fun y hy ↦ ?_).trans_eq ?_
      · have hxy : x ≤ x - y := by linarith [hy.2]
        exact (mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (hv_mem y).2).trans
          (Real.rpow_le_rpow_of_nonpos hx_pos hxy (by linarith))
      · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul, zero_sub,
          neg_neg]
    -- Sub-piece 2: `Iic (-x)`
    have hvy_2 : ∫ y in Iic (-x), v y * (x - y) ^ (-(1 + 2 * s)) ≤
        (C_L / (2 * s)) * x ^ (-4 * s) := by
      have hdom : IntegrableOn
          (fun y : ℝ ↦ (C_L * x ^ (-2 * s)) * (x - y) ^ (-(1 + 2 * s))) (Iic (-x)) volume :=
        (integrableOn_Iic_sub_rpow hs₀ (by linarith : -x < x)).const_mul _
      refine (setIntegral_mono_on (hint_vy_RL.mono_set (hsplit2 ▸ subset_union_left)) hdom
        measurableSet_Iic fun y hy ↦ ?_).trans ?_
      · have hy_le : y ≤ -x := mem_Iic.mp hy
        have hy_RL : y ≤ -R_L := by linarith
        dsimp only [v, upperSharpBarrier]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_RL h]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hx_pos (by linarith : x ≤ -y) (by linarith : -2 * s ≤ 0))
            hCL_pos.le)
          (Real.rpow_nonneg (by linarith) _)
      · rw [integral_const_mul, integral_Iic_sub_rpow hs₀ (by linarith : -x < x),
          show x - -x = 2 * x by ring]
        have h2x : (2 * x) ^ (-2 * s) ≤ x ^ (-2 * s) :=
          Real.rpow_le_rpow_of_nonpos hx_pos (by linarith) (by linarith)
        have hdiv : (2 * x) ^ (-2 * s) / (2 * s) ≤ x ^ (-2 * s) / (2 * s) :=
          div_le_div_of_nonneg_right h2x (by positivity : 0 ≤ 2 * s)
        have hm := mul_le_mul_of_nonneg_left hdiv
          (mul_nonneg hCL_pos.le (Real.rpow_nonneg hx_pos.le (-2 * s)))
        have heq : C_L * x ^ (-2 * s) * (x ^ (-2 * s) / (2 * s)) =
            (C_L / (2 * s)) * x ^ (-4 * s) := by
          calc C_L * x ^ (-2 * s) * (x ^ (-2 * s) / (2 * s))
              = (C_L / (2 * s)) * (x ^ (-2 * s) * x ^ (-2 * s)) := by ring
            _ = (C_L / (2 * s)) * x ^ (-4 * s) := by
                rw [← Real.rpow_add hx_pos]; congr 2; ring
        linarith
    -- Sub-piece 3: `Ioc (-x) (-R_L)`
    have hvy_3 : ∫ y in Ioc (-x) (-R_L), v y * (x - y) ^ (-(1 + 2 * s)) ≤
        (C_L / (1 - q)) * x ^ (-(2 * s + q)) := by
      have hpre : Neg.neg ⁻¹' Ico R_L x = Ioc (-x) (-R_L) := by
        ext y; simp only [mem_preimage, mem_Ico, mem_Ioc]; constructor <;> intro h <;>
          exact ⟨by linarith [h.2], by linarith [h.1]⟩
      have hdom_neg : IntegrableOn
          (fun y : ℝ ↦ (C_L * x ^ (-(1 + 2 * s))) * (-y) ^ (-q)) (Ioc (-x) (-R_L)) volume := by
        have hIco : IntegrableOn (fun t : ℝ ↦ t ^ (-q)) (Ico R_L x) volume :=
          (integrableOn_Ioc_rpow_neg hRL_pos).congr_set_ae Ico_ae_eq_Ioc
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding (s := Ico R_L x) (f := fun t : ℝ ↦ t ^ (-q))
        rw [hpre] at hmp
        exact (hmp.mpr hIco).const_mul _
      refine (setIntegral_mono_on (hint_vy_RL.mono_set (hsplit2 ▸ subset_union_right)) hdom_neg
        measurableSet_Ioc fun y hy ↦ ?_).trans ?_
      · have hy_RL : y ≤ -R_L := hy.2
        have hny_ge1 : 1 ≤ -y := by linarith
        have hxy : x ≤ x - y := by linarith
        dsimp only [v, upperSharpBarrier]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_RL h]
        have hp1 : (-y) ^ (-2 * s) ≤ (-y) ^ (-q) :=
          Real.rpow_le_rpow_of_exponent_le hny_ge1
            (by linarith [hq_lt_min.trans_le (min_le_left _ _)])
        have hp2 : (x - y) ^ (-(1 + 2 * s)) ≤ x ^ (-(1 + 2 * s)) :=
          Real.rpow_le_rpow_of_nonpos hx_pos hxy (by linarith)
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hp1 hCL_pos.le) hp2
          (Real.rpow_nonneg (by linarith) _) (by positivity)).trans_eq (by ring)
      · rw [integral_const_mul]
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding (fun t : ℝ ↦ t ^ (-q)) (Ico R_L x)
        rw [hpre] at hmp
        have hint_eq : ∫ y in Ioc (-x) (-R_L), (-y) ^ (-q) = ∫ t in Ioc R_L x, t ^ (-q) :=
          hmp.trans (setIntegral_congr_set Ico_ae_eq_Ioc)
        rw [hint_eq]
        have hle := mul_le_mul_of_nonneg_left
          (integral_Ioc_rpow_neg_le hq_lt_one hRL_ge1 hx_gt_RL.le)
          (mul_nonneg hCL_pos.le (Real.rpow_nonneg hx_pos.le (-(1 + 2 * s))))
        refine hle.trans_eq ?_
        calc C_L * x ^ (-(1 + 2 * s)) * (x ^ (1 - q) / (1 - q))
            = (C_L / (1 - q)) * (x ^ (-(1 + 2 * s)) * x ^ (1 - q)) := by ring
          _ = (C_L / (1 - q)) * x ^ (-(2 * s + q)) := by
              rw [← Real.rpow_add hx_pos]; congr 2; ring
    have hvy_union : ∫ y in Iic 0, v y * (x - y) ^ (-(1 + 2 * s)) ≤
        (C_L / (2 * s)) * x ^ (-4 * s) + R_L * x ^ (-(1 + 2 * s)) +
        (C_L / (1 - q)) * x ^ (-(2 * s + q)) := by
      rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ioc hint_vy_RL
        (hint_vy.mono_set (hsplit1 ▸ subset_union_right)),
        hsplit2, setIntegral_union hdisj2 measurableSet_Ioc
          (hint_vy_RL.mono_set (hsplit2 ▸ subset_union_left))
          (hint_vy_RL.mono_set (hsplit2 ▸ subset_union_right))]
      linarith
    rw [hdiff_eq]; linarith
  -- Assemble all pieces of `fracLaplacian1D s v x`
  have hdisj_compl : Disjoint (Iic (x / 2)) (Ici (3 * x / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]
  have hdisj_Iic : Disjoint (Iic (0 : ℝ)) (Ioc 0 (x / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, h2.1]
  have houter_eq : ∫ y in (Metric.ball x (x / 2))ᶜ, (v x - v y) / |x - y| ^ (1 + 2 * s) =
      (∫ y in Iic 0, (v x - v y) / |x - y| ^ (1 + 2 * s)) +
      (∫ y in Ioc 0 (x / 2), (v x - v y) / |x - y| ^ (1 + 2 * s)) +
      (∫ y in Ici (3 * x / 2), (v x - v y) / |x - y| ^ (1 + 2 * s)) := by
    rw [hcompl_eq, setIntegral_union hdisj_compl measurableSet_Ici hleft_int
      (hcompl_int.mono_set subset_union_right),
      hIic_split, setIntegral_union hdisj_Iic measurableSet_Ioc
        (hleft_int.mono_set (hIic_split ▸ subset_union_left))
        (hleft_int.mono_set (hIic_split ▸ subset_union_right))]
  rw [hsplit, houter_eq]
  have houter_ge : (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) -
      fracLaplacianConst1D s *
        (κ / (2 * s) + C_L / (2 * s) + κ * 2 ^ (2 * s) / (2 * s) + κ * 2 ^ (2 * s) / (2 * s)) *
        x ^ (-4 * s) -
      C_12s * x ^ (-(1 + 2 * s)) - C_2sq * x ^ (-(2 * s + q)) ≤
      fracLaplacianConst1D s *
        ((∫ y in Iic 0, (v x - v y) / |x - y| ^ (1 + 2 * s)) +
        (∫ y in Ioc 0 (x / 2), (v x - v y) / |x - y| ^ (1 + 2 * s)) +
        (∫ y in Ici (3 * x / 2), (v x - v y) / |x - y| ^ (1 + 2 * s))) := by
    have hsum := add_le_add (add_le_add hIic0_ge hIoc_ge) hIci_ge
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hsum hc_pos.le)
    dsimp only [C_12s, C_2sq]; ring
  set C_tot : ℝ := C_4s + C_12s + C_2sq + 1
  have hC4s_nn : 0 ≤ C_4s := by dsimp only [C_4s]; positivity
  have hC12s_nn : 0 ≤ C_12s := by dsimp only [C_12s]; positivity
  have hC2sq_nn : 0 ≤ C_2sq := by dsimp only [C_2sq]; have := sub_pos.mpr hq_lt_one; positivity
  have hle1 : C_4s * x ^ (-4 * s) ≤ C_tot * x ^ (-4 * s) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (Real.rpow_nonneg hx_pos.le _)
  have hle2 : C_12s * x ^ (-(1 + 2 * s)) ≤ C_tot * x ^ (-(1 + 2 * s)) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (Real.rpow_nonneg hx_pos.le _)
  have hle3 : C_2sq * x ^ (-(2 * s + q)) ≤ C_tot * x ^ (-(2 * s + q)) :=
    mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (Real.rpow_nonneg hx_pos.le _)
  have hcomb : -(C_4s * x ^ (-4 * s)) - C_12s * x ^ (-(1 + 2 * s)) - C_2sq * x ^ (-(2 * s + q)) +
      (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) ≤
      (fracLaplacianConst1D s / 2) *
        (∫ h in Metric.ball (0 : ℝ) (x / 2),
          (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s)) +
      fracLaplacianConst1D s *
        ((∫ y in Iic 0, (v x - v y) / |x - y| ^ (1 + 2 * s)) +
        (∫ y in Ioc 0 (x / 2), (v x - v y) / |x - y| ^ (1 + 2 * s)) +
        (∫ y in Ici (3 * x / 2), (v x - v y) / |x - y| ^ (1 + 2 * s))) := by
    dsimp only [C_4s]
    linarith
  linarith

/-- Pass 2 sharp lower bound on `1 - u x` via `upperSharpBarrier`. -/
theorem exists_sharp_lower_bound_one_sub_right {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1)) :
    let θ : ℝ := min s (1 / 3)
    ∃ C₂ > 0, ∀ x ≥ 1,
      (fracLaplacianConst1D s / (2 * s * deriv (deriv W) 1)) * x ^ (-2 * s) -
        C₂ * x ^ (-(2 * s + θ)) ≤ 1 - u x := by
  intro θ
  have hθ_pos : 0 < θ := lt_min hs₀ (by norm_num)
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu_diff x).continuousAt
  have hu_bdd : ∀ y, |u y| ≤ (1 : ℝ) := fun y ↦
    abs_le.mpr ⟨by linarith [(hu_range y).1], (hu_range y).2⟩
  obtain ⟨C_L0, hCL0_pos, hdecay_L⟩ := exists_rpow_decay_left hs₀ hs₁
    (hW.of_le (by norm_num)) hW0 hW0'' hu_range hu_diff hu_eq hu_bot
  set C_L : ℝ := max 1 C_L0
  have hCL_ge1 : 1 ≤ C_L := le_max_left _ _
  have hCL_ge0 : C_L0 ≤ C_L := le_max_right _ _
  set R_L : ℝ := C_L ^ (1 / (2 * s))
  have hRL_ge1 : 1 ≤ R_L := Real.one_le_rpow hCL_ge1 (by positivity)
  have hRL_pos : 0 < R_L := lt_of_lt_of_le zero_lt_one hRL_ge1
  obtain ⟨δ₀, K_W, hδ₀_pos, _, hKW_nn, hW_mono, hW_taylor⟩ :=
    exists_well_taylor_params hW hW1 hW1''
  set a₁ : ℝ := deriv (deriv W) 1
  have ha₁_pos : 0 < a₁ := hW1''
  set κ : ℝ := fracLaplacianConst1D s / (2 * s * a₁)
  have hc_pos : 0 < fracLaplacianConst1D s := fracLaplacianConst1D_pos hs₀ hs₁
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  set q : ℝ := (θ + min (2 * s) 1) / 2
  have hθ_lt_min : θ < min (2 * s) 1 := lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hq_gt_θ : θ < q := by dsimp only [q]; linarith
  obtain ⟨C_err, hCerr_pos, hfl_ge⟩ :=
    upperSharpBarrier_fracLaplacian1D_ge hs₀ hs₁ hκ_pos hCL_ge1
  -- Choose `R_z ≥ max 4 R_L` with `κ * R_z ^ (-2 * s) < min (1 / 2) δ₀` and
  -- `3 * (C_err + K_W * κ ^ 2 + 1) < a₁ * κ * R_z ^ θ`!
  have ht_sm : Tendsto (fun R : ℝ ↦ κ * R ^ (-(2 * s))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s)).const_mul κ
  have ht_big : Tendsto (fun R : ℝ ↦ a₁ * κ * R ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ_pos).const_mul_atTop (mul_pos ha₁_pos hκ_pos)
  have hev : ∀ᶠ R : ℝ in atTop,
      max 4 R_L ≤ R ∧
      κ * R ^ (-(2 * s)) < min (1 / 2) δ₀ ∧
      3 * (C_err + K_W * κ ^ 2 + 1) < a₁ * κ * R ^ θ :=
    (eventually_ge_atTop (max 4 R_L)).and <|
      (ht_sm.eventually (gt_mem_nhds (lt_min (by norm_num) hδ₀_pos))).and <|
      (ht_big.eventually (eventually_gt_atTop _))
  obtain ⟨R_z, hRz_ge, hRz_sm, hRz_big⟩ := hev.exists
  have hRz_ge4 : 4 ≤ R_z := (le_max_left 4 R_L).trans hRz_ge
  have hRz_pos : 0 < R_z := by linarith
  have hκRz_half : κ * R_z ^ (-2 * s) ≤ 1 / 2 := by
    rw [show (-2 * s : ℝ) = -(2 * s) by ring]; exact hRz_sm.le.trans (min_le_left _ _)
  have hκRz_δ₀ : κ * R_z ^ (-2 * s) < δ₀ := by
    rw [show (-2 * s : ℝ) = -(2 * s) by ring]; exact hRz_sm.trans_le (min_le_right _ _)
  set B : ℝ := κ * R_z ^ θ
  have hB_pos : 0 < B := mul_pos hκ_pos (Real.rpow_pos_of_pos hRz_pos _)
  set v : ℝ → ℝ := upperSharpBarrier s θ κ C_L R_L R_z
  obtain ⟨hv_cont, hv_mem, hv_top, _⟩ :=
    upperSharpBarrier_props hs₀ hθ_pos hκ_pos hCL_ge1 (by linarith) hκRz_half
  have hv_bdd : ∀ y, |v y| ≤ (1 : ℝ) := fun y ↦
    abs_le.mpr ⟨by linarith [(hv_mem y).1], (hv_mem y).2⟩
  -- Apply `barrier_upper_le` on `(R_z, ∞)`
  have hu_le_v : ∀ y : ℝ, u y ≤ v y :=
    barrier_upper_le hs₀ hs₁ hv_cont hu_cont hv_bdd hu_bdd hv_top hu_top (R_cut := R_z)
      (fun y hy ↦ by
        dsimp only [v, upperSharpBarrier]
        split_ifs with h1
        · have hy_m1 : y ≤ -1 := by linarith
          have hd := hdecay_L y hy_m1
          rw [abs_of_neg (by linarith : y < 0)] at hd
          exact hd.trans (mul_le_mul_of_nonneg_right hCL_ge0 (Real.rpow_nonneg (by linarith) _))
        · exact (hu_range y).2)
      (fun x hx ↦ upperSharpBarrier_contDiffAt hRL_pos hRz_pos hx)
      (fun x _ ↦ hu_diff x)
      (fun x hx hvx ↦ by
        have hx_pos : 0 < x := hRz_pos.trans hx
        have hx_ge1 : 1 ≤ x := by linarith
        have hv_x : v x = 1 - (κ * x ^ (-2 * s) - B * x ^ (-(2 * s + θ))) := by
          dsimp only [v, upperSharpBarrier]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (by linarith : -R_L < x) (not_lt.mpr h),
            ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h), twoTermTail_apply]
          dsimp only [B]; ring
        set t : ℝ := κ * x ^ (-2 * s) - B * x ^ (-(2 * s + θ))
        have ht_pos : 0 < t := by
          dsimp only [t, B]
          have hlt : R_z ^ θ < x ^ θ := Real.rpow_lt_rpow hRz_pos.le hx hθ_pos
          have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hκ_pos)
            (Real.rpow_pos_of_pos hx_pos (-(2 * s + θ)))
          have hx_eq : κ * x ^ θ * x ^ (-(2 * s + θ)) = κ * x ^ (-2 * s) := by
            rw [mul_assoc, ← Real.rpow_add hx_pos, show θ + -(2 * s + θ) = -2 * s by ring]
          linarith
        have ht_le_κx : t ≤ κ * x ^ (-2 * s) := by
          dsimp only [t]
          have hnn : 0 ≤ B * x ^ (-(2 * s + θ)) :=
            mul_nonneg hB_pos.le (Real.rpow_nonneg hx_pos.le _)
          linarith
        have ht_lt_δ₀ : t < δ₀ :=
          ht_le_κx.trans_lt ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hRz_pos hx.le (by linarith : -2 * s ≤ 0))
            hκ_pos.le).trans_lt hκRz_δ₀)
        -- Taylor upper bound on `-deriv W (v x)`
        have hW_v : -deriv W (v x) ≤
            (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) -
            a₁ * B * x ^ (-(2 * s + θ)) + K_W * κ ^ 2 * x ^ (-4 * s) := by
          rw [hv_x]
          have htay := (abs_le.mp (hW_taylor t ⟨ht_pos.le, ht_lt_δ₀.le⟩)).1
          have ht_sq : t ^ 2 ≤ κ ^ 2 * x ^ (-4 * s) := by
            have hsq := mul_le_mul ht_le_κx ht_le_κx ht_pos.le (by positivity)
            refine (by ring_nf : t ^ 2 = t * t) ▸ hsq.trans_eq ?_
            calc (κ * x ^ (-2 * s)) * (κ * x ^ (-2 * s))
                = κ ^ 2 * (x ^ (-2 * s) * x ^ (-2 * s)) := by ring
              _ = κ ^ 2 * x ^ (-4 * s) := by
                  rw [← Real.rpow_add hx_pos, show -2 * s + -2 * s = -4 * s by ring]
          have hKW_sq := mul_le_mul_of_nonneg_left ht_sq hKW_nn
          have ha₁_t : a₁ * t = (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) -
              a₁ * B * x ^ (-(2 * s + θ)) := by
            dsimp only [t, κ]
            have hcancel : a₁ * (fracLaplacianConst1D s / (2 * s * a₁)) =
                fracLaplacianConst1D s / (2 * s) := by field_simp [ha₁_pos.ne', hs₀.ne']
            calc a₁ * (fracLaplacianConst1D s / (2 * s * a₁) * x ^ (-2 * s) -
                  B * x ^ (-(2 * s + θ)))
                = a₁ * (fracLaplacianConst1D s / (2 * s * a₁)) * x ^ (-2 * s) -
                  a₁ * B * x ^ (-(2 * s + θ)) := by ring
              _ = (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) -
                  a₁ * B * x ^ (-(2 * s + θ)) := by rw [hcancel]
          linarith
        -- Compare error terms on `x ≥ 1`: each `x ^ (-p) ≤ x ^ (-(2 * s + θ))`
        have hp_4s : x ^ (-4 * s) ≤ x ^ (-(2 * s + θ)) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by have := min_le_left s (1 / 3); linarith)
        have hp_12s : x ^ (-(1 + 2 * s)) ≤ x ^ (-(2 * s + θ)) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by have := min_le_right s (1 / 3); linarith)
        have hp_2sq : x ^ (-(2 * s + q)) ≤ x ^ (-(2 * s + θ)) :=
          Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
        have hfl := hfl_ge R_z hRz_ge hκRz_half x hx
        change (fracLaplacianConst1D s / (2 * s)) * x ^ (-2 * s) -
          C_err * (x ^ (-4 * s) + x ^ (-(1 + 2 * s)) + x ^ (-(2 * s + q))) ≤
          fracLaplacian1D s v x at hfl
        have herr_sum : C_err * (x ^ (-4 * s) + x ^ (-(1 + 2 * s)) + x ^ (-(2 * s + q))) +
            K_W * κ ^ 2 * x ^ (-4 * s) < a₁ * B * x ^ (-(2 * s + θ)) := by
          have hm1 : C_err * (x ^ (-4 * s) + x ^ (-(1 + 2 * s)) + x ^ (-(2 * s + q))) ≤
              3 * C_err * x ^ (-(2 * s + θ)) := by
            have ha := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hp_4s hp_12s) hp_2sq)
              hCerr_pos.le
            linarith
          have hm2 : K_W * κ ^ 2 * x ^ (-4 * s) ≤
              3 * (K_W * κ ^ 2) * x ^ (-(2 * s + θ)) := by
            have ha := mul_le_mul_of_nonneg_left hp_4s (mul_nonneg hKW_nn (sq_nonneg κ))
            have hnn : 0 ≤ K_W * κ ^ 2 * x ^ (-(2 * s + θ)) :=
              mul_nonneg (mul_nonneg hKW_nn (sq_nonneg κ)) (Real.rpow_nonneg hx_pos.le _)
            linarith
          have hlt := mul_lt_mul_of_pos_right hRz_big (Real.rpow_pos_of_pos hx_pos (-(2 * s + θ)))
          have hxp : 0 < x ^ (-(2 * s + θ)) := Real.rpow_pos_of_pos hx_pos _
          have hexp : 3 * C_err * x ^ (-(2 * s + θ)) + 3 * (K_W * κ ^ 2) * x ^ (-(2 * s + θ)) ≤
              3 * (C_err + K_W * κ ^ 2 + 1) * x ^ (-(2 * s + θ)) := by linarith
          have hrhs : a₁ * κ * R_z ^ θ * x ^ (-(2 * s + θ)) = a₁ * B * x ^ (-(2 * s + θ)) := by
            dsimp only [B]; ring
          linarith
        have hfl_gt : -deriv W (v x) < fracLaplacian1D s v x := by linarith
        have hw_lt : deriv W (v x) < deriv W (u x) :=
          hW_mono (v x) (u x) (by rw [hv_x]; linarith) hvx (by linarith [(hu_range x).2])
        linarith [hu_eq x])
  refine ⟨B, hB_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  rcases le_or_gt x R_z with hx_le | hx_gt
  · have hle : κ * x ^ (-2 * s) ≤ B * x ^ (-(2 * s + θ)) := by
      have hrp : x ^ θ ≤ R_z ^ θ := Real.rpow_le_rpow hx_pos.le hx_le hθ_pos.le
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hκ_pos.le)
        (Real.rpow_nonneg hx_pos.le (-(2 * s + θ)))
      have hx_eq : κ * x ^ θ * x ^ (-(2 * s + θ)) = κ * x ^ (-2 * s) := by
        rw [mul_assoc, ← Real.rpow_add hx_pos, show θ + -(2 * s + θ) = -2 * s by ring]
      dsimp only [B]; linarith
    dsimp only [κ, a₁] at hle
    linarith [(hu_range x).2]
  · have hle := hu_le_v x
    have hv_x : v x = twoTermTail s θ κ (-B) x := by
      dsimp only [v, upperSharpBarrier, B]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (by linarith : -R_L < x) (not_lt.mpr h),
        ite_eq_right_iff.mpr fun h ↦ absurd hx_gt (not_lt.mpr h)]
    rw [hv_x, twoTermTail_apply] at hle
    dsimp only [κ, a₁] at hle
    linarith

end SharpLowerBarrier

end Papers.arxiv_2205_04084
