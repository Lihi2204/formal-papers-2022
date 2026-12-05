module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2205_04084.Definition

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2205_04084.HalfPlaneBranchCut
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Barrier Comparison and Sharp Polynomial Decay for the Fractional Allen–Cahn Equation

Formalization of the maximum principle, cutoff kernel estimates, and two-pass barrier comparison
arguments yielding the sharp `O(|x| ^ (-2 * s))` and `O(|x| ^ (-(2 * s + θ)))` tail asymptotics
for Section 3, Surprise 1 (`\label{asyp_res1}`, lines 149–155) of
Debajyoti Choudhuri, *A quick sneak-peek at the $s$-fractional Laplacian operator*
(`arXiv:2205.04084`).

## Main declarations

* `Papers.arxiv_2205_04084.fracLaplacian1D_nonneg_of_isMaxOn`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_nonpos_of_isMinOn`,
  `Papers.arxiv_2205_04084.range_subset_Icc_zero_one_of_well`: global extremum sign principles for
  `fracLaplacian1D s` and `0 ≤ u ≤ 1` range containment for double-well solutions.
* `Papers.arxiv_2205_04084.fracLaplacian1D_eq_inner_add_outer`,
  `Papers.arxiv_2205_04084.abs_integral_ball_secondDiff_le`,
  `Papers.arxiv_2205_04084.integral_Iic_zero_sub_rpow`: inner/outer splitting at radius `r > 0`,
  quantitative `C^2` inner-ball bound, and left-tail power-law kernel integral.
* `Papers.arxiv_2205_04084.exists_rpow_decay_right`,
  `Papers.arxiv_2205_04084.exists_rpow_decay_left`: Pass 1 `O(|x| ^ (-2 * s))` decay bounds on
  both sides.
* `Papers.arxiv_2205_04084.barrier_lower_le`,
  `Papers.arxiv_2205_04084.barrier_upper_le`,
  `Papers.arxiv_2205_04084.exists_well_taylor_params`,
  `Papers.arxiv_2205_04084.twoTermTail`,
  `Papers.arxiv_2205_04084.twoTermTail_contDiffAt`,
  `Papers.arxiv_2205_04084.abs_secondDiff_twoTermTail_le`,
  `Papers.arxiv_2205_04084.neg_le_integral_ball_secondDiff`,
  `Papers.arxiv_2205_04084.integral_Ioc_rpow_neg_le`,
  `Papers.arxiv_2205_04084.integrableOn_Ioc_rpow_neg`,
  `Papers.arxiv_2205_04084.reflect_well_deriv_and_eq`: shared comparison, Taylor, and kernel
  infrastructure used by `Papers.arxiv_2205_04084.SharpUpperBarrier`,
  `Papers.arxiv_2205_04084.SharpLowerBarrier`, and
  `Papers.arxiv_2205_04084.AllenCahnAsymptotics` for the Pass 2 sharp asymptotics.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`:
  - Section 3, Surprise 1 (`\label{asyp_res1}`, lines 149–155):
    `Papers.arxiv_2205_04084.range_subset_Icc_zero_one_of_well`,
    `Papers.arxiv_2205_04084.exists_rpow_decay_right`,
    `Papers.arxiv_2205_04084.exists_rpow_decay_left`.

## Formalization Notes

* Display `\eqref{allen-cahn-type}` (line 152) writes `(-\Delta)^s v = W'(v)` whereas the
  double-well convexity signs `W'(t) < 0` (`t < 0`), `W'(t) > 0` (`t > 1`), `W''(0), W''(1) > 0`
  correspond to `(-\Delta)^s u + W'(u) = 0`.
* Theorem `\ref{asyp_res1}` (line 153) omits the normalization constant `c_{1, 2s}` and writes
  `W''(0)` in place of `W''(1)` on `(0, ∞)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Metric Set FractionalEvolution
open scoped Real Topology

section MaximumPrinciple

/-- Pointwise maximum principle for `fracLaplacian1D s`: at a global maximum `x₀` of `w`,
`0 ≤ fracLaplacian1D s w x₀` for `0 < s < 1`. -/
theorem fracLaplacian1D_nonneg_of_isMaxOn {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {w : ℝ → ℝ} {x₀ : ℝ} (hmax : ∀ y : ℝ, w y ≤ w x₀) :
    0 ≤ fracLaplacian1D s w x₀ := by
  rw [fracLaplacian1D_def]
  have hc := fracLaplacianConst1D_pos hs₀ hs₁
  refine mul_nonneg (by positivity) (integral_nonneg fun h ↦ ?_)
  exact div_nonneg (by linarith [hmax (x₀ + h), hmax (x₀ - h)])
    (Real.rpow_nonneg (abs_nonneg h) _)

/-- Pointwise minimum principle for `fracLaplacian1D s`: at a global minimum `x₀` of `w`,
`fracLaplacian1D s w x₀ ≤ 0` for `0 < s < 1`. -/
theorem fracLaplacian1D_nonpos_of_isMinOn {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {w : ℝ → ℝ} {x₀ : ℝ} (hmin : ∀ y : ℝ, w x₀ ≤ w y) :
    fracLaplacian1D s w x₀ ≤ 0 := by
  rw [fracLaplacian1D_def]
  have hc := fracLaplacianConst1D_pos hs₀ hs₁
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (integral_nonpos fun h ↦ ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmin (x₀ + h), hmin (x₀ - h)])
    (Real.rpow_nonneg (abs_nonneg h) _)

private lemma exists_isMaxOn_univ_of_tendsto {f : ℝ → ℝ} {L₁ L₂ : ℝ} (x₁ : ℝ)
    (hf_cont : Continuous f) (hbot : Tendsto f atBot (𝓝 L₁))
    (htop : Tendsto f atTop (𝓝 L₂)) (hL₁ : L₁ < f x₁) (hL₂ : L₂ < f x₁) :
    ∃ x₀ : ℝ, f x₁ ≤ f x₀ ∧ ∀ y : ℝ, f y ≤ f x₀ := by
  set c : ℝ := (max L₁ L₂ + f x₁) / 2
  have hc_lt : c < f x₁ := by dsimp only [c]; linarith [max_lt hL₁ hL₂]
  have hc₁ : L₁ < c := by dsimp only [c]; linarith [le_max_left L₁ L₂, max_lt hL₁ hL₂]
  have hc₂ : L₂ < c := by dsimp only [c]; linarith [le_max_right L₁ L₂, max_lt hL₁ hL₂]
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp (hbot.eventually (gt_mem_nhds hc₁))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (htop.eventually (gt_mem_nhds hc₂))
  set R : ℝ := max (|R₁| + 1) (max (|R₂| + 1) (|x₁| + 1))
  have hx₁_mem : x₁ ∈ Icc (-R) R :=
    ⟨by linarith [neg_le_abs x₁, le_max_right (|R₂| + 1) (|x₁| + 1),
      le_max_right (|R₁| + 1) (max (|R₂| + 1) (|x₁| + 1))],
     by linarith [le_abs_self x₁, le_max_right (|R₂| + 1) (|x₁| + 1),
      le_max_right (|R₁| + 1) (max (|R₂| + 1) (|x₁| + 1))]⟩
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x₁, hx₁_mem⟩ hf_cont.continuousOn
  refine ⟨x₀, hx₀_max hx₁_mem, fun y ↦ ?_⟩
  by_cases hy : y ∈ Icc (-R) R
  · exact hx₀_max hy
  · have hout : f y < c := by
      rcases lt_or_ge y (-R) with hy_lt | hy_ge
      · have h1 : |R₁| + 1 ≤ R := le_max_left _ _
        exact hR₁ y (by linarith [neg_le_abs R₁])
      · have hR_lt : R < y := lt_of_not_ge fun hle ↦ hy ⟨hy_ge, hle⟩
        have h2 : |R₂| + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
        exact hR₂ y (by linarith [le_abs_self R₂])
    exact (hout.trans hc_lt).le.trans (hx₀_max hx₁_mem)

/-- Range containment `0 ≤ u x ≤ 1` for continuous solutions of
`(-Δ)^s u + W'(u) = 0` (`0 < s < 1`) satisfying `u(-∞) = 0`, `u(+∞) = 1`, `W' < 0` on `(-∞, 0)`,
and `W' > 0` on `(1, ∞)`. -/
theorem range_subset_Icc_zero_one_of_well {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {W u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) (hu_top : Tendsto u atTop (𝓝 1))
    (hW_neg : ∀ t < 0, deriv W t < 0) (hW_pos : ∀ t > 1, 0 < deriv W t) :
    ∀ x : ℝ, 0 ≤ u x ∧ u x ≤ 1 := fun x ↦ ⟨by
  by_contra hlt; replace hlt : u x < 0 := lt_of_not_ge hlt
  obtain ⟨x₀, hx₀_ge, hx₀_max⟩ := exists_isMaxOn_univ_of_tendsto (f := fun y ↦ -u y)
    (L₁ := 0) (L₂ := -1) x hu_cont.neg (by simpa using hu_bot.neg) hu_top.neg
    (by linarith) (by linarith)
  have hmin : ∀ y : ℝ, u x₀ ≤ u y := fun y ↦ by linarith [hx₀_max y]
  have hfl := fracLaplacian1D_nonpos_of_isMinOn hs₀ hs₁ hmin
  linarith [hu_eq x₀, hW_neg (u x₀) (by linarith)], by
  by_contra hgt; replace hgt : 1 < u x := lt_of_not_ge hgt
  obtain ⟨x₀, hx₀_le, hx₀_max⟩ := exists_isMaxOn_univ_of_tendsto x hu_cont
    hu_bot hu_top (by linarith) hgt
  have hfl := fracLaplacian1D_nonneg_of_isMaxOn hs₀ hs₁ hx₀_max
  linarith [hu_eq x₀, hW_pos (u x₀) (by linarith)]⟩

end MaximumPrinciple

section InnerOuterSplitting

private lemma rpow_div_two_neg {x p : ℝ} (hx : 0 < x) :
    (x / 2) ^ (-p) = 2 ^ p * x ^ (-p) := by
  rw [Real.div_rpow hx.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]

/-- Local quadratic second-difference bound derived from `ContDiffAt ℝ 2 v x`. -/
theorem exists_second_diff_bound_of_contDiffAt_real {v : ℝ → ℝ} {x : ℝ}
    (hv_diff : ContDiffAt ℝ 2 v x) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| ≤ δ → |2 * v x - v (x + h) - v (x - h)| ≤ C * h ^ 2 := by
  obtain ⟨f', ⟨u₁, hu₁, hf'⟩, hv_f'⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hv_diff
  obtain ⟨f'', u₂, hu₂, hf''_cont, hf''⟩ := contDiffAt_one_iff.mp hv_f'
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu₁ hu₂)
  set δ : ℝ := r / 2
  have hcb_sub : Metric.closedBall x δ ⊆ u₁ ∩ u₂ :=
    (Metric.closedBall_subset_ball (by dsimp only [δ]; linarith)).trans hr_sub
  obtain ⟨K, hK⟩ := (isCompact_closedBall x δ).exists_bound_of_continuousOn
    (hf''_cont.mono (hcb_sub.trans inter_subset_right))
  have hK_nn : 0 ≤ K := (norm_nonneg (f'' x)).trans
    (hK x (Metric.mem_closedBall_self (by positivity)))
  have hIcc_cb : ∀ z ∈ Icc (x - δ) (x + δ), z ∈ Metric.closedBall x δ := fun z hz ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨2 * K, δ, by positivity, fun h hh ↦ ?_⟩
  have hsec := second_diff_le_of_bdd_deriv hK_nn (f' := fun z ↦ f' z 1)
    (f'' := fun z ↦ f'' z 1 1)
    (fun z hz ↦ (hf' z (hcb_sub (hIcc_cb z hz)).1).hasDerivAt)
    (fun z hz ↦ ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp z
      (hf'' z (hcb_sub (hIcc_cb z hz)).2)).hasDerivAt)
    (fun z hz ↦ by
      rw [← Real.norm_eq_abs]
      calc ‖f'' z 1 1‖ ≤ ‖f'' z 1‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖f'' z‖ * ‖(1 : ℝ)‖) * ‖(1 : ℝ)‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖f'' z‖ := by simp
        _ ≤ K := hK z (hIcc_cb z hz))
    (x := x) (h := h) ⟨by linarith [abs_nonneg h], by linarith⟩
    ⟨by linarith, by linarith [abs_nonneg h]⟩
  rw [show 2 * v x - v (x + h) - v (x - h) = -(v (x + h) + v (x - h) - 2 * v x) by ring, abs_neg]
  exact hsec

/-- Inner/outer cutoff decomposition of `fracLaplacian1D s v x` at radius `r > 0` for bounded
measurable `v` that is `C^2` at `x` (`0 < s < 1`). -/
theorem fracLaplacian1D_eq_inner_add_outer {s M r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hr : 0 < r) {v : ℝ → ℝ} (hv_meas : AEStronglyMeasurable v volume)
    (hv_bdd : ∀ y, |v y| ≤ M) {x : ℝ} (hv_diff : ContDiffAt ℝ 2 v x) :
    fracLaplacian1D s v x =
      (fracLaplacianConst1D s / 2) *
        (∫ h in Metric.ball (0 : ℝ) r, (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s)) +
      fracLaplacianConst1D s *
        ∫ y in (Metric.ball x r)ᶜ, (v x - v y) / |x - y| ^ (1 + 2 * s) := by
  have hint := integrable_fracLaplacian1D_integrand hs₀ hs₁ hv_meas hv_bdd
    (exists_second_diff_bound_of_contDiffAt_real hv_diff)
  have hsym := integral_sub_div_norm_compl_ball_eq (E := ℝ) hs₀ hv_meas hv_bdd x hr
  have hfin : (Module.finrank ℝ ℝ : ℝ) + 2 * s = 1 + 2 * s := by
    rw [Module.finrank_self ℝ, Nat.cast_one]
  simp_rw [hfin, Real.norm_eq_abs] at hsym
  have hneg : (∫ h in (Metric.ball (0 : ℝ) r)ᶜ,
        (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s)) =
      -(∫ h in (Metric.ball (0 : ℝ) r)ᶜ,
        (v (x + h) + v (x - h) - 2 * v x) / |h| ^ (1 + 2 * s)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun isOpen_ball.isClosed_compl.measurableSet fun _ _ ↦ by ring
  rw [fracLaplacian1D_def, ← integral_add_compl isOpen_ball.measurableSet hint, hneg,
    show -(∫ h in (Metric.ball (0 : ℝ) r)ᶜ,
      (v (x + h) + v (x - h) - 2 * v x) / |h| ^ (1 + 2 * s)) =
      2 * ∫ y in (Metric.ball x r)ᶜ, (v x - v y) / |x - y| ^ (1 + 2 * s) by linarith]
  ring

private lemma integral_ball_norm_rpow_one_sub_two_mul {s r : ℝ} (hs₁ : s < 1) (hr : 0 < r) :
    ∫ h in Metric.ball (0 : ℝ) r, ‖h‖ ^ (1 - 2 * s) = r ^ (2 - 2 * s) / (1 - s) := by
  have hrw := TauCeti.integral_norm_rpow_ball (E := ℝ) (mu := volume)
    (s := 1 - 2 * s) (by rw [Module.finrank_self ℝ, Nat.cast_one]; linarith) hr.le
  rw [Module.finrank_self ℝ, Nat.cast_one, Real.volume_real_ball] at hrw
  · rw [hrw]; nth_rw 1 [show (1 : ℝ) + (1 - 2 * s) = 2 - 2 * s by ring]
    rw [show (1 : ℝ) + (1 - 2 * s) = 2 * (1 - s) by ring]; field_simp [(sub_pos.mpr hs₁).ne']
  · norm_num

/-- Inner-ball `C^2` cutoff estimate for `fracLaplacian1D s`:
if `|2 * v x - v (x + h) - v (x - h)| ≤ 2 * M₂ * h ^ 2` on `ball 0 r`, then the inner integral
has magnitude at most `(2 * M₂ / (1 - s)) * r ^ (2 - 2 * s)`. -/
theorem abs_integral_ball_secondDiff_le {s r M₂ : ℝ} (_hs₀ : 0 < s) (hs₁ : s < 1)
    (hr : 0 < r) (hM₂ : 0 ≤ M₂) {v : ℝ → ℝ} {x : ℝ}
    (hquad : ∀ h ∈ Metric.ball (0 : ℝ) r, |2 * v x - v (x + h) - v (x - h)| ≤ 2 * M₂ * h ^ 2) :
    |∫ h in Metric.ball (0 : ℝ) r, (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s)| ≤
      (2 * M₂ / (1 - s)) * r ^ (2 - 2 * s) := by
  by_cases hint : IntegrableOn
      (fun h : ℝ ↦ (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s))
      (Metric.ball (0 : ℝ) r) volume
  · have hdom_int : IntegrableOn (fun h : ℝ ↦ (2 * M₂) * ‖h‖ ^ (1 - 2 * s))
        (Metric.ball (0 : ℝ) r) volume :=
      (TauCeti.integrableOn_norm_rpow_ball (E := ℝ) (mu := volume)
        (by rw [Module.finrank_self ℝ, Nat.cast_one]; linarith)).const_mul _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hint.norm hdom_int isOpen_ball.measurableSet fun h hh ↦ ?_).trans_eq ?_)
    · by_cases h0 : h = 0
      · subst h0; simp only [add_zero, sub_zero, abs_zero,
          Real.zero_rpow (by linarith : (1 + 2 * s) ≠ 0), div_zero, norm_zero]; positivity
      · have hpos : 0 < |h| := abs_pos.mpr h0
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hpos.le _), Real.norm_eq_abs]
        calc |2 * v x - v (x + h) - v (x - h)| / |h| ^ (1 + 2 * s)
            ≤ (2 * M₂ * h ^ 2) / |h| ^ (1 + 2 * s) :=
              div_le_div_of_nonneg_right (hquad h hh) (Real.rpow_nonneg hpos.le _)
          _ = (2 * M₂) * (|h| ^ (2 : ℝ) / |h| ^ (1 + 2 * s)) := by rw [Real.rpow_two, sq_abs]; ring
          _ = (2 * M₂) * |h| ^ (1 - 2 * s) := by rw [← Real.rpow_sub hpos]; congr 2; ring
    · rw [integral_const_mul, integral_ball_norm_rpow_one_sub_two_mul hs₁ hr]; ring
  · rw [integral_undef hint, abs_zero]; have := sub_pos.mpr hs₁; positivity

/-- One-sided lower bound on the inner-ball second-difference integral for functions dominated
above near `x` by a `C^2` profile. -/
theorem neg_le_integral_ball_secondDiff {s r M₂ : ℝ} (hs₁ : s < 1) (hr : 0 < r)
    (hM₂ : 0 ≤ M₂) {v : ℝ → ℝ} {x : ℝ}
    (hint : IntegrableOn (fun h : ℝ ↦ (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s))
      (Metric.ball (0 : ℝ) r) volume)
    (hlow : ∀ h ∈ Metric.ball (0 : ℝ) r, -(2 * M₂ * h ^ 2) ≤ 2 * v x - v (x + h) - v (x - h)) :
    -((2 * M₂ / (1 - s)) * r ^ (2 - 2 * s)) ≤
      ∫ h in Metric.ball (0 : ℝ) r, (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s) := by
  have hdom_int : IntegrableOn (fun h : ℝ ↦ -(2 * M₂) * ‖h‖ ^ (1 - 2 * s))
      (Metric.ball (0 : ℝ) r) volume :=
    (TauCeti.integrableOn_norm_rpow_ball (E := ℝ) (mu := volume)
      (by rw [Module.finrank_self ℝ, Nat.cast_one]; linarith)).const_mul _
  refine (le_of_eq (by
    rw [integral_const_mul, integral_ball_norm_rpow_one_sub_two_mul hs₁ hr]; ring)).trans
    (setIntegral_mono_on hdom_int hint isOpen_ball.measurableSet fun h hh ↦ ?_)
  by_cases h0 : h = 0
  · subst h0; rw [add_zero, sub_zero, show 2 * v x - v x - v x = 0 by ring, zero_div, norm_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by linarith)) (Real.rpow_nonneg le_rfl _)
  · have hpos : 0 < |h| := abs_pos.mpr h0
    rw [Real.norm_eq_abs]
    calc -(2 * M₂) * |h| ^ (1 - 2 * s)
        = -(2 * M₂ * (|h| ^ (2 : ℝ) / |h| ^ (1 + 2 * s))) := by rw [← Real.rpow_sub hpos]; ring_nf
      _ = (-(2 * M₂ * h ^ 2)) / |h| ^ (1 + 2 * s) := by rw [Real.rpow_two, sq_abs]; ring
      _ ≤ (2 * v x - v (x + h) - v (x - h)) / |h| ^ (1 + 2 * s) :=
          div_le_div_of_nonneg_right (hlow h hh) (Real.rpow_nonneg hpos.le _)

/-- Integrability of `(x - y) ^ (-(1 + 2 * s))` on `Iic a` when `a < x` and `0 < s`. -/
theorem integrableOn_Iic_sub_rpow {s a x : ℝ} (hs₀ : 0 < s) (hax : a < x) :
    IntegrableOn (fun y : ℝ ↦ (x - y) ^ (-(1 + 2 * s))) (Set.Iic a) volume := by
  have hpre : (fun y : ℝ ↦ x - y) ⁻¹' Ioi (x - a) = Iio a := by
    ext y; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).integrableOn_comp_preimage
    (Homeomorph.subLeft x).measurableEmbedding (s := Ioi (x - a))
    (f := fun t : ℝ ↦ t ^ (-(1 + 2 * s)))
  rw [hpre] at hmp
  exact (hmp.mpr (integrableOn_Ioi_rpow_of_lt (by linarith) (sub_pos.mpr hax))).congr_set_ae
    Iio_ae_eq_Iic.symm

/-- Exact evaluation of `∫ y in Iic a, (x - y) ^ (-(1 + 2 * s))` for `a < x` and `0 < s`. -/
theorem integral_Iic_sub_rpow {s a x : ℝ} (hs₀ : 0 < s) (hax : a < x) :
    ∫ y in Set.Iic a, (x - y) ^ (-(1 + 2 * s)) = (x - a) ^ (-2 * s) / (2 * s) := by
  have hpre : (fun y : ℝ ↦ x - y) ⁻¹' Ioi (x - a) = Iio a := by
    ext y; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).setIntegral_preimage_emb
    (Homeomorph.subLeft x).measurableEmbedding (fun t : ℝ ↦ t ^ (-(1 + 2 * s))) (Ioi (x - a))
  rw [hpre] at hmp
  rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, hmp,
    integral_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) (sub_pos.mpr hax),
    show -(1 + 2 * s) + 1 = -2 * s by ring]
  field_simp [hs₀.ne']

/-- Left-tail integral evaluation: for `0 < s` and `0 < x`,
`∫ y in Set.Iic (0 : ℝ), (x - y) ^ (-(1 + 2 * s)) = x ^ (-2 * s) / (2 * s)`. -/
theorem integral_Iic_zero_sub_rpow {s x : ℝ} (hs₀ : 0 < s) (hx : 0 < x) :
    ∫ y in Set.Iic (0 : ℝ), (x - y) ^ (-(1 + 2 * s)) = x ^ (-2 * s) / (2 * s) := by
  simpa using integral_Iic_sub_rpow hs₀ hx

/-- Decomposition of the complement of a 1D open ball into two closed half-lines. -/
theorem compl_ball_eq_Iic_union_Ici {x r : ℝ} :
    (Metric.ball x r)ᶜ = Iic (x - r) ∪ Ici (x + r) := by
  ext y
  simp only [mem_compl_iff, Metric.mem_ball, Real.dist_eq, not_lt, mem_union, mem_Iic, mem_Ici]
  exact ⟨fun h ↦ (le_abs.mp h).elim (fun h1 ↦ Or.inr (by linarith)) (fun h1 ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ (by linarith : r ≤ -(y - x)).trans (neg_le_abs _))
      (fun h1 ↦ (by linarith : r ≤ y - x).trans (le_abs_self _))⟩

/-- Integrability of `(y - x) ^ (-(1 + 2 * s))` on `Ici b` when `x < b` and `0 < s`. -/
theorem integrableOn_Ici_sub_rpow {s b x : ℝ} (hs₀ : 0 < s) (hxb : x < b) :
    IntegrableOn (fun y : ℝ ↦ (y - x) ^ (-(1 + 2 * s))) (Set.Ici b) volume := by
  have hpre : (fun y : ℝ ↦ y + -x) ⁻¹' Ioi (b - x) = Ioi b := by
    ext y; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-x)).integrableOn_comp_preimage
    (Homeomorph.addRight (-x)).measurableEmbedding (s := Ioi (b - x))
    (f := fun t : ℝ ↦ t ^ (-(1 + 2 * s)))
  rw [hpre] at hmp; simp_rw [sub_eq_add_neg]
  exact (hmp.mpr (integrableOn_Ioi_rpow_of_lt (by linarith) (sub_pos.mpr hxb))).congr_set_ae
    Ioi_ae_eq_Ici.symm

/-- Exact evaluation of `∫ y in Ici b, (y - x) ^ (-(1 + 2 * s))` for `x < b` and `0 < s`. -/
theorem integral_Ici_sub_rpow {s b x : ℝ} (hs₀ : 0 < s) (hxb : x < b) :
    ∫ y in Set.Ici b, (y - x) ^ (-(1 + 2 * s)) = (b - x) ^ (-2 * s) / (2 * s) := by
  have hpre : (fun y : ℝ ↦ y + -x) ⁻¹' Ioi (b - x) = Ioi b := by
    ext y; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) (-x)).setIntegral_preimage_emb
    (Homeomorph.addRight (-x)).measurableEmbedding (fun t : ℝ ↦ t ^ (-(1 + 2 * s))) (Ioi (b - x))
  rw [hpre] at hmp; simp_rw [sub_eq_add_neg]
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, hmp, ← sub_eq_add_neg,
    integral_Ioi_rpow_of_lt (by linarith : -(1 + 2 * s) < -1) (sub_pos.mpr hxb),
    show -(1 + 2 * s) + 1 = -2 * s by ring]
  field_simp [hs₀.ne']

/-- Two-term algebraic tail profile `1 - α * y ^ (-2 * s) - β * y ^ (-(2 * s + θ))`. -/
@[expose] def twoTermTail (s θ α β y : ℝ) : ℝ :=
  1 - α * y ^ (-2 * s) - β * y ^ (-(2 * s + θ))

/-- Definitional formula for `twoTermTail`. -/
@[simp]
theorem twoTermTail_apply (s θ α β y : ℝ) :
    twoTermTail s θ α β y = 1 - α * y ^ (-2 * s) - β * y ^ (-(2 * s + θ)) := rfl

/-- Quantitative `C^2` second-difference bound for `twoTermTail s θ α β` on `ball 0 (x / 2)`. -/
theorem abs_secondDiff_twoTermTail_le {s θ α β K x : ℝ} (hs₀ : 0 < s) (hθ₀ : 0 < θ)
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hβ : |β| ≤ K * x ^ θ) (hx : 2 ≤ x) {h : ℝ}
    (hh : h ∈ Metric.ball (0 : ℝ) (x / 2)) :
    |2 * twoTermTail s θ α β x - twoTermTail s θ α β (x + h) - twoTermTail s θ α β (x - h)| ≤
      2 * ((2 * s + θ) * (2 * s + θ + 1) * 2 ^ (2 * s + θ + 2) * (α + K) *
        x ^ (-(2 * s + 2))) * h ^ 2 := by
  have hh_lt : |h| < x / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hx_pos : 0 < x := by linarith
  have hIcc_pos : ∀ y ∈ Icc (x - x / 2) (x + x / 2), 0 < y := fun y hy ↦ by linarith [hy.1]
  set M₂ : ℝ := (2 * s + θ) * (2 * s + θ + 1) * 2 ^ (2 * s + θ + 2) * (α + K) *
    x ^ (-(2 * s + 2))
  let f' : ℝ → ℝ := fun y ↦ α * (2 * s) * y ^ (-(2 * s + 1)) +
    β * (2 * s + θ) * y ^ (-(2 * s + θ + 1))
  let f'' : ℝ → ℝ := fun y ↦ -(α * (2 * s * (2 * s + 1))) * y ^ (-(2 * s + 2)) -
    β * ((2 * s + θ) * (2 * s + θ + 1)) * y ^ (-(2 * s + θ + 2))
  have hf : ∀ y ∈ Icc (x - x / 2) (x + x / 2), HasDerivAt (twoTermTail s θ α β) (f' y) y :=
    fun y hy ↦ by
      have hd1 := ((hasDerivAt_id' y).rpow_const (p := -2 * s)
        (Or.inl (hIcc_pos y hy).ne')).const_mul α
      have hd2 := ((hasDerivAt_id' y).rpow_const (p := -(2 * s + θ))
        (Or.inl (hIcc_pos y hy).ne')).const_mul β
      refine ((hd1.const_sub 1).sub hd2).congr_deriv ?_
      dsimp only [f']
      rw [show -2 * s - 1 = -(2 * s + 1) by ring,
        show -(2 * s + θ) - 1 = -(2 * s + θ + 1) by ring]; ring
  have hf' : ∀ y ∈ Icc (x - x / 2) (x + x / 2), HasDerivAt f' (f'' y) y := fun y hy ↦ by
    have hd1 := ((hasDerivAt_id' y).rpow_const (p := -(2 * s + 1))
      (Or.inl (hIcc_pos y hy).ne')).const_mul (α * (2 * s))
    have hd2 := ((hasDerivAt_id' y).rpow_const (p := -(2 * s + θ + 1))
      (Or.inl (hIcc_pos y hy).ne')).const_mul (β * (2 * s + θ))
    refine (hd1.add hd2).congr_deriv ?_
    dsimp only [f'']
    rw [show -(2 * s + 1) - 1 = -(2 * s + 2) by ring,
      show -(2 * s + θ + 1) - 1 = -(2 * s + θ + 2) by ring]; ring
  have hbdd : ∀ y ∈ Icc (x - x / 2) (x + x / 2), |f'' y| ≤ M₂ := fun y hy ↦ by
    have hy_ge : x / 2 ≤ y := by linarith [hy.1]
    have hc1 : 2 * s * (2 * s + 1) ≤ (2 * s + θ) * (2 * s + θ + 1) := by nlinarith
    have hp1 : y ^ (-(2 * s + 2)) ≤ 2 ^ (2 * s + θ + 2) * x ^ (-(2 * s + 2)) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hy_ge (by linarith)).trans <| by
        rw [rpow_div_two_neg hx_pos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
          (Real.rpow_nonneg hx_pos.le _)
    have hp2 : |β| * y ^ (-(2 * s + θ + 2)) ≤ K * (2 ^ (2 * s + θ + 2) * x ^ (-(2 * s + 2))) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hy_ge
        (by linarith : -(2 * s + θ + 2) ≤ 0)
      have h2 : x ^ θ * (x / 2) ^ (-(2 * s + θ + 2)) =
          2 ^ (2 * s + θ + 2) * x ^ (-(2 * s + 2)) := by
        rw [rpow_div_two_neg hx_pos, mul_left_comm, ← Real.rpow_add hx_pos,
          show θ + -(2 * s + θ + 2) = -(2 * s + 2) by ring]
      exact (mul_le_mul hβ h1 (Real.rpow_nonneg (hIcc_pos y hy).le _) (by positivity)).trans_eq
        (by rw [mul_assoc, h2])
    have htri : |f'' y| ≤ α * (2 * s * (2 * s + 1)) * y ^ (-(2 * s + 2)) +
        |β| * ((2 * s + θ) * (2 * s + θ + 1)) * y ^ (-(2 * s + θ + 2)) := by
      dsimp only [f'']; refine (abs_sub _ _).trans ?_
      simp only [abs_mul, abs_neg, abs_of_nonneg hα,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s * (2 * s + 1)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * s + θ) * (2 * s + θ + 1)),
        abs_of_nonneg (Real.rpow_nonneg (hIcc_pos y hy).le _)]; exact le_rfl
    have ht1 := mul_le_mul (mul_le_mul_of_nonneg_left hc1 hα) hp1
      (Real.rpow_nonneg (hIcc_pos y hy).le _) (by positivity)
    have ht2 : |β| * ((2 * s + θ) * (2 * s + θ + 1)) * y ^ (-(2 * s + θ + 2)) ≤
        K * ((2 * s + θ) * (2 * s + θ + 1)) * (2 ^ (2 * s + θ + 2) * x ^ (-(2 * s + 2))) := by
      have hm := mul_le_mul_of_nonneg_left hp2
        (by positivity : 0 ≤ (2 * s + θ) * (2 * s + θ + 1))
      linarith
    exact htri.trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [M₂]; ring))
  have hsec := second_diff_le_of_bdd_deriv (by positivity : 0 ≤ M₂) hf hf' hbdd
    (x := x) (h := h) ⟨by linarith [abs_nonneg h], by linarith⟩
    ⟨by linarith, by linarith [abs_nonneg h]⟩
  rw [show 2 * twoTermTail s θ α β x - twoTermTail s θ α β (x + h) - twoTermTail s θ α β (x - h) =
    -(twoTermTail s θ α β (x + h) + twoTermTail s θ α β (x - h) - 2 * twoTermTail s θ α β x) by
    ring, abs_neg]
  exact hsec

end InnerOuterSplitting

section BarrierPass1

private lemma fracLaplacian1D_sub {s M₁ M₂ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v w : ℝ → ℝ} (hv_meas : AEStronglyMeasurable v volume) (hv_bdd : ∀ y, |v y| ≤ M₁)
    (hw_meas : AEStronglyMeasurable w volume) (hw_bdd : ∀ y, |w y| ≤ M₂)
    {x : ℝ} (hv_diff : ContDiffAt ℝ 2 v x) (hw_diff : ContDiffAt ℝ 2 w x) :
    fracLaplacian1D s (fun y ↦ v y - w y) x = fracLaplacian1D s v x - fracLaplacian1D s w x := by
  have hv_int := integrable_fracLaplacian1D_integrand hs₀ hs₁ hv_meas hv_bdd
    (exists_second_diff_bound_of_contDiffAt_real hv_diff)
  have hw_int := integrable_fracLaplacian1D_integrand hs₀ hs₁ hw_meas hw_bdd
    (exists_second_diff_bound_of_contDiffAt_real hw_diff)
  rw [fracLaplacian1D_def, fracLaplacian1D_def, fracLaplacian1D_def, ← mul_sub,
    ← integral_sub hv_int hw_int]
  exact congrArg _ (integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring))

private lemma fracLaplacian1D_rescale {s R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) (x : ℝ) :
    fracLaplacian1D s (fun y ↦ f (y / R)) x = R ^ (-2 * s) * fracLaplacian1D s f (x / R) := by
  rw [fracLaplacian1D_def, fracLaplacian1D_def]
  have hcomp := Measure.integral_comp_mul_left
    (fun h : ℝ ↦ (2 * f (x / R) - f ((x + h) / R) - f ((x - h) / R)) / |h| ^ (1 + 2 * s)) R
  have hpt : ∀ t : ℝ,
      (2 * f (x / R) - f ((x + R * t) / R) - f ((x - R * t) / R)) / |R * t| ^ (1 + 2 * s) =
        R ^ (-(1 + 2 * s)) *
          ((2 * f (x / R) - f (x / R + t) - f (x / R - t)) / |t| ^ (1 + 2 * s)) := fun t ↦ by
    rw [show (x + R * t) / R = x / R + t by field_simp [hR.ne'],
      show (x - R * t) / R = x / R - t by field_simp [hR.ne'],
      abs_mul, abs_of_pos hR, Real.mul_rpow hR.le (abs_nonneg t), Real.rpow_neg hR.le]; ring
  simp_rw [hpt, integral_const_mul] at hcomp
  rw [abs_inv, abs_of_pos hR, smul_eq_mul] at hcomp
  have hmul : (∫ h : ℝ, (2 * f (x / R) - f ((x + h) / R) - f ((x - h) / R)) / |h| ^ (1 + 2 * s)) =
      R * R ^ (-(1 + 2 * s)) *
        ∫ t : ℝ, (2 * f (x / R) - f (x / R + t) - f (x / R - t)) / |t| ^ (1 + 2 * s) := by
    rw [mul_assoc, ← inv_mul_eq_iff_eq_mul₀ hR.ne']; exact hcomp.symm
  rw [hmul, show R * R ^ (-(1 + 2 * s)) = R ^ (-2 * s) by
    nth_rw 1 [← Real.rpow_one R]; rw [← Real.rpow_add hR]; congr 1; ring]
  ring

/-- Lower-barrier comparison principle on `(R_cut, ∞)`: if `v ≤ u` on `(-∞, R_cut]`,
`v, u → 1` at `+∞`, and `(-Δ)^s v < (-Δ)^s u` whenever `x > R_cut` and `u x < v x`,
then `v ≤ u` everywhere on `ℝ`. -/
theorem barrier_lower_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v u : ℝ → ℝ} (hv_cont : Continuous v) (hu_cont : Continuous u)
    {M₁ M₂ : ℝ} (hv_bdd : ∀ y, |v y| ≤ M₁) (hu_bdd : ∀ y, |u y| ≤ M₂)
    (hv_top : Tendsto v atTop (𝓝 1)) (hu_top : Tendsto u atTop (𝓝 1))
    {R_cut : ℝ} (h_le : ∀ y ≤ R_cut, v y ≤ u y)
    (hv_diff : ∀ x > R_cut, ContDiffAt ℝ 2 v x) (hu_diff : ∀ x > R_cut, ContDiffAt ℝ 2 u x)
    (h_strict : ∀ x > R_cut, u x < v x → fracLaplacian1D s v x < fracLaplacian1D s u x) :
    ∀ y : ℝ, v y ≤ u y := by
  by_contra hnot; push Not at hnot; obtain ⟨x₁, hx₁_lt⟩ := hnot
  have hR_lt : R_cut < x₁ := lt_of_not_ge fun hle ↦ (h_le x₁ hle).not_gt hx₁_lt
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((by simpa using hv_top.sub hu_top :
    Tendsto (fun x : ℝ ↦ v x - u x) atTop (𝓝 0)).eventually
    (gt_mem_nhds (by linarith : (0 : ℝ) < (v x₁ - u x₁) / 2)))
  set R : ℝ := max (R₀ + 1) (x₁ + 1)
  have hx₁_mem : x₁ ∈ Icc R_cut R := ⟨hR_lt.le, le_trans (by linarith) (le_max_right _ _)⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn (f := fun y ↦ v y - u y)
    ⟨x₁, hx₁_mem⟩ (hv_cont.sub hu_cont).continuousOn
  have hx₀_max' : ∀ y ∈ Icc R_cut R, v y - u y ≤ v x₀ - u x₀ := fun y hy ↦ hx₀_max hy
  have hx₀_pos : 0 < v x₀ - u x₀ := lt_of_lt_of_le (by linarith) (hx₀_max' x₁ hx₁_mem)
  have hx₀_gt : R_cut < x₀ := lt_of_le_of_ne hx₀_mem.1 fun heq ↦ by linarith [h_le x₀ heq.symm.le]
  have hmax_univ : ∀ y : ℝ, v y - u y ≤ v x₀ - u x₀ := fun y ↦ by
    by_cases hy : y ∈ Icc R_cut R
    · exact hx₀_max' y hy
    · rcases lt_or_ge y R_cut with hy_lt | hy_ge
      · linarith [h_le y hy_lt.le]
      · have hR_lt_y : R < y := lt_of_not_ge fun hle ↦ hy ⟨hy_ge, hle⟩
        exact (hR₀ y (by linarith [le_max_left (R₀ + 1) (x₁ + 1)])).le.trans
          (by linarith [hx₀_max' x₁ hx₁_mem])
  have hfl := fracLaplacian1D_nonneg_of_isMaxOn hs₀ hs₁ hmax_univ
  rw [fracLaplacian1D_sub hs₀ hs₁ hv_cont.aestronglyMeasurable hv_bdd
      hu_cont.aestronglyMeasurable hu_bdd (hv_diff x₀ hx₀_gt) (hu_diff x₀ hx₀_gt)] at hfl
  linarith [h_strict x₀ hx₀_gt (by linarith)]

private lemma exists_well_convex_params {W : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ ε ∧
      (∀ y z, 1 - δ₀ ≤ y → y < z → z ≤ 1 + δ₀ → deriv W y < deriv W z) ∧
      (∀ t ∈ Icc (0 : ℝ) δ₀, deriv W (1 - t) ≤ -(deriv (deriv W) 1 / 2) * t) := by
  have hW2 : ContDiff ℝ ((1 : ℕ) + 1) W := hW
  have hW'_cd : ContDiff ℝ 1 (deriv W) := (contDiff_succ_iff_deriv.mp hW2).2.2
  have hW'_diff : Differentiable ℝ (deriv W) := hW'_cd.differentiable (by norm_num)
  have hW1_cd : ContDiff ℝ ((0 : ℕ) + 1) (deriv W) := hW'_cd
  have hW''_cont : Continuous (deriv (deriv W)) :=
    contDiff_zero.mp (contDiff_succ_iff_deriv.mp hW1_cd).2.2
  obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp (hW''_cont.continuousAt (x := 1))
    (deriv (deriv W) 1 / 2) (by linarith)
  set δ₀ : ℝ := min ε (δ' / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hε (by linarith)
  have hmvt : ∀ y z, 1 - δ₀ ≤ y → y < z → z ≤ 1 + δ₀ →
      (deriv (deriv W) 1 / 2) * (z - y) ≤ deriv W z - deriv W y := fun y z hy hyz hz ↦ by
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (deriv W) (deriv (deriv W)) hyz
      (fun t _ ↦ (hW'_diff t).hasDerivAt.continuousAt.continuousWithinAt)
      (fun t _ ↦ (hW'_diff t).hasDerivAt)
    have hdist : dist c 1 < δ' := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hc.1, min_le_right ε (δ' / 2)],
        by linarith [hc.2, min_le_right ε (δ' / 2)]⟩
    have hmem := hball hdist
    rw [Real.dist_eq, abs_lt] at hmem
    rw [eq_div_iff (sub_pos.mpr hyz).ne'] at heq
    nlinarith [sub_pos.mpr hyz]
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, fun y z hy hyz hz ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := hmvt y z hy hyz hz
    have h2 := mul_pos (by linarith : 0 < deriv (deriv W) 1 / 2) (sub_pos.mpr hyz)
    linarith
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hW1]
    · have hle := hmvt (1 - t) 1 (by linarith [ht.2]) (by linarith) (by linarith)
      rw [hW1] at hle; linarith

private noncomputable def barrierOneProfile (s z : ℝ) : ℝ :=
  if z ≤ 1 then 0 else 1 - z ^ (-2 * s)

private lemma barrierOneProfile_props {s : ℝ} (hs₀ : 0 < s) :
    Continuous (barrierOneProfile s) ∧
      (∀ z, 0 ≤ barrierOneProfile s z ∧ barrierOneProfile s z ≤ 1) ∧
      (∀ z > 1, ContDiffAt ℝ 2 (barrierOneProfile s) z) := by
  refine ⟨continuous_if_le continuous_id continuous_const continuousOn_const
    (continuousOn_const.sub (continuousOn_id.rpow_const fun z hz ↦
      Or.inl (by simp only [id_eq]; linarith [show 1 ≤ z from hz])))
    (fun z hz ↦ by rw [hz, Real.one_rpow, sub_self]), fun z ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [barrierOneProfile]; split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hz1 : 1 < z := lt_of_not_ge h
      have hle1 : z ^ (-2 * s) ≤ 1 := by
        rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hz1.le (by linarith))
      exact ⟨by linarith, by linarith [Real.rpow_nonneg (by linarith : 0 ≤ z) (-2 * s)]⟩
  · have hcongr : barrierOneProfile s =ᶠ[𝓝 z] fun y : ℝ ↦ 1 - y ^ (-2 * s) := by
      filter_upwards [eventually_gt_nhds hz] with y hy
      simp [barrierOneProfile, not_le.mpr hy]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hcongr
    exact contDiffAt_const.sub
      (contDiffAt_id.rpow contDiffAt_const (by simp only [id_eq]; linarith))

private lemma barrierOneProfile_fracLaplacian1D_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C > 0, ∀ z ≥ 2, fracLaplacian1D s (barrierOneProfile s) z ≤ C * z ^ (-2 * s) := by
  have hc_pos := fracLaplacianConst1D_pos hs₀ hs₁
  obtain ⟨hcont, hmem, hdiff⟩ := barrierOneProfile_props hs₀
  set C₁ : ℝ := (fracLaplacianConst1D s / (1 - s)) * ((2 * s + 1) * (2 * s + 2) * 2 ^ (2 * s + 3))
  set C₂ : ℝ := fracLaplacianConst1D s * (2 ^ (2 * s) / (2 * s))
  refine ⟨C₁ + C₂ + 1, by have := sub_pos.mpr hs₁; positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := by linarith
  have hbdd : ∀ y, |barrierOneProfile s y| ≤ (1 : ℝ) := fun y ↦
    abs_le.mpr ⟨by linarith [(hmem y).1], (hmem y).2⟩
  have hsplit := fracLaplacian1D_eq_inner_add_outer hs₀ hs₁ (r := z / 2) (by positivity)
    hcont.aestronglyMeasurable hbdd (hdiff z (by linarith))
  have hquad : ∀ h ∈ Metric.ball (0 : ℝ) (z / 2),
      |2 * barrierOneProfile s z - barrierOneProfile s (z + h) - barrierOneProfile s (z - h)| ≤
        2 * ((2 * s + 1) * (2 * s + 1 + 1) * 2 ^ (2 * s + 1 + 2) * ((1 : ℝ) + 0) *
          z ^ (-(2 * s + 2))) * h ^ 2 := fun h hh ↦ by
    have hh_lt : |h| < z / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have heq : ∀ y > 1, barrierOneProfile s y = twoTermTail s 1 1 0 y := fun y hy ↦ by
      simp [barrierOneProfile, twoTermTail, not_le.mpr hy]
    rw [heq z (by linarith), heq (z + h) (by linarith [(abs_lt.mp hh_lt).1]),
      heq (z - h) (by linarith [(abs_lt.mp hh_lt).2])]
    exact abs_secondDiff_twoTermTail_le hs₀ zero_lt_one zero_le_one le_rfl (by simp) hz hh
  have hinner : (fracLaplacianConst1D s / 2) * ∫ h in Metric.ball (0 : ℝ) (z / 2),
      (2 * barrierOneProfile s z - barrierOneProfile s (z + h) - barrierOneProfile s (z - h)) /
        |h| ^ (1 + 2 * s) ≤ C₁ * z ^ (-2 * s) := by
    have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (abs_integral_ball_secondDiff_le hs₀ hs₁ (by positivity) (by positivity) hquad))
      (by positivity : 0 ≤ fracLaplacianConst1D s / 2)
    have hpow : z ^ (-(2 * s + 2)) * (z / 2) ^ (2 - 2 * s) ≤ z ^ (-2 * s) := by
      have hr := Real.rpow_le_rpow (by positivity) (by linarith : z / 2 ≤ z)
        (by linarith : 0 ≤ 2 - 2 * s)
      refine (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hz_pos.le _)).trans ?_
      rw [← Real.rpow_add hz_pos, show -(2 * s + 2) + (2 - 2 * s) = -4 * s by ring]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine hmul.trans ((by dsimp only [C₁]; ring :
      (fracLaplacianConst1D s / 2) * ((2 * ((2 * s + 1) * (2 * s + 1 + 1) * 2 ^ (2 * s + 1 + 2) *
        ((1 : ℝ) + 0) * z ^ (-(2 * s + 2))) / (1 - s)) * (z / 2) ^ (2 - 2 * s)) =
      C₁ * (z ^ (-(2 * s + 2)) * (z / 2) ^ (2 - 2 * s))).le.trans
      (mul_le_mul_of_nonneg_left hpow (by have := sub_pos.mpr hs₁; positivity)))
  have hcompl_eq : (Metric.ball z (z / 2))ᶜ = Iic (z / 2) ∪ Ici (3 * z / 2) := by
    convert compl_ball_eq_Iic_union_Ici (x := z) (r := z / 2) using 2 <;> ring
  have hcompl_int : IntegrableOn (fun y : ℝ ↦
      (barrierOneProfile s z - barrierOneProfile s y) / |z - y| ^ (1 + 2 * s))
      (Iic (z / 2) ∪ Ici (3 * z / 2)) volume := by
    rw [← hcompl_eq]
    simpa [Module.finrank_self ℝ, Real.norm_eq_abs] using
      integrableOn_sub_div_norm_compl_ball (E := ℝ) hs₀ hcont.aestronglyMeasurable hbdd z
        (by positivity : 0 < z / 2)
  have hright_nonpos : ∫ y in Ici (3 * z / 2),
      (barrierOneProfile s z - barrierOneProfile s y) / |z - y| ^ (1 + 2 * s) ≤ 0 :=
    setIntegral_nonpos measurableSet_Ici fun y hy ↦ by
      have hy_ge : 3 * z / 2 ≤ y := mem_Ici.mp hy
      have hpow := Real.rpow_le_rpow_of_nonpos hz_pos (by linarith : z ≤ y)
        (by linarith : -2 * s ≤ 0)
      refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      simp only [barrierOneProfile, not_le.mpr (by linarith : 1 < z),
        not_le.mpr (by linarith : 1 < y), ↓reduceIte]; linarith
  have hleft_le : ∫ y in Iic (z / 2),
      (barrierOneProfile s z - barrierOneProfile s y) / |z - y| ^ (1 + 2 * s) ≤
        (2 ^ (2 * s) / (2 * s)) * z ^ (-2 * s) := by
    refine (setIntegral_mono_on (hcompl_int.mono_set subset_union_left)
      (integrableOn_Iic_sub_rpow hs₀ (by linarith : z / 2 < z)) measurableSet_Iic
      fun y hy ↦ ?_).trans_eq ?_
    · have hzy : 0 < z - y := by linarith [mem_Iic.mp hy]
      rw [abs_of_pos hzy, Real.rpow_neg hzy.le, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [(hmem z).2, (hmem y).1])
        (Real.rpow_nonneg hzy.le _)
    · rw [integral_Iic_sub_rpow hs₀ (by linarith : z / 2 < z), show z - z / 2 = z / 2 by ring,
        show (-2 * s : ℝ) = -(2 * s) by ring, rpow_div_two_neg hz_pos,
        show -(2 * s) = -2 * s by ring]; ring
  have hdisj : Disjoint (Iic (z / 2)) (Ici (3 * z / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]
  have houter : fracLaplacianConst1D s * ∫ y in (Metric.ball z (z / 2))ᶜ,
      (barrierOneProfile s z - barrierOneProfile s y) / |z - y| ^ (1 + 2 * s) ≤
        C₂ * z ^ (-2 * s) := by
    rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ici (hcompl_int.mono_set subset_union_left)
      (hcompl_int.mono_set subset_union_right)]
    have hsum : (∫ y in Iic (z / 2),
          (barrierOneProfile s z - barrierOneProfile s y) / |z - y| ^ (1 + 2 * s)) +
        (∫ y in Ici (3 * z / 2),
          (barrierOneProfile s z - barrierOneProfile s y) / |z - y| ^ (1 + 2 * s)) ≤
        (2 ^ (2 * s) / (2 * s)) * z ^ (-2 * s) := by linarith
    exact (mul_le_mul_of_nonneg_left hsum hc_pos.le).trans_eq (by dsimp only [C₂]; ring)
  rw [hsplit]; linarith [Real.rpow_pos_of_pos hz_pos (-2 * s)]

/-- **Pass 1 right-tail decay (`O(x ^ (-2 * s))`)**: for a classical solution `u` of
`(-Δ)^s u + W'(u) = 0` (`0 < s < 1`) with `0 ≤ u ≤ 1`, `u(+∞) = 1`, `W'(1) = 0`, and `W''(1) > 0`,
there exists `C₀ > 0` such that `1 - u x ≤ C₀ * x ^ (-2 * s)` for all `x ≥ 1`. -/
theorem exists_rpow_decay_right {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {W u : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_top : Tendsto u atTop (𝓝 1)) :
    ∃ C₀ > 0, ∀ x : ℝ, 1 ≤ x → 1 - u x ≤ C₀ * x ^ (-2 * s) := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu_diff x).continuousAt
  have hu_bdd : ∀ y, |u y| ≤ (1 : ℝ) := fun y ↦
    abs_le.mpr ⟨by linarith [(hu_range y).1], (hu_range y).2⟩
  obtain ⟨a₁, ha₁_def⟩ : ∃ a₁ : ℝ, a₁ = deriv (deriv W) 1 := ⟨_, rfl⟩
  have ha₁_pos : 0 < a₁ := ha₁_def ▸ hW1''
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hW_mono, hW_lin⟩ := exists_well_convex_params hW hW1 hW1''
    (ε := min (1 / 4) ((1 / 2 : ℝ) ^ (2 * s + 1))) (by positivity)
  rw [← ha₁_def] at hW_lin
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hu_top.eventually (Ici_mem_nhds (by linarith : 1 - δ₀ < 1)))
  obtain ⟨C_w, hC_w_pos, hC_w⟩ := barrierOneProfile_fracLaplacian1D_le hs₀ hs₁
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = max ((max R₀ 1) ^ (2 * s)) (2 * C_w / a₁ + 1) := ⟨_, rfl⟩
  have hβ_ge_R : (max R₀ 1) ^ (2 * s) ≤ β := hβ_def ▸ le_max_left _ _
  have hβ_ge_C : 2 * C_w / a₁ + 1 ≤ β := hβ_def ▸ le_max_right _ _
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_ge_C
  obtain ⟨R_star, hR_star_def⟩ : ∃ R_star : ℝ, R_star = β ^ (1 / (2 * s)) := ⟨_, rfl⟩
  have hR_star_pos : 0 < R_star := hR_star_def ▸ Real.rpow_pos_of_pos hβ_pos _
  have hR_star_pow : R_star ^ (2 * s) = β := by
    rw [hR_star_def, ← Real.rpow_mul hβ_pos.le, one_div_mul_cancel (by linarith : 2 * s ≠ 0),
      Real.rpow_one]
  have hR_star_ge : max R₀ 1 ≤ R_star := by
    have hp : 0 < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc max R₀ 1 = ((max R₀ 1) ^ (2 * s)) ^ (1 / (2 * s)) := by
          rw [← Real.rpow_mul hp.le, mul_one_div_cancel (by linarith : 2 * s ≠ 0), Real.rpow_one]
      _ ≤ R_star := hR_star_def ▸ Real.rpow_le_rpow (by positivity) hβ_ge_R (by positivity)
  obtain ⟨R₁, hR₁_def⟩ : ∃ R₁ : ℝ, R₁ = δ₀ ^ (-(1 / (2 * s))) * R_star := ⟨_, rfl⟩
  have hR₁_ge : 2 * R_star ≤ R₁ := by
    have hδ₀_le2 : δ₀ ≤ (1 / 2 : ℝ) ^ (2 * s) := (hδ₀_le.trans (min_le_right _ _)).trans
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
    have h2 : 2 ≤ δ₀ ^ (-(1 / (2 * s))) := by
      have hpow := Real.rpow_le_rpow_of_nonpos hδ₀_pos hδ₀_le2
        (neg_nonpos.mpr (by positivity : 0 ≤ 1 / (2 * s)))
      rw [← Real.rpow_mul (by norm_num),
        show (2 * s) * -(1 / (2 * s)) = -1 by field_simp [hs₀.ne'],
        Real.rpow_neg_one, one_div, inv_inv] at hpow
      exact hpow
    exact hR₁_def ▸ mul_le_mul_of_nonneg_right h2 hR_star_pos.le
  have hR₁_pos : 0 < R₁ := by linarith
  have hR₁_pow : R₁ ^ (-2 * s) = δ₀ * β⁻¹ := by
    rw [hR₁_def, Real.mul_rpow (Real.rpow_nonneg hδ₀_pos.le _) hR_star_pos.le,
      ← Real.rpow_mul hδ₀_pos.le, show -(1 / (2 * s)) * (-2 * s) = 1 by field_simp [hs₀.ne'],
      Real.rpow_one, show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg hR_star_pos.le,
      hR_star_pow]
  have hβδ : β * (δ₀ * β⁻¹) = δ₀ := by field_simp [hβ_pos.ne']
  obtain ⟨hb_cont, hb_mem, hb_diff⟩ := barrierOneProfile_props hs₀
  let v : ℝ → ℝ := fun y ↦ barrierOneProfile s (y / R_star)
  have hv_top : Tendsto v atTop (𝓝 1) := by
    have hp : Tendsto (barrierOneProfile s) atTop (𝓝 1) := by
      have h0 : Tendsto (fun z : ℝ ↦ 1 - z ^ (-(2 * s))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * s))
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
      simp [barrierOneProfile, not_le.mpr hz, show (-2 * s : ℝ) = -(2 * s) by ring]
    exact hp.comp (tendsto_id.atTop_div_const hR_star_pos)
  have hv_eq_of : ∀ {y : ℝ}, R_star < y → v y = 1 - β * y ^ (-2 * s) := fun {y} hy ↦ by
    dsimp only [v, barrierOneProfile]
    rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ((one_lt_div hR_star_pos).mpr hy) h).elim,
      Real.div_rpow (hR_star_pos.trans hy).le hR_star_pos.le,
      show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg hR_star_pos.le, hR_star_pow,
      div_eq_mul_inv, inv_inv]; ring
  have hv_le_u : ∀ y : ℝ, v y ≤ u y := barrier_lower_le hs₀ hs₁
    (hb_cont.comp (continuous_id.div_const R_star)) hu_cont
    (fun y ↦ abs_le.mpr ⟨by linarith [(hb_mem (y / R_star)).1], (hb_mem (y / R_star)).2⟩) hu_bdd
    hv_top hu_top (R_cut := R₁) (fun y hy ↦ by
      rcases le_or_gt y R_star with hy_le | hy_gt
      · simp [v, barrierOneProfile, (div_le_one hR_star_pos).mpr hy_le, (hu_range y).1]
      · have hm := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hR_star_pos.trans hy_gt) hy (by linarith : -2 * s ≤ 0))
          hβ_pos.le
        rw [hR₁_pow, hβδ] at hm; rw [hv_eq_of hy_gt]
        linarith [hR₀ y (le_trans (le_trans (le_max_left _ _) hR_star_ge) hy_gt.le)])
    (fun x hx ↦ (hb_diff (x / R_star) ((one_lt_div hR_star_pos).mpr (by linarith))).comp x
      (contDiffAt_id.div_const R_star))
    (fun x _ ↦ hu_diff x) (fun x hx hux ↦ by
      have hx_pos : 0 < x := by linarith
      have hfl_v : fracLaplacian1D s v x ≤ C_w * x ^ (-2 * s) := by
        have hmul := mul_le_mul_of_nonneg_left
          (hC_w (x / R_star) ((le_div_iff₀ hR_star_pos).mpr (by linarith)))
          (Real.rpow_nonneg hR_star_pos.le (-2 * s))
        refine ((fracLaplacian1D_rescale hR_star_pos (barrierOneProfile s) x).le.trans
          hmul).trans_eq ?_
        rw [Real.div_rpow hx_pos.le hR_star_pos.le]
        field_simp [(Real.rpow_pos_of_pos hR_star_pos (-2 * s)).ne']
      have hm := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR₁_pos hx.le (by linarith : -2 * s ≤ 0)) hβ_pos.le
      rw [hR₁_pow, hβδ] at hm
      have hw_vx : deriv W (v x) ≤ -(a₁ / 2) * (β * x ^ (-2 * s)) := by
        simpa [hv_eq_of (by linarith : R_star < x)] using
          hW_lin (β * x ^ (-2 * s)) ⟨by positivity, hm⟩
      have hcw_lt : C_w < (a₁ / 2) * β := by
        have hgt : 2 * C_w / a₁ < β := lt_of_lt_of_le (by linarith) hβ_ge_C
        rw [div_lt_iff₀ ha₁_pos] at hgt; linarith
      have hfl_lt : fracLaplacian1D s v x < -deriv W (v x) :=
        hfl_v.trans_lt ((mul_lt_mul_of_pos_right hcw_lt
          (Real.rpow_pos_of_pos hx_pos _)).trans_le (by linarith))
      have hw_lt := hW_mono (u x) (v x)
        (hR₀ x (le_trans (le_trans (le_max_left _ _) hR_star_ge) (by linarith))) hux
        (by linarith [(hb_mem (x / R_star)).2])
      linarith [hu_eq x])
  refine ⟨max β (R₁ ^ (2 * s)), lt_of_lt_of_le hβ_pos (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt x R₁ with hx_le | hx_gt
  · have h1 : 1 ≤ R₁ ^ (2 * s) * x ^ (-2 * s) := by
      rw [show (1 : ℝ) = R₁ ^ (2 * s) * R₁ ^ (-2 * s) by
        rw [← Real.rpow_add hR₁_pos, show 2 * s + -2 * s = 0 by ring, Real.rpow_zero]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith))
        (Real.rpow_nonneg hR₁_pos.le _)
    exact (by linarith [(hu_range x).1] : 1 - u x ≤ 1).trans (h1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)))
  · have hle := hv_le_u x; rw [hv_eq_of (by linarith)] at hle
    exact (by linarith : 1 - u x ≤ β * x ^ (-2 * s)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx_pos.le _))

/-- Reflection symmetry `W_r(t) = W(1 - t)` and `u_r(y) = 1 - u(-y)` preserves the fractional
Allen–Cahn equation and swaps the well curvatures at `0` and `1`. -/
theorem reflect_well_deriv_and_eq {s : ℝ} {W u : ℝ → ℝ} (hW : ContDiff ℝ 2 W)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0) :
    (∀ t : ℝ, deriv (fun z ↦ W (1 - z)) t = -deriv W (1 - t)) ∧
    deriv (deriv (fun z ↦ W (1 - z))) 0 = deriv (deriv W) 1 ∧
    deriv (deriv (fun z ↦ W (1 - z))) 1 = deriv (deriv W) 0 ∧
    (∀ y : ℝ, fracLaplacian1D s (fun z ↦ 1 - u (-z)) y +
      deriv (fun z ↦ W (1 - z)) (1 - u (-y)) = 0) := by
  have hW_diff : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hW2 : ContDiff ℝ ((1 : ℕ) + 1) W := hW
  have hW'_diff : Differentiable ℝ (deriv W) :=
    (contDiff_succ_iff_deriv.mp hW2).2.2.differentiable (by norm_num)
  have hW_r_d1 : ∀ t : ℝ, deriv (fun z ↦ W (1 - z)) t = -deriv W (1 - t) := fun t ↦
    ((hW_diff (1 - t)).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id' t).const_sub 1)).deriv.trans (by ring)
  have hW_r_d2 : ∀ t : ℝ, deriv (deriv (fun z ↦ W (1 - z))) t = deriv (deriv W) (1 - t) :=
    fun t ↦ by
      rw [show deriv (fun z ↦ W (1 - z)) = fun z : ℝ ↦ -deriv W (1 - z) from funext hW_r_d1]
      exact (((hW'_diff (1 - t)).hasDerivAt.comp t
        (by simpa using (hasDerivAt_id' t).const_sub 1)).neg.congr_deriv (by ring)).deriv
  refine ⟨hW_r_d1, by simpa using hW_r_d2 0, by simpa using hW_r_d2 1, fun y ↦ ?_⟩
  have hfl : fracLaplacian1D s (fun z ↦ 1 - u (-z)) y = -fracLaplacian1D s u (-y) := by
    rw [fracLaplacian1D_def, fracLaplacian1D_def, ← mul_neg]
    congr 1
    rw [← integral_neg_eq_self (fun h : ℝ ↦
      (2 * u (-y) - u (-y + h) - u (-y - h)) / |h| ^ (1 + 2 * s)), ← integral_neg]
    exact integral_congr_ae (.of_forall fun h ↦ by
      dsimp only
      rw [show -(y + h) = -y + -h by ring, show -(y - h) = -y - -h by ring, abs_neg]; ring)
  rw [hfl, hW_r_d1 (1 - u (-y)), sub_sub_cancel]; linarith [hu_eq (-y)]

/-- **Pass 1 left-tail decay (`O(|x| ^ (-2 * s))`)**: for a classical solution `u` of
`(-Δ)^s u + W'(u) = 0` (`0 < s < 1`) with `0 ≤ u ≤ 1`, `u(-∞) = 0`, `W'(0) = 0`, and `W''(0) > 0`,
there exists `C₀ > 0` such that `u x ≤ C₀ * |x| ^ (-2 * s)` for all `x ≤ -1`. -/
theorem exists_rpow_decay_left {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) {W u : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hW0 : deriv W 0 = 0) (hW0'' : 0 < deriv (deriv W) 0)
    (hu_range : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hu_diff : ∀ x, ContDiffAt ℝ 2 u x)
    (hu_eq : ∀ x, fracLaplacian1D s u x + deriv W (u x) = 0)
    (hu_bot : Tendsto u atBot (𝓝 0)) :
    ∃ C₀ > 0, ∀ x : ℝ, x ≤ -1 → u x ≤ C₀ * |x| ^ (-2 * s) := by
  obtain ⟨hW_r_d1, _, hW_r_d2_1, hu_r_eq⟩ := reflect_well_deriv_and_eq hW hu_eq
  have hW_r : ContDiff ℝ 2 (fun t ↦ W (1 - t)) := hW.comp (contDiff_const.sub contDiff_id)
  have hW_r1 : deriv (fun t ↦ W (1 - t)) 1 = 0 := by rw [hW_r_d1, sub_self, hW0, neg_zero]
  have hW_r1'' : 0 < deriv (deriv (fun t ↦ W (1 - t))) 1 := hW_r_d2_1.symm ▸ hW0''
  have hu_r_range : ∀ y, 0 ≤ 1 - u (-y) ∧ 1 - u (-y) ≤ 1 := fun y ↦
    ⟨by linarith [(hu_range (-y)).2], by linarith [(hu_range (-y)).1]⟩
  have hu_r_diff : ∀ y, ContDiffAt ℝ 2 (fun z ↦ 1 - u (-z)) y := fun y ↦
    contDiffAt_const.sub ((hu_diff (-y)).comp y contDiffAt_id.neg)
  have hu_r_top : Tendsto (fun y ↦ 1 - u (-y)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hu_bot.comp tendsto_neg_atTop_atBot)
  obtain ⟨C₀, hC₀_pos, hdecay⟩ := exists_rpow_decay_right hs₀ hs₁ hW_r hW_r1 hW_r1''
    hu_r_range hu_r_diff hu_r_eq hu_r_top
  refine ⟨C₀, hC₀_pos, fun x hx ↦ ?_⟩
  have h2 := hdecay (-x) (by linarith)
  rw [neg_neg, sub_sub_cancel, ← abs_of_pos (by linarith : 0 < -x), abs_neg] at h2
  exact h2

end BarrierPass1

section BarrierPass2

private lemma fracLaplacian1D_const_sub (s c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    fracLaplacian1D s (fun y ↦ c - w y) x = -fracLaplacian1D s w x := by
  rw [fracLaplacian1D_def, fracLaplacian1D_def, ← mul_neg]
  congr 1; rw [← integral_neg]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

/-- Upper-barrier comparison principle on `(R_cut, ∞)`: if `u ≤ v` on `(-∞, R_cut]`,
`v, u → 1` at `+∞`, and `(-Δ)^s u < (-Δ)^s v` whenever `x > R_cut` and `v x < u x`,
then `u ≤ v` everywhere on `ℝ`. -/
theorem barrier_upper_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v u : ℝ → ℝ} (hv_cont : Continuous v) (hu_cont : Continuous u)
    {M₁ M₂ : ℝ} (hv_bdd : ∀ y, |v y| ≤ M₁) (hu_bdd : ∀ y, |u y| ≤ M₂)
    (hv_top : Tendsto v atTop (𝓝 1)) (hu_top : Tendsto u atTop (𝓝 1))
    {R_cut : ℝ} (h_le : ∀ y ≤ R_cut, u y ≤ v y)
    (hv_diff : ∀ x > R_cut, ContDiffAt ℝ 2 v x) (hu_diff : ∀ x > R_cut, ContDiffAt ℝ 2 u x)
    (h_strict : ∀ x > R_cut, v x < u x → fracLaplacian1D s u x < fracLaplacian1D s v x) :
    ∀ y : ℝ, u y ≤ v y := fun y ↦ by
  have hv2 : Tendsto (fun z : ℝ ↦ (2 : ℝ) - v z) atTop (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ ↦ (2 : ℝ) - v z) atTop (𝓝 ((2 : ℝ) - 1)) :=
      tendsto_const_nhds.sub hv_top
    simpa [show (2 : ℝ) - 1 = 1 by ring] using h1
  have hu2 : Tendsto (fun z : ℝ ↦ (2 : ℝ) - u z) atTop (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ ↦ (2 : ℝ) - u z) atTop (𝓝 ((2 : ℝ) - 1)) :=
      tendsto_const_nhds.sub hu_top
    simpa [show (2 : ℝ) - 1 = 1 by ring] using h1
  have h := barrier_lower_le hs₀ hs₁ (v := fun z ↦ 2 - v z) (u := fun z ↦ 2 - u z)
    (continuous_const.sub hv_cont) (continuous_const.sub hu_cont) (M₁ := 2 + M₁) (M₂ := 2 + M₂)
    (fun z ↦ abs_le.mpr
      ⟨by linarith [(abs_le.mp (hv_bdd z)).2], by linarith [(abs_le.mp (hv_bdd z)).1]⟩)
    (fun z ↦ abs_le.mpr
      ⟨by linarith [(abs_le.mp (hu_bdd z)).2], by linarith [(abs_le.mp (hu_bdd z)).1]⟩)
    hv2 hu2 (R_cut := R_cut) (fun z hz ↦ by linarith [h_le z hz])
    (fun x hx ↦ contDiffAt_const.sub (hv_diff x hx))
    (fun x hx ↦ contDiffAt_const.sub (hu_diff x hx))
    (fun x hx hlt ↦ by
      rw [fracLaplacian1D_const_sub, fracLaplacian1D_const_sub]
      linarith [h_strict x hx (by linarith)]) y
  linarith

/-- Local strict monotonicity and quadratic Taylor bound for `W'` around `1` when `W ∈ C^3`,
`W'(1) = 0`, and `W''(1) > 0`. -/
theorem exists_well_taylor_params {W : ℝ → ℝ} (hW : ContDiff ℝ 3 W)
    (hW1 : deriv W 1 = 0) (hW1'' : 0 < deriv (deriv W) 1) :
    ∃ δ₀ K_W : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 ≤ K_W ∧
      (∀ y z, 1 - δ₀ ≤ y → y < z → z ≤ 1 + δ₀ → deriv W y < deriv W z) ∧
      (∀ t ∈ Icc (0 : ℝ) δ₀, |deriv W (1 - t) + deriv (deriv W) 1 * t| ≤ K_W * t ^ 2) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, hW_mono, _⟩ :=
    exists_well_convex_params (hW.of_le (by norm_num)) hW1 hW1'' (ε := 1 / 4) (by norm_num)
  have hW3 : ContDiff ℝ ((2 : ℕ) + 1) W := hW
  have hW'_cd : ContDiff ℝ ((1 : ℕ) + 1) (deriv W) := (contDiff_succ_iff_deriv.mp hW3).2.2
  have hW''_cd : ContDiff ℝ ((0 : ℕ) + 1) (deriv (deriv W)) :=
    (contDiff_succ_iff_deriv.mp hW'_cd).2.2
  have hW'''_cont : Continuous (deriv (deriv (deriv W))) :=
    contDiff_zero.mp (contDiff_succ_iff_deriv.mp hW''_cd).2.2
  have hW'_diff := hW'_cd.differentiable (by norm_num)
  have hW''_diff := hW''_cd.differentiable (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (1 - δ₀) 1) hW'''_cont.continuousOn
  set K_W : ℝ := max M 0
  refine ⟨δ₀, K_W, hδ₀_pos, hδ₀_le, le_max_right _ _, hW_mono, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hW1]
  · let φ : ℝ → ℝ := fun r ↦ deriv W (1 - r) + deriv (deriv W) 1 * r
    let φ' : ℝ → ℝ := fun r ↦ -deriv (deriv W) (1 - r) + deriv (deriv W) 1
    let φ'' : ℝ → ℝ := fun r ↦ deriv (deriv (deriv W)) (1 - r)
    have hdφ : ∀ r : ℝ, HasDerivAt φ (φ' r) r := fun r ↦
      (((hW'_diff (1 - r)).hasDerivAt.comp r
        (by simpa using (hasDerivAt_id' r).const_sub 1)).add
        ((hasDerivAt_id' r).const_mul (deriv (deriv W) 1))).congr_deriv (by dsimp only [φ']; ring)
    have hdφ' : ∀ r : ℝ, HasDerivAt φ' (φ'' r) r := fun r ↦
      ((((hW''_diff (1 - r)).hasDerivAt.comp r
        (by simpa using (hasDerivAt_id' r).const_sub 1)).neg).add_const
        (deriv (deriv W) 1)).congr_deriv (by dsimp only [φ'']; ring)
    obtain ⟨c₁, hc₁, heq₁⟩ := exists_hasDerivAt_eq_slope φ φ' ht_pos
      (fun r _ ↦ (hdφ r).continuousAt.continuousWithinAt) (fun r _ ↦ hdφ r)
    obtain ⟨c₂, hc₂, heq₂⟩ := exists_hasDerivAt_eq_slope φ' φ'' hc₁.1
      (fun r _ ↦ (hdφ' r).continuousAt.continuousWithinAt) (fun r _ ↦ hdφ' r)
    rw [show φ 0 = 0 by simp [φ, hW1], sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at heq₁
    rw [show φ' 0 = 0 by simp [φ'], sub_zero, sub_zero, eq_div_iff hc₁.1.ne'] at heq₂
    have hbd₂ : |φ'' c₂| ≤ K_W := (Real.norm_eq_abs _ ▸ hM (1 - c₂)
      ⟨by linarith [hc₂.2, hc₁.2, ht.2], by linarith [hc₂.1]⟩).trans (le_max_left _ _)
    calc |φ t| = |φ'' c₂ * c₁ * t| := by rw [← heq₁, ← heq₂]
      _ = |φ'' c₂| * (c₁ * t) := by rw [mul_assoc, abs_mul, abs_of_pos (mul_pos hc₁.1 ht_pos)]
      _ ≤ K_W * (t * t) := mul_le_mul hbd₂ (mul_le_mul_of_nonneg_right hc₁.2.le ht_pos.le)
          (mul_nonneg hc₁.1.le ht_pos.le) (le_max_right _ _)
      _ = K_W * t ^ 2 := by ring

/-- Bound on `∫ y in Ioc a b, y ^ (-q)` for `q < 1` and `1 ≤ a ≤ b`. -/
theorem integral_Ioc_rpow_neg_le {q a b : ℝ} (hq_lt : q < 1) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ y in Ioc a b, y ^ (-q) ≤ b ^ (1 - q) / (1 - q) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  rw [← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl (by linarith : -1 < -q)), show -q + 1 = 1 - q by ring]
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg ha_pos.le (1 - q)]) h1q.le

/-- Integrability of `y ^ (-q)` on `Ioc a b` for `0 < a`. -/
theorem integrableOn_Ioc_rpow_neg {q a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ ↦ y ^ (-q)) (Ioc a b) volume := by
  have hc : ContinuousOn (fun y : ℝ ↦ y ^ (-q)) (Icc a b) :=
    continuousOn_id.rpow_const fun y hy ↦ Or.inl (lt_of_lt_of_le ha hy.1).ne'
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- `C^2` regularity of `twoTermTail` on `(0, ∞)`. -/
theorem twoTermTail_contDiffAt {s θ α β x : ℝ} (hx_pos : 0 < x) :
    ContDiffAt ℝ 2 (twoTermTail s θ α β) x := by
  have hfn : twoTermTail s θ α β = fun y ↦ 1 - α * y ^ (-2 * s) - β * y ^ (-(2 * s + θ)) :=
    funext (twoTermTail_apply s θ α β)
  rw [hfn]
  exact (contDiffAt_const.sub (contDiffAt_const.mul
    (contDiffAt_id.rpow_const_of_ne hx_pos.ne'))).sub
    (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hx_pos.ne'))

end BarrierPass2

end Papers.arxiv_2205_04084
