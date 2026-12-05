module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ernö Csetnek, Mikhail A.
   Karapetyants, "A fast continuous time approach for non-smooth convex optimization with time
   scaling and Tikhonov regularization", arXiv:2207.12023, https://arxiv.org/abs/2207.12023.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12023.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2207_12023.EnergyQLyapunov
import Papers.arxiv_2207_12023.MoreauTikhonov
import Papers.arxiv_2207_12023.StrongConvergenceEnergy
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 4 Main Strong Convergence Theorems for `arxiv-2207.12023`

Main strong-convergence theorems from Section 4 (, ,
and ) of Csetnek–Karapetyants (`arXiv:2207.12023`), establishing convergence
`x(t) → x^*` (or `liminf ‖x(t) - x^*‖ = 0` for oscillating trajectories) to the minimal-norm
minimizer `x^* = minNormMinimizer hconv hlsc hne` both for `α > 3` and for the critical damping
case `α = 3` with constant time scaling `b(t) ≡ bVal`.

## Main declarations

* `Papers.arxiv_2207_12023.tendsto_zero_of_antitoneOn_integrableOn_div`: vanishing `ε(t) → 0`
  for nonnegative antitone `ε` with `ε(t) / t ∈ L^1([t₀, ∞))`.
* `Papers.arxiv_2207_12023.strongConv_gt_three`: Theorem `Str_conv` (`α > 3`).
* `Papers.arxiv_2207_12023.strongConv_aux_alpha_eq_three`: Theorem `Str_conv_aux_th_0` (`α = 3`
  auxiliary proximal convergence).
* `Papers.arxiv_2207_12023.strongConv_alpha_eq_three`: Theorem `Str_conv_1` (`α = 3`).

## Source correspondence

* `arXiv:2207.12023`, Section 4:
  *  (lines 699–942): `strongConv_gt_three`.
  *  (lines 962–1046): `strongConv_aux_alpha_eq_three`.
  *  (lines 1049–1070): `strongConv_alpha_eq_three`.

## Formalization Notes

* Section 1 states `α, β, t₀ > 0`, whereas all Section 4 theorems hold verbatim for `0 ≤ β`.
* Theorems `Str_conv` and `Str_conv_1` invoke the auxiliary proximal theorems without explicitly
  listing `condTbt`: for `β = 0`, `condA9` is vacuous in `a` so `a' = max a 3` gives
  `b(t₀) ≥ 1/2 > 1/a'`; for `β > 0`, boundedness of `λ` and `condA3` (or `condA3_3`) force
  `b > 1` on a tail (or on `[t₀, ∞)` for constant `bVal`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2207_12023

section SharedTailHelpers

private lemma tendsto_rpow_condA5_tail {t₀ T α β : ℝ} {eps : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hT : t₀ ≤ T) (hβ : 0 ≤ β)
    (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA5 : condA5 t₀ α β eps) :
    Tendsto
      (fun t ↦ (β / (t ^ (α / 3 + 1) * eps t)) * ∫ s in T..t, s ^ (α / 3 + 1) * eps s ^ 2)
      atTop (𝓝 0) := by
  have heps_cont := monotoneOn_continuousOn_of_differentiableWithinAt heps_diff
  have hint_cont : ContinuousOn (fun s ↦ s ^ (α / 3 + 1) * eps s ^ 2) (Ici t₀) :=
    (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (ht₀.trans_le hs).ne').mul
      (heps_cont.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (condA5_iff.mp hA5) ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with t ht
    have ht_pos : 0 < t := ht₀.trans_le (hT.trans ht)
    have hcoeff_nn : 0 ≤ β / (t ^ (α / 3 + 1) * eps t) :=
      div_nonneg hβ (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (heps_pos t (hT.trans ht)).le)
    have hint_nn : 0 ≤ ∫ s in T..t, s ^ (α / 3 + 1) * eps s ^ 2 :=
      intervalIntegral.integral_nonneg ht fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (ht₀.trans_le (hT.trans hs.1)).le _) (sq_nonneg _)
    exact mul_nonneg hcoeff_nn hint_nn
  · filter_upwards [eventually_ge_atTop T] with t ht
    have ht_pos : 0 < t := ht₀.trans_le (hT.trans ht)
    have hcoeff_nn : 0 ≤ β / (t ^ (α / 3 + 1) * eps t) :=
      div_nonneg hβ (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (heps_pos t (hT.trans ht)).le)
    have hI₁ := intervalIntegrable_of_continuousOn hint_cont le_rfl hT
    have hI₂ := intervalIntegrable_of_continuousOn hint_cont hT ht
    have hadd := intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂
    have hhead_nn : 0 ≤ ∫ s in t₀..T, s ^ (α / 3 + 1) * eps s ^ 2 :=
      intervalIntegral.integral_nonneg hT fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (ht₀.trans_le hs.1).le _) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn

/-- If `ε ≥ 0` is antitone on `[t₀, ∞)` (`t₀ > 0`) and `t ↦ ε(t) / t` is integrable on `[t₀, ∞)`,
then `ε(t) → 0` as `t → +∞`. -/
theorem tendsto_zero_of_antitoneOn_integrableOn_div {t₀ : ℝ} {eps : ℝ → ℝ}
    (ht₀ : 0 < t₀) (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t)
    (heps_anti : AntitoneOn eps (Ici t₀))
    (hInt : IntegrableOn (fun t ↦ eps t / t) (Ici t₀)) :
    Tendsto eps atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hsmall : ∃ T ≥ t₀, eps T < δ := by
    by_contra hnot
    push Not at hnot
    have hT₁ : 0 < max t₀ 1 := lt_of_lt_of_le ht₀ (le_max_left _ _)
    have hsub : Ioi (max t₀ 1) ⊆ Ici t₀ := fun t ht ↦ (le_max_left t₀ 1).trans ht.le
    refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := max t₀ 1) (s := -1) (le_refl _) ?_
    refine ((hInt.mono_set hsub).const_mul (1 / δ)).mono'
      ((ContinuousOn.rpow_const continuousOn_id
        fun t ht ↦ Or.inl (hT₁.trans ht).ne').aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht_ge : t₀ ≤ t := hsub ht
    have ht_pos : 0 < t := hT₁.trans ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), Real.rpow_neg_one, ← one_div]
    calc 1 / t = (1 / δ) * (δ / t) := by field_simp
      _ ≤ (1 / δ) * (eps t / t) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hnot t ht_ge) ht_pos.le) (one_div_nonneg.mpr hδ.le)
  obtain ⟨T, hT_ge, hT_lt⟩ := hsmall
  refine ⟨T, fun t ht ↦ ?_⟩
  have heps_t_nn := heps_nonneg t (hT_ge.trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg heps_t_nn]
  exact (heps_anti hT_ge (hT_ge.trans ht) ht).trans_lt hT_lt

end SharedTailHelpers

section StrongConvGtThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Main strong convergence Theorem `Str_conv` (Section 4, lines 699–942) for `α > 3`:
under bounded `λ`, `b(t₀) ≥ 1 / 2 + β / t₀`, `\eqref{A_6_0}`, `\eqref{A_9}`,
`\eqref{integrability_T_0}`, `\eqref{A_10}`, `\eqref{A_2}`, `\eqref{A_3}`, `\eqref{A_5}`, and
`ε(t) → 0`, if `x` stays inside or outside `closedBall 0 ‖x^*‖` on a tail then `x(t) → x^*`
strongly; otherwise `liminf_{t → +∞} ‖x(t) - x^*‖ = 0`. -/
theorem strongConv_gt_three {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ α β a : ℝ} {lam b eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 ≤ β) (ha : 1 ≤ a)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hlam_bdd : ∃ Λ : ℝ, ∀ t ≥ t₀, lam t ≤ Λ)
    (hb_half : 1 / 2 + β / t₀ ≤ b t₀) (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (heps_lim : Tendsto eps atTop (𝓝 0))
    (hA6₀ : condA6_0 t₀ α β b) (hA9 : condA9 t₀ β a eps) (hIntT0 : condIntT0 t₀ b eps)
    (hA10 : condA10 t₀ α β b) (hA2 : condA2 t₀ α β eps)
    (hA3 : condA3 t₀ α β lam b) (hA5 : condA5 t₀ α β eps)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let xStar := minNormMinimizer hconv hlsc hne
    ((∃ T ≥ t₀, (∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖) ∨ (∀ t ≥ T, ‖x t‖ ≤ ‖xStar‖)) →
      Tendsto x atTop (𝓝 xStar)) ∧
      Filter.liminf (fun t ↦ ‖x t - xStar‖) atTop = 0 := by
  intro xStar
  set Chat : ℝ := (2 * α * (α - 3) + 6 * α * β) / 9
  have hChat_pos : 0 < Chat := by dsimp only [Chat]; nlinarith
  have ht2_eps : ∀ t ≥ t₀, Chat ≤ t ^ 2 * eps t := fun t ht ↦ by
    have h1 := condA2_iff.mp hA2 t ht
    dsimp only [Chat]; linarith
  have heps_pos : ∀ t ≥ t₀, 0 < eps t := fun t ht ↦ by
    have h1 := hChat_pos.trans_le (ht2_eps t ht)
    exact pos_of_mul_pos_right h1 (sq_nonneg t)
  have hden_lim : Tendsto (fun t ↦ t ^ (α / 3 + 1) * eps t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop t₀).mono fun t ht ↦ ?_)
      ((tendsto_rpow_atTop (by linarith : 0 < α / 3 - 1)).const_mul_atTop hChat_pos)
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hpow : t ^ (α / 3 + 1) = t ^ 2 * t ^ (α / 3 - 1) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; ring_nf
    dsimp only
    rw [hpow, show t ^ 2 * t ^ (α / 3 - 1) * eps t = (t ^ 2 * eps t) * t ^ (α / 3 - 1) by ring]
    exact mul_le_mul_of_nonneg_right (ht2_eps t ht) (Real.rpow_nonneg ht_pos.le _)
  obtain ⟨T, hT, a', ha', hTbt_T, hA9_T⟩ := exists_tail_condTbt_of_condA3 ht₀ hα hβ ha hlam_mono
    hlam_diff hlam_bdd hb_mono hb_half heps_diff hA9 hA3
  have hsub : Ici T ⊆ Ici t₀ := Ici_subset_Ici.mpr hT
  have hA6₀_T : condA6_0 T α β b := fun t ht ↦ by
    rw [derivWithin_Ici_eq_of_le hT ht hb_diff]
    exact condA6_0_iff.mp hA6₀ t (hT.trans ht)
  obtain ⟨_, hprox, hval⟩ := strongConv_aux_gt_three hΦ hconv hlsc hne (ht₀.trans_le hT) hα hβ ha'
    (fun t ht ↦ hlam_pos t (hT.trans ht)) (hlam_mono.mono hsub)
    (fun t ht ↦ (hlam_diff t (hT.trans ht)).mono hsub)
    (let ⟨Λ, hΛ⟩ := hlam_bdd; ⟨Λ, fun t ht ↦ hΛ t (hT.trans ht)⟩)
    (hb_mono.mono hsub) (fun t ht ↦ (hb_diff t (hT.trans ht)).mono hsub)
    (fun t ht ↦ heps_nonneg t (hT.trans ht)) (heps_anti.mono hsub)
    (fun t ht ↦ (heps_diff t (hT.trans ht)).mono hsub)
    hA6₀_T hA9_T hTbt_T ((condIntT0_iff.mp hIntT0).mono_set hsub)
    (isStrongGlobalSolution_mono_start hT hsol)
  obtain ⟨_, _, _, hderiv_x, _, _, _, _, _, _, _, _, _⟩ :=
    isStrongGlobalSolution_derivWithin hsol
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hderiv_x t ht).continuousWithinAt
  refine strongConv_of_prox_and_caseI hΦ hconv hlsc hne hlam_pos hx_cont hprox hval
    fun T' hT' hx_ge ↦ ?_
  exact strongConv_caseI_of_energyPQ hΦ hconv hlsc hne ht₀ hT' hα.le hβ ha hlam_pos hlam_mono
    hlam_diff hlam_bdd hb_half hb_mono hb_diff heps_pos heps_anti heps_diff heps_lim hA9 hA10
    (fun t ht ↦ condA2_iff.mp hA2 t (hT'.trans ht))
    (fun t ht ↦ condA3_iff.mp hA3 t (hT'.trans ht))
    (tendsto_rpow_condA5_tail ht₀ hT' hβ heps_pos heps_diff hA5) hden_lim hsol hx_ge

end StrongConvGtThree

section StrongConvAlphaEqThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Auxiliary Theorem `Str_conv_aux_th_0` (Section 4.1, lines 962–1046) for `α = 3` and constant
time scaling `b(t) ≡ bVal > 0`: under bounded `λ`, `\eqref{A_9}`, `\eqref{tbt}`, and
`ε(t) / t ∈ L^1([t₀, ∞))`, we have `Φ_{λ(t)}(x(t)) - Φ^* → 0`,
`‖prox_{λ(t)Φ}(x(t)) - x(t)‖ → 0`, and `Φ(prox_{λ(t)Φ}(x(t))) - Φ^* → 0`. -/
theorem strongConv_aux_alpha_eq_three {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ β a bVal : ℝ} {lam eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hβ : 0 ≤ β) (ha : 1 ≤ a) (hbVal : 0 < bVal)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hlam_bdd : ∃ Λ : ℝ, ∀ t ≥ t₀, lam t ≤ Λ)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA9 : condA9 t₀ β a eps) (hTbt : condTbt t₀ β a (fun _ ↦ bVal))
    (hIntT0 : IntegrableOn (fun t ↦ eps t / t) (Ici t₀))
    (hsol : IsStrongGlobalSolution Φ t₀ 3 β lam (fun _ ↦ bVal) eps x₀ dx₀ x) :
    Tendsto (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal - optimalValue Φ)
        atTop (𝓝 0) := by
  set xStar := minNormMinimizer hconv hlsc hne
  set dx := derivWithin x (Ici t₀)
  have hxStar_mem := minNormMinimizer_mem_argminSet hconv hlsc hne
  obtain ⟨Λ, hlam_le⟩ := hlam_bdd
  have hΛ_pos : 0 < max Λ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set T₁ : ℝ := max t₀ (β / (bVal - 1 / a))
  set T : ℝ := max T₁ (2 * β / bVal)
  have hT_T₁ : T₁ ≤ T := le_max_left _ _
  have hT_ge : t₀ ≤ T := (le_max_left _ _).trans hT_T₁
  have hT_pos : 0 < T := ht₀.trans_le hT_ge
  have hb_sub : ∀ s ≥ T, 2 * β ≤ bVal * s ∧ (bVal / 2) * s ≤ bVal * s - β ∧ 0 < bVal * s - β := by
    intro s hs
    have h1 : 2 * β / bVal ≤ s := (le_max_right _ _).trans hs
    have h2β : 2 * β ≤ bVal * s := by
      have := (div_le_iff₀ hbVal).mp h1
      linarith
    have hs_pos : 0 < s := hT_pos.trans_le hs
    exact ⟨h2β, by linarith, by linarith [mul_pos (half_pos hbVal) hs_pos]⟩
  obtain ⟨hac, _, hpost⟩ := energyQ_ac_and_ae_deriv_le (α := 3) (q := 2) hΦ hconv hlsc ht₀ hβ ha
    hxStar_mem hlam_pos hlam_mono hlam_diff monotoneOn_const
    (fun _ _ ↦ differentiableWithinAt_const bVal) heps_anti heps_diff hsol
  have hbdd_parts := (energyQ_bddBelow_on (α := 3) (q := 2) (xStar := xStar) (x := x) (dx := dx)
    hΦ hconv hlsc hne ht₀ hβ (by norm_num) (by norm_num) hlam_pos monotoneOn_const
    heps_nonneg hTbt).1
  have heps_cont := monotoneOn_continuousOn_of_differentiableWithinAt heps_diff
  set E₂ := energyQ Φ 3 β 2 (optimalValue Φ) lam (fun _ ↦ bVal) eps xStar x dx
  have hae_E2 : ∀ᵐ s ∂volume.restrict (Ici T),
      deriv E₂ s ≤
        β * (TauCeti.moreauEnvelope Φ (lam s).toNNReal (x s) - optimalValue Φ) +
          s * eps s * ‖xStar‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hT_ge)
      (hpost zero_le_two hTbt.1), ae_restrict_mem measurableSet_Ici] with s hs_post hs
    have hs_T₁ : T₁ ≤ s := hT_T₁.trans hs
    have hs_ge : t₀ ≤ s := hT_ge.trans hs
    have hs_pos : 0 < s := ht₀.trans_le hs_ge
    have hdb : derivWithin (fun _ : ℝ ↦ bVal) (Ici t₀) s = 0 :=
      (hasDerivWithinAt_const s (Ici t₀) bVal).derivWithin (uniqueDiffOn_Ici t₀ s hs_ge)
    have hp3 := mul_nonneg (energyQ_coeff_nonneg_of_condTbt (α := 3) (q := 2) ht₀ hβ
      (by norm_num) hlam_mono monotoneOn_const hTbt s hs_T₁).2
      (sq_nonneg ‖moreauGrad Φ (lam s) (x s)‖)
    have hp4 := mul_nonpos_of_nonpos_of_nonneg
      (eps_deriv_coeff_nonpos hA9 heps_nonneg le_rfl hs_pos hs_ge) (sq_nonneg ‖x s‖)
    have hp5 : 0 ≤ (2 : ℝ) * s * (eps s / 2) * ‖x s - xStar‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hs_pos.le)
        (by linarith [heps_nonneg s hs_ge])) (sq_nonneg _)
    dsimp only [E₂] at hs_post ⊢
    have h1 : ((2 : ℝ) - 2) * s * bVal + s ^ 2 * derivWithin (fun _ : ℝ ↦ bVal) (Ici t₀) s -
        β * (2 - 3) = β := by rw [hdb]; ring
    have h2 : ((2 : ℝ) + 1 - 3) * s * ‖derivWithin x (Ici t₀) s‖ ^ 2 = 0 := by ring
    rw [h1, h2] at hs_post
    linarith
  set f : ℝ → ℝ := fun s ↦ s / (bVal * s - β)
  have hf_deriv : ∀ s ≥ T, HasDerivAt f (-β / (bVal * s - β) ^ 2) s := fun s hs ↦ by
    have hden : HasDerivAt (fun r : ℝ ↦ bVal * r - β) bVal s := by
      simpa only [mul_one, sub_zero] using
        ((hasDerivAt_id' s).const_mul bVal).fun_sub (hasDerivAt_const s β)
    refine ((hasDerivAt_id' s).div hden (hb_sub s hs).2.2.ne').congr_deriv ?_
    have hne0 : bVal * s - β ≠ 0 := (hb_sub s hs).2.2.ne'
    field_simp; ring
  have hE2_int : ∀ t ≥ T,
      f t * E₂ t ≤ f T * E₂ T + ‖xStar‖ ^ 2 * ∫ s in T..t, (s ^ 2 / (bVal * s - β)) * eps s := by
    intro t ht
    have hT_sub : uIcc T t ⊆ Ici T := uIcc_of_le ht ▸ fun _ hs ↦ hs.1
    have hf_cont : ContinuousOn f (uIcc T t) :=
      fun s hs ↦ (hf_deriv s (hT_sub hs)).continuousAt.continuousWithinAt
    have hf'_cont : ContinuousOn (fun s ↦ -β / (bVal * s - β) ^ 2) (uIcc T t) :=
      continuousOn_const.div ((continuousOn_const.mul continuousOn_id |>.sub continuousOn_const).pow
        2) fun s hs ↦ pow_ne_zero 2 (hb_sub s (hT_sub hs)).2.2.ne'
    have hf_ac : AbsolutelyContinuousOnInterval f T t :=
      ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hf_cont
        countable_empty
        (fun s hs ↦ hf_deriv s (hT_sub (uIcc_of_le ht ▸ Ioo_subset_Icc_self (by
          simpa only [min_eq_left ht, max_eq_right ht, sdiff_empty] using hs))))
        hf'_cont.intervalIntegrable
    have hE2_ac := hac T t hT_ge ht
    have hibp := hf_ac.integral_deriv_mul_eq_sub hE2_ac
    have hderiv_fE2_int : IntervalIntegrable (fun s ↦ deriv f s * E₂ s) volume T t := by
      have heq_on : Set.EqOn ((fun s ↦ -β / (bVal * s - β) ^ 2) * E₂)
          (fun s ↦ deriv f s * E₂ s) (uIoc T t) := fun s hs ↦ by
        dsimp only [Pi.mul_apply]
        rw [(hf_deriv s (hT_sub (uIoc_subset_uIcc hs))).deriv]
      exact (hf'_cont.mul hE2_ac.continuousOn).intervalIntegrable.congr heq_on
    have hf_dE2_int : IntervalIntegrable (fun s ↦ f s * deriv E₂ s) volume T t :=
      hE2_ac.intervalIntegrable_deriv.continuousOn_mul hf_cont
    have hrhs_cont : ContinuousOn (fun s ↦ (s ^ 2 / (bVal * s - β)) * eps s * ‖xStar‖ ^ 2)
        (uIcc T t) :=
      (((continuousOn_id.pow 2).div
        (continuousOn_const.mul continuousOn_id |>.sub continuousOn_const)
        fun s hs ↦ (hb_sub s (hT_sub hs)).2.2.ne').mul
        (heps_cont.mono (uIcc_of_le ht ▸ fun _ hs ↦ hT_ge.trans hs.1))).mul continuousOn_const
    have hae_T : ∀ᵐ s ∂volume.restrict (Icc T t),
        deriv f s * E₂ s + f s * deriv E₂ s ≤
          (s ^ 2 / (bVal * s - β)) * eps s * ‖xStar‖ ^ 2 := by
      have hsub_Icc : Icc T t ⊆ Ici T := fun _ hs ↦ hs.1
      have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub_Icc hae_E2
      filter_upwards [hae_sub, ae_restrict_mem measurableSet_Icc] with s hs_ae hs_mem
      have hs_T : T ≤ s := hs_mem.1
      have hs_ge : t₀ ≤ s := hT_ge.trans hs_T
      have hden_pos : 0 < bVal * s - β := (hb_sub s hs_T).2.2
      have hf_nn : 0 ≤ f s := div_nonneg (hT_pos.trans_le hs_T).le hden_pos.le
      have hpart := (hbdd_parts s hs_ge).2.1
      rw [show (2 : ℝ) + 2 - 3 = 1 by ring, mul_one,
        show s ^ 2 * bVal - β * s = s * (bVal * s - β) by ring] at hpart
      have hterm1 : f s * (β * (TauCeti.moreauEnvelope Φ (lam s).toNNReal (x s) -
          optimalValue Φ)) ≤ (β / (bVal * s - β) ^ 2) * E₂ s := by
        have hmul := mul_le_mul_of_nonneg_left hpart (div_nonneg hβ (sq_nonneg (bVal * s - β)))
        have hl : f s * (β * (TauCeti.moreauEnvelope Φ (lam s).toNNReal (x s) -
            optimalValue Φ)) = (β / (bVal * s - β) ^ 2) *
            (s * (bVal * s - β) * (TauCeti.moreauEnvelope Φ (lam s).toNNReal (x s) -
              optimalValue Φ)) := by
          dsimp only [f]; field_simp [hden_pos.ne']
        linarith
      have hmul_deriv := mul_le_mul_of_nonneg_left hs_ae hf_nn
      rw [(hf_deriv s hs_T).deriv]
      have hl_neg : (-β / (bVal * s - β) ^ 2) * E₂ s + (β / (bVal * s - β) ^ 2) * E₂ s = 0 := by
        ring
      have hr_eq : f s * (s * eps s * ‖xStar‖ ^ 2) =
          (s ^ 2 / (bVal * s - β)) * eps s * ‖xStar‖ ^ 2 := by
        dsimp only [f]; field_simp
      linarith
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht
      (hderiv_fE2_int.add hf_dE2_int) hrhs_cont.intervalIntegrable hae_T
    rw [hibp, intervalIntegral.integral_mul_const] at hint_le
    linarith
  have hL3 :
      Tendsto (fun t ↦ (1 / t ^ 2) * ∫ s in T..t, (s ^ 2 / (bVal * s - β)) * eps s)
        atTop (𝓝 0) := by
    set g : ℝ → ℝ := fun s ↦ s ^ 3 / (bVal * s - β)
    have hf_int : IntegrableOn (fun s ↦ eps s / s) (Ioi T) :=
      hIntT0.mono_set (Ioi_subset_Ici hT_ge)
    have hf_nn : ∀ s ≥ T, 0 ≤ eps s / s := fun s hs ↦
      div_nonneg (heps_nonneg s (hT_ge.trans hs)) (hT_pos.trans_le hs).le
    have hf_cont : ContinuousOn (fun s ↦ eps s / s) (Ici T) :=
      (heps_cont.mono (Ici_subset_Ici.mpr hT_ge)).div continuousOn_id
        fun s hs ↦ (hT_pos.trans_le hs).ne'
    have hg_nn : ∀ s ≥ T, 0 ≤ g s := fun s hs ↦
      div_nonneg (pow_nonneg (hT_pos.trans_le hs).le 3) (hb_sub s hs).2.2.le
    have hg_mono : MonotoneOn g (Ici T) := fun r hr s hs hrs ↦ by
      have hr_pos : 0 < r := hT_pos.trans_le hr
      have hs_pos : 0 < s := hT_pos.trans_le hs
      have hdr := (hb_sub r hr).2.2
      have hds := (hb_sub s hs).2.2
      dsimp only [g]
      rw [div_le_div_iff₀ hdr hds]
      have h2r : 2 * β ≤ bVal * r := (hb_sub r hr).1
      have h2s : 2 * β ≤ bVal * s := (hb_sub s hs).1
      have hdiff_nn : 0 ≤ bVal * r * s * (s + r) - β * (s ^ 2 + r * s + r ^ 2) := by
        have h1 : 2 * (bVal * r * s * (s + r)) =
            (bVal * r) * s ^ 2 + (bVal * s) * r ^ 2 + (bVal * r + bVal * s) * r * s := by ring
        have h2 : 2 * β * s ^ 2 ≤ (bVal * r) * s ^ 2 :=
          mul_le_mul_of_nonneg_right h2r (sq_nonneg s)
        have h3 : 2 * β * r ^ 2 ≤ (bVal * s) * r ^ 2 :=
          mul_le_mul_of_nonneg_right h2s (sq_nonneg r)
        have h4 : (4 * β) * (r * s) ≤ (bVal * r + bVal * s) * r * s := by
          nlinarith [mul_nonneg hr_pos.le hs_pos.le]
        have h5 : 0 ≤ 2 * β * (r * s) := mul_nonneg (by positivity) (mul_nonneg hr_pos.le hs_pos.le)
        linarith
      have hfac := mul_nonneg (sub_nonneg.mpr hrs) hdiff_nn
      linarith
    have hg_lim : Tendsto g atTop atTop := by
      refine tendsto_atTop_mono' atTop ((eventually_ge_atTop T).mono fun s hs ↦ ?_)
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const hbVal)
      have hs_pos : 0 < s := hT_pos.trans_le hs
      have hds : 0 < bVal * s - β := (hb_sub s hs).2.2
      have hle_den : bVal * s - β ≤ bVal * s := by linarith
      dsimp only [g]
      rw [div_le_div_iff₀ hbVal hds]
      calc s ^ 2 * (bVal * s - β) ≤ s ^ 2 * (bVal * s) :=
            mul_le_mul_of_nonneg_left hle_den (sq_nonneg s)
        _ = s ^ 3 * bVal := by ring
    have h0 :=
      (tendsto_div_mul_integral_mul_zero hf_int hf_nn hf_cont hg_nn hg_mono hg_lim).const_mul
        (2 / bVal)
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_ge_atTop T] with t ht
      refine mul_nonneg (one_div_nonneg.mpr (sq_nonneg t))
        (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
      exact mul_nonneg (div_nonneg (sq_nonneg s) (hb_sub s hs.1).2.2.le)
        (heps_nonneg s (hT_ge.trans hs.1))
    · filter_upwards [eventually_ge_atTop T] with t ht
      have ht_pos : 0 < t := hT_pos.trans_le ht
      have hdt_pos : 0 < bVal * t - β := (hb_sub t ht).2.2
      have hdt_lb : (bVal / 2) * t ≤ bVal * t - β := (hb_sub t ht).2.1
      have hint_eq : ∫ s in T..t, (s ^ 2 / (bVal * s - β)) * eps s =
          ∫ s in T..t, g s * (eps s / s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht] at hs
        have hs_ne : s ≠ 0 := (hT_pos.trans_le hs.1).ne'
        dsimp only [g]; field_simp
      have hint_nn : 0 ≤ ∫ s in T..t, g s * (eps s / s) :=
        intervalIntegral.integral_nonneg ht fun s hs ↦
          mul_nonneg (hg_nn s hs.1) (hf_nn s hs.1)
      have hcoeff_le : 1 / t ^ 2 ≤ (2 / bVal) * (1 / g t) := by
        have hg_ne : g t ≠ 0 := div_ne_zero (pow_ne_zero 3 ht_pos.ne') hdt_pos.ne'
        have h1 : (2 / bVal) * (1 / g t) = (bVal * t - β) / ((bVal / 2) * t ^ 3) := by
          dsimp only [g]; field_simp
        rw [h1, div_le_div_iff₀ (sq_pos_of_pos ht_pos) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hdt_lb (sq_nonneg t)]
      rw [hint_eq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff_le hint_nn
  have hconst_lim : Tendsto (fun t ↦ (f T * E₂ T) / t ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have henv_lim : Tendsto (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)
      atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun t ↦ (f T * E₂ T) / t ^ 2 +
        ‖xStar‖ ^ 2 * ((1 / t ^ 2) * ∫ s in T..t, (s ^ 2 / (bVal * s - β)) * eps s))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hconst_lim.add (hL3.const_mul (‖xStar‖ ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht) (x t))
    · filter_upwards [eventually_ge_atTop T] with t ht
      have ht_ge : t₀ ≤ t := hT_ge.trans ht
      have ht_pos : 0 < t := ht₀.trans_le ht_ge
      have hden_pos : 0 < bVal * t - β := (hb_sub t ht).2.2
      have hpart := (hbdd_parts t ht_ge).2.1
      rw [show (2 : ℝ) + 2 - 3 = 1 by ring, mul_one,
        show t ^ 2 * bVal - β * t = t * (bVal * t - β) by ring] at hpart
      have hf_nn : 0 ≤ f t := div_nonneg ht_pos.le hden_pos.le
      have hprod_le : t ^ 2 * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) ≤
          f T * E₂ T + ‖xStar‖ ^ 2 * ∫ s in T..t, (s ^ 2 / (bVal * s - β)) * eps s := by
        have h1 := (mul_le_mul_of_nonneg_left hpart hf_nn).trans (hE2_int t ht)
        have h2 : f t * (t * (bVal * t - β) *
            (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) =
            t ^ 2 * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) := by
          dsimp only [f]
          calc (t / (bVal * t - β)) * (t * (bVal * t - β) *
                (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ))
              = ((t / (bVal * t - β)) * (bVal * t - β)) *
                  (t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) := by
                ring
            _ = t * (t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) := by
                rw [div_mul_cancel₀ _ hden_pos.ne']
            _ = t ^ 2 * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) := by
                ring
        linarith
      have hdiv := (le_div_iff₀' (sq_pos_of_pos ht_pos)).mpr hprod_le
      exact hdiv.trans_eq (by ring)
  have hsplit : ∀ t ≥ t₀,
      TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ =
        ((Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal - optimalValue Φ) +
        (1 / (2 * lam t)) * ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2 := by
    intro t ht
    have hlam' : (0 : ℝ≥0) < (lam t).toNNReal := Real.toNNReal_pos.mpr (hlam_pos t ht)
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hlam' (x t),
      Real.coe_toNNReal (lam t) (hlam_pos t ht).le, norm_sub_rev (x t)]
    ring
  have hval_lim : Tendsto
      (fun t ↦ (Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal - optimalValue Φ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henv_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      have hlam' : (0 : ℝ≥0) < (lam t).toNNReal := Real.toNNReal_pos.mpr (hlam_pos t ht)
      exact sub_nonneg.mpr (optimalValue_le_toReal_of_ne_top hΦ hne
        (TauCeti.apply_proximalMap_ne_top hΦ hconv hlsc hlam' (x t)))
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [hsplit t ht]
      have := hlam_pos t ht
      linarith [show 0 ≤ (1 / (2 * lam t)) *
        ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2 by positivity]
  have hprox_sq_lim :
      Tendsto (fun t ↦ ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2) atTop (𝓝 0) := by
    have hdiv_lim : Tendsto
        (fun t ↦ (1 / (2 * max Λ 1)) * ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henv_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop t₀] with _ _; positivity
      · filter_upwards [eventually_ge_atTop t₀] with t ht
        have hlam' : (0 : ℝ≥0) < (lam t).toNNReal := Real.toNNReal_pos.mpr (hlam_pos t ht)
        have hval_nn : 0 ≤ (Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal -
            optimalValue Φ :=
          sub_nonneg.mpr (optimalValue_le_toReal_of_ne_top hΦ hne
            (TauCeti.apply_proximalMap_ne_top hΦ hconv hlsc hlam' (x t)))
        have hlam_inv : 1 / (2 * max Λ 1) ≤ 1 / (2 * lam t) :=
          one_div_le_one_div_of_le (by linarith [hlam_pos t ht])
            (by linarith [hlam_le t ht, le_max_left Λ 1])
        have hmul := mul_le_mul_of_nonneg_right hlam_inv
          (sq_nonneg ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖)
        rw [hsplit t ht]; linarith
    simpa only [mul_zero] using (hdiv_lim.const_mul (2 * max Λ 1)).congr fun t ↦ by
      field_simp [hΛ_pos.ne']
  have hprox_lim :
      Tendsto (fun t ↦ ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hprox_sq_lim.sqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨henv_lim, hprox_lim, hval_lim⟩

/-- Main strong convergence Theorem `Str_conv_1` (Section 4.1, lines 1049–1070) for the critical
damping parameter `α = 3` and constant time scaling `b(t) ≡ bVal ≥ 1 / 2 + β / t₀`: under bounded
`λ`, `\eqref{A_9}`, `ε(t) / t ∈ L^1([t₀, ∞))`, `\eqref{A_2_2}`, `\eqref{A_3_3}`, and
`\eqref{A_5_5}`, if `x` stays inside or outside `closedBall 0 ‖x^*‖` on a tail then `x(t) → x^*`
strongly; otherwise `liminf_{t → +∞} ‖x(t) - x^*‖ = 0`. -/
theorem strongConv_alpha_eq_three {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ β a bVal : ℝ} {lam eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hβ : 0 ≤ β) (ha : 1 ≤ a) (hb_half : 1 / 2 + β / t₀ ≤ bVal)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hlam_bdd : ∃ Λ : ℝ, ∀ t ≥ t₀, lam t ≤ Λ)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA9 : condA9 t₀ β a eps) (hIntT0 : IntegrableOn (fun t ↦ eps t / t) (Ici t₀))
    (hA2_2 : condA2_2 eps) (hA3_3 : condA3_3 t₀ β bVal lam) (hA5_5 : condA5_5 t₀ β eps)
    (hsol : IsStrongGlobalSolution Φ t₀ 3 β lam (fun _ ↦ bVal) eps x₀ dx₀ x) :
    let xStar := minNormMinimizer hconv hlsc hne
    ((∃ T ≥ t₀, (∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖) ∨ (∀ t ≥ T, ‖x t‖ ≤ ‖xStar‖)) →
      Tendsto x atTop (𝓝 xStar)) ∧
      Filter.liminf (fun t ↦ ‖x t - xStar‖) atTop = 0 := by
  intro xStar
  have hbVal : 0 < bVal := by
    have : 0 ≤ β / t₀ := div_nonneg hβ ht₀.le
    linarith
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    tendsto_zero_of_antitoneOn_integrableOn_div ht₀ heps_nonneg heps_anti hIntT0
  have heps_pos : ∀ t ≥ t₀, 0 < eps t := fun t ht ↦ by
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hA2_2.eventually_ge_atTop 1)
    set s := max t S
    have hs_pos : 0 < s := (ht₀.trans_le ht).trans_le (le_max_left _ _)
    have hs_ge : t ≤ s := le_max_left _ _
    have hs_1 : 1 ≤ s ^ 2 * eps s := hS s (le_max_right _ _)
    have heps_s : 0 < eps s := pos_of_mul_pos_right (zero_lt_one.trans_le hs_1) (sq_nonneg s)
    exact heps_s.trans_le (heps_anti ht (ht.trans hs_ge) hs_ge)
  have htbt_ex : ∃ a' ≥ 1, condTbt t₀ β a' (fun _ ↦ bVal) ∧ condA9 t₀ β a' eps := by
    rcases hβ.eq_or_lt with rfl | hβ_pos
    · refine ⟨max a 3, le_trans (by norm_num) (le_max_right a 3), ?_, ?_⟩
      · rw [condTbt_iff, zero_div]
        rw [zero_div, add_zero] at hb_half
        have h1 : 1 / max a 3 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (le_max_right a 3)
        exact ⟨hbVal.le, by linarith⟩
      · rw [condA9_iff]; intro t ht
        simpa only [mul_zero, zero_mul, neg_zero] using hA9 t ht
    · obtain ⟨Λ, hlam_le⟩ := hlam_bdd
      have hb_gt1 : 1 < bVal := by
        by_contra hnot
        have hb_le1 : bVal ≤ 1 := not_lt.mp hnot
        set C : ℝ := 2 * β ^ 2 + β
        have hC_pos : 0 < C := by
          have h1 : 0 < 2 * β ^ 2 := by positivity
          linarith
        have hdl_lb : ∀ s ≥ t₀, C * s⁻¹ ≤ derivWithin lam (Ici t₀) s := by
          intro s hs
          have hs_pos : 0 < s := ht₀.trans_le hs
          have hdl_nn : 0 ≤ derivWithin lam (Ici t₀) s := monotoneOn_derivWithin_nonneg hlam_mono s
          have hbs_le : bVal * s - β ≤ s := by
            nlinarith [mul_le_mul_of_nonneg_right hb_le1 hs_pos.le]
          have hC_le : C ≤ s * derivWithin lam (Ici t₀) s := by
            have hA3s := condA3_3_iff.mp hA3_3 s hs
            have h1 : 2 * β * s * (bVal - 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
            have h2 : (bVal * s - β) * derivWithin lam (Ici t₀) s ≤
                s * derivWithin lam (Ici t₀) s :=
              mul_le_mul_of_nonneg_right hbs_le hdl_nn
            dsimp only [C]
            linarith
          rw [mul_comm C s⁻¹, ← div_eq_inv_mul, div_le_iff₀ hs_pos]
          linarith
        set t : ℝ := max t₀ (t₀ * Real.exp ((Λ - lam t₀ + 1) / C))
        have ht_ge : t₀ ≤ t := le_max_left _ _
        have ht_pos : 0 < t := ht₀.trans_le ht_ge
        have hinv_int : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume t₀ t :=
          (continuousOn_inv₀.mono fun s hs ↦
            (ht₀.trans_le (uIcc_of_le ht_ge ▸ hs).1).ne').intervalIntegrable
        have hlam_int := monotoneOn_intervalIntegrable_derivWithin hlam_mono hlam_diff le_rfl ht_ge
        have hint_mono := intervalIntegral.integral_mono_on ht_ge (hinv_int.const_mul C) hlam_int
          fun s hs ↦ hdl_lb s hs.1
        have hint_log : (∫ s in t₀..t, C * s⁻¹) = C * (Real.log t - Real.log t₀) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_ge
              (Real.continuousOn_log.mono fun s hs ↦ (ht₀.trans_le hs.1).ne')
              (fun s hs ↦ Real.hasDerivAt_log (ht₀.trans hs.1).ne') hinv_int]
        rw [hint_log, monotoneOn_integral_derivWithin_eq_sub hlam_mono hlam_diff le_rfl ht_ge]
          at hint_mono
        have hexp_le : Real.exp ((Λ - lam t₀ + 1) / C) ≤ t / t₀ :=
          (le_div_iff₀' ht₀).mpr (le_max_right _ _)
        have hlog_le : (Λ - lam t₀ + 1) / C ≤ Real.log (t / t₀) := by
          simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
        rw [Real.log_div ht_pos.ne' ht₀.ne'] at hlog_le
        have hmul := (div_le_iff₀ hC_pos).mp hlog_le
        linarith [hlam_le t ht_ge]
      refine ⟨a, ha, ⟨by linarith, lt_of_le_of_lt
        (div_le_one_of_le₀ ha (zero_lt_one.trans_le ha).le) hb_gt1⟩, hA9⟩
  obtain ⟨a', ha', hTbt, hA9'⟩ := htbt_ex
  obtain ⟨_, hprox, hval⟩ := strongConv_aux_alpha_eq_three hΦ hconv hlsc hne ht₀ hβ ha' hbVal
    hlam_pos hlam_mono hlam_diff hlam_bdd heps_nonneg heps_anti heps_diff hA9' hTbt hIntT0 hsol
  obtain ⟨_, _, _, hderiv_x, _, _, _, _, _, _, _, _, _⟩ :=
    isStrongGlobalSolution_derivWithin hsol
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hderiv_x t ht).continuousWithinAt
  have hA5_eq : condA5 t₀ 3 β eps := by
    rw [condA5_iff]
    refine (condA5_5_iff.mp hA5_5).congr' ((eventually_ge_atTop t₀).mono fun t _ ↦ ?_)
    dsimp only
    have hexp : (3 : ℝ) / 3 + 1 = (2 : ℕ) := by norm_num
    have hint_eq : (∫ s in t₀..t, s ^ ((3 : ℝ) / 3 + 1) * eps s ^ 2) =
        ∫ s in t₀..t, s ^ 2 * eps s ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [hexp, Real.rpow_natCast]
    rw [hint_eq, hexp, Real.rpow_natCast]
  have hden_lim : Tendsto (fun t ↦ t ^ ((3 : ℝ) / 3 + 1) * eps t) atTop atTop := by
    refine (condA2_2_iff.mp hA2_2).congr fun t ↦ ?_
    have hexp : (3 : ℝ) / 3 + 1 = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  refine strongConv_of_prox_and_caseI hΦ hconv hlsc hne hlam_pos hx_cont hprox hval
    fun T₁ hT₁ hx_ge ↦ ?_
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (hA2_2.eventually_ge_atTop (2 * β))
  set T : ℝ := max T₁ T₂
  have hT_ge : t₀ ≤ T := hT₁.trans (le_max_left _ _)
  have hA10 : condA10 t₀ 3 β (fun _ ↦ bVal) := fun t ht ↦ by
    have hdb : derivWithin (fun _ : ℝ ↦ bVal) (Ici t₀) t = 0 :=
      (hasDerivWithinAt_const t (Ici t₀) bVal).derivWithin (uniqueDiffOn_Ici t₀ t ht)
    rw [hdb]; nlinarith
  have hA2_tail : ∀ t ≥ T, 2 * 3 * (3 - 3) - 9 * t ^ 2 * eps t + 6 * 3 * β ≤ 0 := fun t ht ↦ by
    linarith [hT₂ t ((le_max_right _ _).trans ht)]
  have hA3_tail : ∀ t ≥ T,
      18 * β * t + 9 * β * derivWithin lam (Ici t₀) t -
        9 * t * bVal * (derivWithin lam (Ici t₀) t + 2 * β) +
        3 * (3 + 3) * β ^ 2 + 3 ^ 2 * β ≤ 0 := fun t ht ↦ by
    linarith [condA3_3_iff.mp hA3_3 t (hT_ge.trans ht)]
  exact strongConv_caseI_of_energyPQ hΦ hconv hlsc hne ht₀ hT_ge le_rfl hβ ha hlam_pos hlam_mono
    hlam_diff hlam_bdd hb_half monotoneOn_const (fun _ _ ↦ differentiableWithinAt_const bVal)
    heps_pos heps_anti heps_diff heps_lim hA9 hA10 hA2_tail hA3_tail
    (tendsto_rpow_condA5_tail ht₀ hT_ge hβ heps_pos heps_diff hA5_eq) hden_lim hsol
    fun t ht ↦ hx_ge t ((le_max_left _ _).trans ht)

end StrongConvAlphaEqThree

end Papers.arxiv_2207_12023
