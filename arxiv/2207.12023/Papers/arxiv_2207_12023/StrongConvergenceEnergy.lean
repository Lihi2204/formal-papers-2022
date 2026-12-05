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
public import Papers.arxiv_2207_12023.EnergyQLyapunov

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2207_12023.MoreauTikhonov
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Section 4 Auxiliary Convergence, `energyPQ` Calculus, and Case Reduction for `arxiv-2207.12023`

Auxiliary proximal/objective convergence (`Str_conv_aux_th`), local absolute continuity, a.e.
derivative bounds, and lower bounds for the Section 4 Lyapunov functional `energyPQ` (unified for
both `α > 3` and `α = 3`), together with the weak-compactness Case II/III reduction and tail
restriction lemmas for `condTbt` in Csetnek–Karapetyants (`arXiv:2207.12023`).

## Main declarations

* `Papers.arxiv_2207_12023.strongConv_aux_gt_three`: Theorem `Str_conv_aux_th` (`α > 3`).
* `Papers.arxiv_2207_12023.condA0_of_bdd_of_tendsto_zero`: `condA0` from bounded `λ` and
  `ε(t) → 0`.
* `Papers.arxiv_2207_12023.exists_tail_condTbt_of_condA3`: recovers `condTbt` on a tail from
  `b(t₀) ≥ 1/2 + β/t₀`, bounded `λ`, and `condA3`.
* `Papers.arxiv_2207_12023.energyPQ_ac_and_ae_deriv_le`: local AC and post-gradient a.e.
  derivative bound for `energyPQ` at `p = (α - 3) / 3`, `q = 2 * α / 3` (`α ≥ 3`).
* `Papers.arxiv_2207_12023.energyPQ_lower_bound`: unified lower bound `\eqref{LBE}` via
  `tikhonovMinimizer Φ (lam t) (2 * eps t)`.
* `Papers.arxiv_2207_12023.strongConv_caseI_of_energyPQ`: unified Case I convergence (`α ≥ 3`).
* `Papers.arxiv_2207_12023.strongConv_of_prox_and_caseI`: unified Case I/II/III strong and
  `liminf` convergence from proximal convergence and Case I.

## Source correspondence

* `arXiv:2207.12023`, Section 4 (,
  `\eqref{Energy}`, `\eqref{2}`–`\eqref{LBE}`, Cases I–III, lines 630–942).

## Formalization Notes

* Section 1 states `α, β, t₀ > 0`, whereas all Section 4 estimates hold for `0 ≤ β`.
* Theorems `Str_conv` and `Str_conv_1` invoke the auxiliary proximal theorems without explicitly
  listing `condTbt`: for `β = 0`, `condA9` is vacuous in `a` so `a' = 3` gives `b t₀ ≥ 1/2 > 1/3`;
  for `β > 0`, boundedness of `λ` together with `condA3` (or `condA3_3`) forces `b` to exceed `1`
  on a tail `[T, ∞)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2207_12023

section AuxAndTbt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Auxiliary Theorem `Str_conv_aux_th` (Section 4, lines 630–689): under `α > 3`, `λ` bounded,
`\eqref{A_6_0}`, `\eqref{A_9}`, `\eqref{tbt}`, and `\eqref{integrability_T_0}`, we have
`Φ_{λ(t)}(x(t)) - Φ^* → 0`, `‖prox_{λ(t)Φ}(x(t)) - x(t)‖ → 0`, and
`Φ(prox_{λ(t)Φ}(x(t))) - Φ^* → 0` as `t → +∞`. -/
theorem strongConv_aux_gt_three {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ α β a : ℝ} {lam b eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 ≤ β) (ha : 1 ≤ a)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hlam_bdd : ∃ Λ : ℝ, ∀ t ≥ t₀, lam t ≤ Λ)
    (hb_mono : MonotoneOn b (Ici t₀)) (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA6₀ : condA6_0 t₀ α β b) (hA9 : condA9 t₀ β a eps)
    (hTbt : condTbt t₀ β a b) (hIntT0 : condIntT0 t₀ b eps)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    Tendsto (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)
        atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal - optimalValue Φ)
        atTop (𝓝 0) := by
  set xStar := minNormMinimizer hconv hlsc hne
  set dx := derivWithin x (Ici t₀)
  have hxStar_mem := minNormMinimizer_mem_argminSet hconv hlsc hne
  have hb_pos_t₀ : 0 < b t₀ :=
    lt_of_le_of_lt (one_div_nonneg.mpr (zero_lt_one.trans_le ha).le) hTbt.2
  have hb_pos : ∀ t ≥ t₀, 0 < b t := fun t ht ↦ hb_pos_t₀.trans_le (hb_mono le_rfl ht ht)
  obtain ⟨Λ, hlam_le⟩ := hlam_bdd
  have hΛ_pos : 0 < max Λ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set T₁ : ℝ := max t₀ (β / (b t₀ - 1 / a))
  set T : ℝ := max T₁ (2 * β / b t₀)
  have hT_T₁ : T₁ ≤ T := le_max_left _ _
  have hT_ge : t₀ ≤ T := (le_max_left _ _).trans hT_T₁
  have hT_pos : 0 < T := ht₀.trans_le hT_ge
  obtain ⟨hac, _, hpost⟩ := energyQ_ac_and_ae_deriv_le (q := α - 1) hΦ hconv hlsc ht₀ hβ ha
    hxStar_mem hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_anti heps_diff hsol
  have hbdd_parts := (energyQ_bddBelow_on (q := α - 1) (xStar := xStar) (x := x) (dx := dx)
    hΦ hconv hlsc hne ht₀ hβ (by linarith) le_rfl hlam_pos hb_mono heps_nonneg hTbt).1
  have heps_cont := monotoneOn_continuousOn_of_differentiableWithinAt heps_diff
  have hb_cont := monotoneOn_continuousOn_of_differentiableWithinAt hb_diff
  set E := energyQ Φ α β (α - 1) (optimalValue Φ) lam b eps xStar x dx
  have hE_int : ∀ t ≥ T,
      E t ≤ E T + ((α - 1) * ‖xStar‖ ^ 2 / 2) * ∫ s in T..t, s * eps s := by
    intro t ht
    have hEac := hac T t hT_ge ht
    have hsub : E t - E T = ∫ s in T..t, deriv E s := hEac.integral_deriv_eq_sub.symm
    have hrhs_cont : ContinuousOn (fun s ↦ ((α - 1) * ‖xStar‖ ^ 2 / 2) * (s * eps s)) (Ici t₀) :=
      continuousOn_const.mul (continuousOn_id.mul heps_cont)
    have hrhs_int := intervalIntegrable_of_continuousOn hrhs_cont hT_ge ht
    have hae_T : ∀ᵐ s ∂volume.restrict (Ici T),
        deriv E s ≤ ((α - 1) * ‖xStar‖ ^ 2 / 2) * (s * eps s) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hT_ge)
        (hpost (by linarith) hTbt.1), ae_restrict_mem measurableSet_Ici] with s hs_post hs
      have hs_T₁ : T₁ ≤ s := hT_T₁.trans hs
      have hs_ge : t₀ ≤ s := hT_ge.trans hs
      have hs_pos : 0 < s := ht₀.trans_le hs_ge
      have henv := sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne
        (hlam_pos s hs_ge) (x s))
      have hA6_s :
          (2 - (α - 1)) * s * b s + s ^ 2 * derivWithin b (Ici t₀) s - β * (2 - α) ≤ 0 := by
        have h1 := hA6₀ s hs_ge
        linarith [show (2 - (α - 1)) * s * b s = -((α - 3) * s * b s) by ring]
      have hp1 := mul_nonpos_of_nonpos_of_nonneg hA6_s henv
      have hp2 : (α - 1 + 1 - α) * s * ‖dx s‖ ^ 2 = 0 := by ring
      have hp3 := mul_nonneg (energyQ_coeff_nonneg_of_condTbt ht₀ hβ (q := α - 1) le_rfl
        hlam_mono hb_mono hTbt s hs_T₁).2 (sq_nonneg ‖moreauGrad Φ (lam s) (x s)‖)
      have hp4 := mul_nonpos_of_nonpos_of_nonneg
        (eps_deriv_coeff_nonpos hA9 heps_nonneg (by linarith : (2 : ℝ) ≤ α - 1) hs_pos hs_ge)
        (sq_nonneg ‖x s‖)
      have hp5 : 0 ≤ (α - 1) * s * (eps s / 2) * ‖x s - xStar‖ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hs_pos.le)
          (by linarith [heps_nonneg s hs_ge])) (sq_nonneg _)
      dsimp only [E] at hs_post ⊢
      linarith
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht hEac.intervalIntegrable_deriv
      hrhs_int (ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hae_T)
    rw [← hsub, intervalIntegral.integral_const_mul] at hint_le
    linarith
  have hL3 : Tendsto (fun t ↦ (1 / (t ^ 2 * b t)) * ∫ s in T..t, s * eps s) atTop (𝓝 0) := by
    have hf_int : IntegrableOn (fun s ↦ eps s / (s * b s)) (Ioi T) :=
      (condIntT0_iff.mp hIntT0).mono_set (Ioi_subset_Ici hT_ge)
    have hf_nn : ∀ t ≥ T, 0 ≤ eps t / (t * b t) := fun t ht ↦
      div_nonneg (heps_nonneg t (hT_ge.trans ht))
        (mul_nonneg (hT_pos.trans_le ht).le (hb_pos t (hT_ge.trans ht)).le)
    have hf_cont : ContinuousOn (fun s ↦ eps s / (s * b s)) (Ici T) :=
      (heps_cont.mono (Ici_subset_Ici.mpr hT_ge)).div
        (continuousOn_id.mul (hb_cont.mono (Ici_subset_Ici.mpr hT_ge)))
        fun t ht ↦ mul_ne_zero (hT_pos.trans_le ht).ne' (hb_pos t (hT_ge.trans ht)).ne'
    have hg_nn : ∀ t ≥ T, 0 ≤ t ^ 2 * b t := fun t ht ↦
      mul_nonneg (sq_nonneg t) (hb_pos t (hT_ge.trans ht)).le
    have hg_mono : MonotoneOn (fun t : ℝ ↦ t ^ 2 * b t) (Ici T) := fun r hr s hs hrs ↦
      mul_le_mul (pow_le_pow_left₀ (hT_pos.trans_le hr).le hrs 2)
        (hb_mono (hT_ge.trans hr) (hT_ge.trans hs) hrs) (hb_pos r (hT_ge.trans hr)).le
        (sq_nonneg s)
    have hg_lim : Tendsto (fun t : ℝ ↦ t ^ 2 * b t) atTop atTop :=
      tendsto_atTop_mono' atTop ((eventually_ge_atTop t₀).mono fun t ht ↦
        mul_le_mul_of_nonneg_left (hb_mono le_rfl ht ht) (sq_nonneg t))
        ((tendsto_pow_atTop two_ne_zero).atTop_mul_const hb_pos_t₀)
    have h0 := tendsto_div_mul_integral_mul_zero hf_int hf_nn hf_cont hg_nn hg_mono hg_lim
    refine h0.congr' ((eventually_ge_atTop T).mono fun t ht ↦ ?_)
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have hs_ge : t₀ ≤ s := hT_ge.trans hs.1
    have hs_ne : s ≠ 0 := (ht₀.trans_le hs_ge).ne'
    have hbs_ne : b s ≠ 0 := (hb_pos s hs_ge).ne'
    field_simp
  have hconst_lim : Tendsto (fun t ↦ (2 * max (E T) 0) / (t ^ 2 * b t)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop t₀).mono fun t ht ↦
      mul_le_mul_of_nonneg_left (hb_mono le_rfl ht ht) (sq_nonneg t))
      ((tendsto_pow_atTop two_ne_zero).atTop_mul_const hb_pos_t₀)
  have henv_lim : Tendsto (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)
      atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun t ↦ (2 * max (E T) 0) / (t ^ 2 * b t) +
        ((α - 1) * ‖xStar‖ ^ 2) * ((1 / (t ^ 2 * b t)) * ∫ s in T..t, s * eps s))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hconst_lim.add (hL3.const_mul ((α - 1) * ‖xStar‖ ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht) (x t))
    · filter_upwards [eventually_ge_atTop T] with t ht
      have ht_ge : t₀ ≤ t := hT_ge.trans ht
      have ht_pos : 0 < t := ht₀.trans_le ht_ge
      have hbt_pos : 0 < b t := hb_pos t ht_ge
      have h2β : 2 * β ≤ t * b t₀ := (div_le_iff₀ hb_pos_t₀).mp ((le_max_right _ _).trans ht)
      have htb_lb : (1 / 2) * (t ^ 2 * b t) ≤ t ^ 2 * b t - β * (α - 1 + 2 - α) * t := by
        rw [show α - 1 + 2 - α = 1 by ring, mul_one]
        have htb1 : β ≤ (1 / 2) * (t * b t) := by
          linarith [mul_le_mul_of_nonneg_left (hb_mono le_rfl ht_ge ht_ge) ht_pos.le]
        nlinarith [mul_le_mul_of_nonneg_left
          (by linarith : (1 / 2) * (t * b t) ≤ t * b t - β) ht_pos.le]
      have hden_pos : 0 < (1 / 2) * (t ^ 2 * b t) := by positivity
      have henv_nn : 0 ≤ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ :=
        sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht_ge) (x t))
      have hprod_le : (1 / 2) * (t ^ 2 * b t) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) ≤
          max (E T) 0 + ((α - 1) * ‖xStar‖ ^ 2 / 2) * ∫ s in T..t, s * eps s := by
        have h1 := (mul_le_mul_of_nonneg_right htb_lb henv_nn).trans (hbdd_parts t ht_ge).2.1
        have h2 := h1.trans (hE_int t ht)
        linarith [le_max_left (E T) 0]
      have hdiv := (le_div_iff₀' hden_pos).mpr hprod_le
      refine hdiv.trans_eq ?_
      have hne1 : t ^ 2 * b t ≠ 0 := by positivity
      field_simp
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

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Boundedness of `λ` and `ε(t) → 0` imply `\eqref{A_0}` (`λ(t) ε(t) → 0`). -/
theorem condA0_of_bdd_of_tendsto_zero {t₀ : ℝ} {lam eps : ℝ → ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_bdd : ∃ Λ : ℝ, ∀ t ≥ t₀, lam t ≤ Λ)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_lim : Tendsto eps atTop (𝓝 0)) :
    condA0 lam eps := by
  obtain ⟨Λ, hlam_le⟩ := hlam_bdd
  rw [condA0_iff]
  refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using heps_lim.const_mul (max Λ 0))
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact mul_nonneg (hlam_pos t ht).le (heps_nonneg t ht)
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact mul_le_mul_of_nonneg_right ((hlam_le t ht).trans (le_max_left _ _)) (heps_nonneg t ht)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- For `β = 0` or `β > 0` with `λ` bounded and `\eqref{A_3}` (`α > 3`), recovers a tail start
`T ≥ t₀` and parameter `a' ≥ 1` on `[T, ∞)` satisfying `condTbt T β a' b` and
`condA9 T β a' eps`. -/
theorem exists_tail_condTbt_of_condA3 {t₀ α β a : ℝ} {lam b eps : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 ≤ β) (ha : 1 ≤ a)
    (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hlam_bdd : ∃ Λ : ℝ, ∀ t ≥ t₀, lam t ≤ Λ)
    (hb_mono : MonotoneOn b (Ici t₀)) (hb_half : 1 / 2 + β / t₀ ≤ b t₀)
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA9 : condA9 t₀ β a eps) (hA3 : condA3 t₀ α β lam b) :
    ∃ T ≥ t₀, ∃ a' ≥ 1, condTbt T β a' b ∧ condA9 T β a' eps := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · refine ⟨t₀, le_rfl, max a 3, le_trans (by norm_num) (le_max_right a 3), ?_, ?_⟩
    · rw [condTbt_iff, zero_div]
      rw [zero_div, add_zero] at hb_half
      have h1 : 1 / max a 3 ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (le_max_right a 3)
      exact ⟨by linarith, by linarith⟩
    · rw [condA9_iff]; intro t ht
      simpa only [mul_zero, zero_mul, neg_zero] using hA9 t ht
  · obtain ⟨Λ, hlam_le⟩ := hlam_bdd
    have hex_T : ∃ T ≥ t₀, 1 < b T := by
      by_contra hnot
      push Not at hnot
      set C : ℝ := (3 * (α + 3) * β ^ 2 + α ^ 2 * β) / 9
      have hC_pos : 0 < C := by
        dsimp only [C]
        have h1 : 0 < 3 * (α + 3) * β ^ 2 := by positivity
        have h2 : 0 < α ^ 2 * β := by positivity
        linarith
      have hdl_lb : ∀ s ≥ t₀, C * s⁻¹ ≤ derivWithin lam (Ici t₀) s := by
        intro s hs
        have hs_pos : 0 < s := ht₀.trans_le hs
        have hdl_nn : 0 ≤ derivWithin lam (Ici t₀) s := monotoneOn_derivWithin_nonneg hlam_mono s
        have hbs_le : b s ≤ 1 := hnot s hs
        have hs_b_le : s * b s - β ≤ s := by
          have : s * b s ≤ s * 1 := mul_le_mul_of_nonneg_left hbs_le hs_pos.le
          linarith
        have h9C : 9 * C ≤ 9 * s * derivWithin lam (Ici t₀) s := by
          have hA3s := hA3 s hs
          have h1 : 18 * β * s * (b s - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          have h2 : 9 * (s * b s - β) * derivWithin lam (Ici t₀) s ≤
              9 * s * derivWithin lam (Ici t₀) s :=
            mul_le_mul_of_nonneg_right (by linarith) hdl_nn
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
      have hlog_int : IntervalIntegrable (fun s : ℝ ↦ C * s⁻¹) volume t₀ t :=
        hinv_int.const_mul C
      have hlam_int := monotoneOn_intervalIntegrable_derivWithin hlam_mono hlam_diff le_rfl ht_ge
      have hint_mono := intervalIntegral.integral_mono_on ht_ge hlog_int hlam_int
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
    obtain ⟨T, hT, hbT⟩ := hex_T
    refine ⟨T, hT, a, ha, ?_, ?_⟩
    · rw [condTbt_iff]
      have hβ_le : β / T ≤ β / t₀ := div_le_div_of_nonneg_left hβ_pos.le ht₀ hT
      have ha1 : 1 / a ≤ 1 := div_le_one_of_le₀ ha (zero_lt_one.trans_le ha).le
      exact ⟨hβ_le.trans (by linarith [hb_mono le_rfl hT hT]), ha1.trans_lt hbT⟩
    · rw [condA9_iff]; intro s hs
      rw [derivWithin_Ici_eq_of_le hT hs heps_diff]
      exact hA9 s (hT.trans hs)

end AuxAndTbt

section EnergyPQCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma rpow_absolutelyContinuousOnInterval {t₀ c d : ℝ} (r : ℝ) (ht₀ : 0 < t₀)
    (hc : t₀ ≤ c) (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t ^ r) c d := by
  have hsub : uIcc c d ⊆ Ioi 0 := uIcc_of_le hcd ▸ fun _ hs ↦ ht₀.trans_le (hc.trans hs.1)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (uIcc c d) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hsub ht).ne'
  have hderiv : ∀ t ∈ Ioo (min c d) (max c d) \ (∅ : Set ℝ),
      HasDerivAt (fun s : ℝ ↦ s ^ r) (r * t ^ (r - 1)) t := fun t ht ↦ by
    rw [min_eq_left hcd, max_eq_right hcd, sdiff_empty] at ht
    simpa only [mul_one, one_mul, id_eq] using
      (hasDerivAt_id t).rpow_const (p := r) (Or.inl (ht₀.trans_le (hc.trans ht.1.le)).ne')
  have hint : IntervalIntegrable (fun t : ℝ ↦ r * t ^ (r - 1)) volume c d :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun t ht ↦ Or.inl (hsub ht).ne')).intervalIntegrable
  exact ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    hcont countable_empty hderiv hint

private lemma energyPQ_ac {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α β p q phiStar : ℝ} {lam b eps : ℝ → ℝ} {xStar : H} {x dx : ℝ → H}
    (ht₀ : 0 < t₀) (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀)) (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hdx_cont : ContinuousOn dx (Ici t₀))
    (hderiv_x : ∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t)
    (hdx_ac : ∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval dx c d)
    (hg_ac : ∀ c d, t₀ ≤ c → c ≤ d →
      AbsolutelyContinuousOnInterval (fun t ↦ moreauGrad Φ (lam t) (x t)) c d)
    {c d : ℝ} (hc : t₀ ≤ c) (hcd : c ≤ d) :
    AbsolutelyContinuousOnInterval (energyPQ Φ α β p q phiStar lam b eps xStar x dx) c d := by
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) c d :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hp1 := rpow_absolutelyContinuousOnInterval (p + 1) ht₀ hc hcd
  have hp2 := rpow_absolutelyContinuousOnInterval (p + 2) ht₀ hc hcd
  have hp0 := rpow_absolutelyContinuousOnInterval p ht₀ hc hcd
  have hx_ac := ac_solution_of_hasDerivWithinAt hdx_cont hderiv_x hc hcd
  have henv_ac := absolutelyContinuousOnInterval_moreauEnvelope_comp hΦ hconv hlsc
    (hlam_pos t₀ le_rfl)
    (fun t ht ↦ hlam_mono le_rfl (hc.trans (uIcc_of_le hcd ▸ ht).1)
      (hc.trans (uIcc_of_le hcd ▸ ht).1))
    (monotoneOn_absolutelyContinuousOnInterval hlam_mono hlam_diff hc hcd) hx_ac
  have hc_phi : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ phiStar) c d :=
    (LipschitzWith.const phiStar).lipschitzOnWith.absolutelyContinuousOnInterval
  have hc_xs : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ xStar) c d :=
    (LipschitzWith.const xStar).lipschitzOnWith.absolutelyContinuousOnInterval
  have hc_xsn : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ ‖xStar‖ ^ 2) c d :=
    (LipschitzWith.const (‖xStar‖ ^ 2)).lipschitzOnWith.absolutelyContinuousOnInterval
  have h1 := (hp1.mul ((hid.mul (monotoneOn_absolutelyContinuousOnInterval hb_mono hb_diff hc
    hcd)).add
    (LipschitzWith.const (β * (α - p - q - 2))).lipschitzOnWith.absolutelyContinuousOnInterval)).mul
    (henv_ac.sub hc_phi)
  have h2 := (((antitoneOn_absolutelyContinuousOnInterval heps_anti heps_diff hc hcd).mul hp2).mul
    (LipschitzWith.const ((2 : ℝ)⁻¹)).lipschitzOnWith.absolutelyContinuousOnInterval).mul
    ((ac_norm_sq hx_ac).sub hc_xsn)
  have hv_ac := ((hx_ac.sub hc_xs).const_smul q).add
    (hid.smul ((hdx_ac c d hc hcd).add ((hg_ac c d hc hcd).const_smul β)))
  have h3 := (hp0.const_mul (2 : ℝ)⁻¹).mul (ac_norm_sq hv_ac)
  refine ((h1.add h2).add h3).congr fun t _ ↦ ?_
  rw [energyPQ_apply]
  change (t ^ (p + 1) * (t * b t + β * (α - p - q - 2)) *
      (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
      eps t * t ^ (p + 2) * (2 : ℝ)⁻¹ * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2)) +
      (2 : ℝ)⁻¹ * t ^ p * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 =
      _
  ring

private lemma hasDerivAt_energyPQ_eq {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {α β p q t lam' b' eps' : ℝ} (phiStar : ℝ) {lam b eps : ℝ → ℝ} (xStar : H) {x dx : ℝ → H}
    {ddx dg : H} (ht : 0 < t) (hlam_pos : 0 < lam t)
    (hlam_d : HasDerivAt lam lam' t) (hb_d : HasDerivAt b b' t) (heps_d : HasDerivAt eps eps' t)
    (hx_d : HasDerivAt x (dx t) t) (hdx_d : HasDerivAt dx ddx t)
    (hg_d : HasDerivAt (fun s ↦ moreauGrad Φ (lam s) (x s)) dg t)
    (hode : ddx + (α / t) • dx t + β • dg + b t • moreauGrad Φ (lam t) (x t) + eps t • x t = 0) :
    HasDerivAt (energyPQ Φ α β p q phiStar lam b eps xStar x dx)
      (t ^ p * ((p + 2) * t * b t + t ^ 2 * b' + (p + 1) * β * (α - p - q - 2)) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
        ((p + 2) * t ^ (p + 1) * eps t + t ^ (p + 2) * eps') / 2 * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) +
        (p * q ^ 2 * t ^ (p - 1) / 2) * ‖x t - xStar‖ ^ 2 +
        (((p + 2) * β ^ 2 * t ^ (p + 1) - 2 * β * t ^ (p + 2) * b t -
          lam' * t ^ (p + 1) * (t * b t + β * (α - p - q - 2))) / 2) *
          ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
        (q + 1 - α + p / 2) * t ^ (p + 1) * ‖dx t‖ ^ 2 +
        q * (q + 1 - α + p) * t ^ p * ⟪dx t, x t - xStar⟫ +
        q * β * (p + 1) * t ^ p * ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫ -
        q * t ^ (p + 1) * ⟪b t • moreauGrad Φ (lam t) (x t) + eps t • x t, x t - xStar⟫ -
        β * t ^ (p + 2) * eps t * ⟪x t, moreauGrad Φ (lam t) (x t)⟫) t := by
  set g : ℝ → H := fun s ↦ moreauGrad Φ (lam s) (x s)
  have ht_ne : t ≠ 0 := ht.ne'
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hp1_d : HasDerivAt (fun s : ℝ ↦ s ^ (p + 1)) ((p + 1) * t ^ p) t := by
    simpa only [mul_one, one_mul, id_eq, add_sub_cancel_right] using
      hid.rpow_const (p := p + 1) (Or.inl ht_ne)
  have hp2_d : HasDerivAt (fun s : ℝ ↦ s ^ (p + 2)) ((p + 2) * t ^ (p + 1)) t := by
    simpa only [mul_one, one_mul, id_eq, show p + 2 - 1 = p + 1 by ring] using
      hid.rpow_const (p := p + 2) (Or.inl ht_ne)
  have hp0_d : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t := by
    simpa only [mul_one, one_mul, id_eq] using hid.rpow_const (p := p) (Or.inl ht_ne)
  have htpow1 : t ^ (p + 1) = t ^ p * t := Real.rpow_add_one ht_ne p
  have htpow2 : t ^ (p + 2) = t ^ (p + 1) * t := by
    rw [show p + 2 = p + 1 + 1 by ring, Real.rpow_add_one ht_ne (p + 1)]
  have htpow0 : t ^ p = t ^ (p - 1) * t := by
    simpa only [sub_add_cancel] using Real.rpow_add_one ht_ne (p - 1)
  have hc1 : HasDerivAt (fun s ↦ s ^ (p + 1) * (s * b s + β * (α - p - q - 2)))
      ((p + 1) * t ^ p * (t * b t + β * (α - p - q - 2)) +
        t ^ (p + 1) * (1 * b t + t * b')) t :=
    hp1_d.fun_mul ((hid.fun_mul hb_d).add_const _)
  have hd1 := hc1.fun_mul
    ((hasDerivAt_moreauEnvelope_comp hΦ hconv hlsc hlam_d hlam_pos hx_d).sub_const phiStar)
  have hd2 :=
    ((heps_d.fun_mul hp2_d).div_const 2).fun_mul (hx_d.norm_sq.sub_const (‖xStar‖ ^ 2))
  have hv_d : HasDerivAt (fun s ↦ q • (x s - xStar) + s • (dx s + β • g s))
      ((q + 1 - α) • dx t + (β - t * b t) • g t - (t * eps t) • x t) t := by
    refine (((hx_d.sub_const xStar).const_smul q).add
      (hid.smul (hdx_d.add (hg_d.const_smul β)))).congr_deriv ?_
    have h0 : t • (ddx + (α / t) • dx t + β • dg + b t • g t + eps t • x t) = 0 := by
      rw [hode, smul_zero]
    have htsmul : t • (ddx + β • dg) = -(α • dx t + (t * b t) • g t + (t * eps t) • x t) := by
      refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h0)
      simp only [smul_add, smul_smul, mul_div_cancel₀ α ht_ne]; abel
    rw [one_smul]
    change q • dx t + (t • (ddx + β • dg) + (dx t + β • g t)) = _
    rw [htsmul]; module
  have hd3 := (hp0_d.div_const 2).fun_mul hv_d.norm_sq
  refine (((hd1.add hd2).add hd3).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (energyPQ_apply ..).symm)).congr_deriv ?_
  set u := x t - xStar; set gt := g t
  have hnorm_v : ‖q • u + t • (dx t + β • gt)‖ ^ 2 = q ^ 2 * ‖u‖ ^ 2 +
      2 * q * t * ⟪dx t, u⟫ + 2 * q * β * t * ⟪gt, u⟫ + t ^ 2 * ‖dx t‖ ^ 2 +
      2 * β * t ^ 2 * ⟪gt, dx t⟫ + β ^ 2 * t ^ 2 * ‖gt‖ ^ 2 := by
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm u (dx t),
      real_inner_comm u gt, real_inner_comm (dx t) gt]
    ring
  have hin_v : ⟪q • u + t • (dx t + β • gt),
      (q + 1 - α) • dx t + (β - t * b t) • gt - (t * eps t) • x t⟫ =
      q * (q + 1 - α) * ⟪dx t, u⟫ + (q + 1 - α) * t * ‖dx t‖ ^ 2 +
        (β * (q + 2 - α) * t - t ^ 2 * b t) * ⟪gt, dx t⟫ +
        (β ^ 2 * t - β * t ^ 2 * b t) * ‖gt‖ ^ 2 - t ^ 2 * eps t * ⟪x t, dx t⟫ -
        β * t ^ 2 * eps t * ⟪x t, gt⟫ + q * β * ⟪gt, u⟫ -
        q * t * ⟪b t • gt + eps t • x t, u⟫ := by
    have hbg : (β - t * b t) • gt - (t * eps t) • x t =
        β • gt - t • (b t • gt + eps t • x t) := by
      simp only [smul_add, smul_smul]; module
    have hrhs_in : ⟪b t • gt + eps t • x t, u⟫ = b t * ⟪gt, u⟫ + eps t * ⟪x t, u⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [add_sub_assoc ((q + 1 - α) • dx t), hbg, hrhs_in]
    simp only [inner_add_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm u (dx t), real_inner_comm u gt,
      real_inner_comm u (x t), real_inner_comm (dx t) gt, real_inner_comm (dx t) (x t),
      real_inner_comm gt (x t)]
    ring
  dsimp only [g, gt, u] at hnorm_v hin_v ⊢
  rw [hnorm_v, hin_v, htpow2, htpow1, htpow0]
  ring

private lemma pq_grad_ineq {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {xStar : H} (hxStar : xStar ∈ argminSet Φ) {lamVal bVal epsVal p q t : ℝ}
    (hlam : 0 < lamVal) (hb : 0 ≤ bVal) (hq : 0 ≤ q) (ht : 0 < t) (x : H) :
    -(q * t ^ (p + 1) * ⟪bVal • moreauGrad Φ lamVal x + epsVal • x, x - xStar⟫) ≤
      -(q * t ^ (p + 1) * bVal *
          (TauCeti.moreauEnvelope Φ lamVal.toNNReal x - optimalValue Φ)) -
        (q * t ^ (p + 1) * epsVal / 2) * (‖x‖ ^ 2 - ‖xStar‖ ^ 2) -
        (q * t ^ (p + 1) * epsVal / 2) * ‖x - xStar‖ ^ 2 := by
  have hlam' : (0 : ℝ≥0) < lamVal.toNNReal := Real.toNNReal_pos.mpr hlam
  have hsand := (TauCeti.moreauEnvelope_sub_sandwich hΦ hconv hlsc hlam' x (xStar - x)).2.1
  rw [add_sub_cancel, moreauEnvelope_min_eq_optimalValue hΦ hconv hlsc hxStar hlam,
    Real.coe_toNNReal lamVal hlam.le, ← moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hlam x]
    at hsand
  have hnn : 0 ≤ ‖(x - TauCeti.proximalMap Φ lamVal.toNNReal x) -
      (xStar - TauCeti.proximalMap Φ lamVal.toNNReal xStar)‖ ^ 2 / (2 * lamVal) := by positivity
  have hconv_ineq : TauCeti.moreauEnvelope Φ lamVal.toNNReal x - optimalValue Φ ≤
      ⟪moreauGrad Φ lamVal x, x - xStar⟫ := by
    have hneg : ⟪moreauGrad Φ lamVal x, xStar - x⟫ = -⟪moreauGrad Φ lamVal x, x - xStar⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have htp_nn : 0 ≤ q * t ^ (p + 1) := mul_nonneg hq (Real.rpow_nonneg ht.le _)
  have hmul1 := mul_le_mul_of_nonneg_left hconv_ineq (mul_nonneg htp_nn hb)
  have hnorm_id : ‖xStar‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, x - xStar⟫ + ‖x - xStar‖ ^ 2 := by
    simpa only [sub_sub_cancel] using norm_sub_sq_real x (x - xStar)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hmul2 : -(q * t ^ (p + 1) * epsVal * ⟪x, x - xStar⟫) =
      -(q * t ^ (p + 1) * epsVal / 2) * (‖x‖ ^ 2 - ‖xStar‖ ^ 2) -
        (q * t ^ (p + 1) * epsVal / 2) * ‖x - xStar‖ ^ 2 := by
    rw [hnorm_id]; ring
  linarith [hmul1, hmul2]

/-- Local absolute continuity and unified post-gradient-inequality a.e. derivative bound for
`energyPQ` at `p = (α - 3) / 3`, `q = 2 * α / 3` (`α ≥ 3`) along any strong global solution `x`. -/
theorem energyPQ_ac_and_ae_deriv_le {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {t₀ α β a : ℝ} {lam b eps : ℝ → ℝ} {x₀ dx₀ : H} {xStar : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 ≤ α) (hβ : 0 ≤ β) (ha : 1 ≤ a) (hxStar : xStar ∈ argminSet Φ)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_nn : 0 ≤ b t₀) (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let p := (α - 3) / 3
    let q := 2 * α / 3
    let dx := derivWithin x (Ici t₀)
    (∀ c d, t₀ ≤ c → c ≤ d →
      AbsolutelyContinuousOnInterval (energyPQ Φ α β p q (optimalValue Φ) lam b eps xStar x dx)
        c d) ∧
    (∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv (energyPQ Φ α β p q (optimalValue Φ) lam b eps xStar x dx) t ≤
        t ^ p * ((1 - α / 3) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - α * β / 3) *
            (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) +
          (t ^ (p + 1) / 4) *
            (2 * (1 - α / 3) * eps t +
              t * (2 * derivWithin eps (Ici t₀) t + a * β * eps t ^ 2)) *
            (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) +
          (a * β * t ^ (p + 2) * eps t ^ 2 / 4) * ‖xStar‖ ^ 2 +
          t ^ (p - 1) * (α / 27) * (2 * α * (α - 3) - 9 * t ^ 2 * eps t + 6 * α * β) *
            ‖x t - xStar‖ ^ 2 +
          (t ^ (p + 1) / 18) *
            (18 * β * t + 9 * β * derivWithin lam (Ici t₀) t -
              9 * t * b t * (derivWithin lam (Ici t₀) t + 2 * β) +
              3 * (α + 3) * β ^ 2 + α ^ 2 * β) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 -
          (p / 2) * t ^ (p + 1) * ‖dx t‖ ^ 2) := by
  intro p q dx
  obtain ⟨_, _, hdx_cont, hderiv_x, hdx_ac, hg_ac, ddx, dg, _, _, hddx, hdg, hode⟩ :=
    isStrongGlobalSolution_derivWithin hsol
  refine ⟨fun c d hc hcd ↦ energyPQ_ac hΦ hconv hlsc ht₀ hlam_pos hlam_mono hlam_diff
    hb_mono hb_diff heps_anti heps_diff hdx_cont hderiv_x hdx_ac hg_ac hc hcd, ?_⟩
  filter_upwards [ae_Ici_gt t₀, hddx, hdg, hode] with t ht hddx_t hdg_t hode_t
  have ht_pos : 0 < t := ht₀.trans ht
  have hd := hasDerivAt_energyPQ_eq hΦ hconv hlsc (p := p) (q := q) (optimalValue Φ) xStar ht_pos
    (hlam_pos t ht.le) (monotoneOn_hasDerivAt_of_Ioi hlam_diff ht)
    (monotoneOn_hasDerivAt_of_Ioi hb_diff ht) (monotoneOn_hasDerivAt_of_Ioi heps_diff ht)
    ((hderiv_x t ht.le).hasDerivAt (Ici_mem_nhds ht)) hddx_t hdg_t hode_t
  dsimp only [dx]; rw [hd.deriv]
  have hbt_nn : 0 ≤ b t := hb_nn.trans (hb_mono le_rfl ht.le ht.le)
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  have hp1_nn : 0 ≤ p + 1 := by dsimp only [p]; linarith
  have hpq_grad := pq_grad_ineq hΦ hconv hlsc hxStar (p := p) (hlam_pos t ht.le) hbt_nn hq_nn
    ht_pos (x t) (epsVal := eps t)
  have hyoung_x : -(β * t ^ (p + 2) * eps t * ⟪x t, moreauGrad Φ (lam t) (x t)⟫) ≤
      (β * t ^ (p + 2) / a) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
        (a * β * t ^ (p + 2) * eps t ^ 2 / 4) * ‖x t‖ ^ 2 := by
    have hy := young_moreauGrad_norm_sq hβ ha (t := t) (epsVal := eps t)
      (x t) (moreauGrad Φ (lam t) (x t))
    have hmul := mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg ht_pos.le p)
    have hpow2 : t ^ p * t ^ 2 = t ^ (p + 2) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht_pos]; norm_num
    have hl : t ^ p * -(β * t ^ 2 * eps t * ⟪x t, moreauGrad Φ (lam t) (x t)⟫) =
        -(β * t ^ (p + 2) * eps t * ⟪x t, moreauGrad Φ (lam t) (x t)⟫) := by
      rw [← hpow2]; ring
    have hr : t ^ p * ((β * t ^ 2 / a) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
        (a * β * t ^ 2 * eps t ^ 2 / 4) * ‖x t‖ ^ 2) =
        (β * t ^ (p + 2) / a) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
          (a * β * t ^ (p + 2) * eps t ^ 2 / 4) * ‖x t‖ ^ 2 := by
      rw [← hpow2]; ring
    rw [hl, hr] at hmul; exact hmul
  have hyoung_u : q * β * (p + 1) * t ^ p * ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫ ≤
      (q * β * (p + 1) * t ^ (p + 1) / 4) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
        q * β * (p + 1) * t ^ (p - 1) * ‖x t - xStar‖ ^ 2 := by
    have hsq : 0 ≤ ‖t • moreauGrad Φ (lam t) (x t) - (2 : ℝ) • (x t - xStar)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ht_pos.le, Real.norm_of_nonneg zero_le_two] at hsq
    have hcoeff_nn : 0 ≤ q * β * (p + 1) * t ^ (p - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hq_nn hβ) hp1_nn) (Real.rpow_nonneg ht_pos.le _)
    have hmul := mul_le_mul_of_nonneg_left hsq hcoeff_nn
    have htp0 : t ^ (p - 1) * t = t ^ p := by
      simpa only [sub_add_cancel] using (Real.rpow_add_one ht_pos.ne' (p - 1)).symm
    have htp1 : t ^ (p - 1) * t ^ 2 = t ^ (p + 1) := by
      rw [← Real.rpow_two t, ← Real.rpow_add ht_pos]; ring_nf
    calc q * β * (p + 1) * t ^ p * ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫
        ≤ q * β * (p + 1) * t ^ p * ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫ +
          q * β * (p + 1) * t ^ (p - 1) * ((t * ‖moreauGrad Φ (lam t) (x t)‖) ^ 2 -
          2 * (t * (2 * ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫)) +
          (2 * ‖x t - xStar‖) ^ 2) / 4 := by linarith
      _ = (q * β * (p + 1) * t ^ (p + 1) / 4) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
            q * β * (p + 1) * t ^ (p - 1) * ‖x t - xStar‖ ^ 2 := by
          rw [← htp1, ← htp0]; ring
  have ha_le : (β * t ^ (p + 2) / a) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 ≤
      (β * t ^ (p + 2)) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 := by
    have ha_inv : 1 / a ≤ 1 := div_le_one_of_le₀ ha (zero_lt_one.trans_le ha).le
    have h1 := mul_le_mul_of_nonneg_left ha_inv
      (mul_nonneg (mul_nonneg hβ (Real.rpow_nonneg ht_pos.le (p + 2)))
        (sq_nonneg ‖moreauGrad Φ (lam t) (x t)‖))
    linarith [show β * t ^ (p + 2) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 * (1 / a) =
      (β * t ^ (p + 2) / a) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 by ring,
      mul_one (β * t ^ (p + 2) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2)]
  have htp_0 : t ^ p * t = t ^ (p + 1) := (Real.rpow_add_one ht_pos.ne' p).symm
  have htp_1 : t ^ (p + 1) * t = t ^ (p + 2) := by
    rw [show p + 2 = p + 1 + 1 by ring, Real.rpow_add_one ht_pos.ne' (p + 1)]
  have htp_m : t ^ (p - 1) * t ^ 2 = t ^ (p + 1) := by
    rw [← Real.rpow_two t, ← Real.rpow_add ht_pos]; ring_nf
  have hzero1 : q * (q + 1 - α + p) = 0 := by dsimp only [p, q]; ring
  have hzero2 : q + 1 - α + p / 2 = -(p / 2) := by dsimp only [p, q]; ring
  have halph : α - p - q - 2 = -1 := by dsimp only [p, q]; ring
  have h12 : p + 2 - q = 1 - α / 3 := by dsimp only [p, q]; ring
  have hp1_eq : p + 1 = α / 3 := by dsimp only [p]; ring
  have hcoeff_phi :
      t ^ p * ((p + 2) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t +
          (p + 1) * β * (α - p - q - 2)) - q * t ^ (p + 1) * b t =
        t ^ p * ((1 - α / 3) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - α * β / 3) := by
    rw [← htp_0, hp1_eq, halph]; dsimp only [p, q]; ring
  have hcoeff_eps_diff :
      (((p + 2) * t ^ (p + 1) * eps t + t ^ (p + 2) * derivWithin eps (Ici t₀) t) / 2 -
          q * t ^ (p + 1) * eps t / 2) * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) +
        (a * β * t ^ (p + 2) * eps t ^ 2 / 4) * ‖x t‖ ^ 2 =
      (t ^ (p + 1) / 4) *
        (2 * (1 - α / 3) * eps t + t * (2 * derivWithin eps (Ici t₀) t + a * β * eps t ^ 2)) *
        (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) + (a * β * t ^ (p + 2) * eps t ^ 2 / 4) * ‖xStar‖ ^ 2 := by
    rw [← htp_1]; dsimp only [p, q]; ring
  have hcoeff_u2 :
      p * q ^ 2 * t ^ (p - 1) / 2 - q * t ^ (p + 1) * eps t / 2 + q * β * (p + 1) * t ^ (p - 1) =
        t ^ (p - 1) * (α / 27) * (2 * α * (α - 3) - 9 * t ^ 2 * eps t + 6 * α * β) := by
    rw [← htp_m]; dsimp only [p, q]; ring
  have hcoeff_g :
      ((p + 2) * β ^ 2 * t ^ (p + 1) - 2 * β * t ^ (p + 2) * b t -
          derivWithin lam (Ici t₀) t * t ^ (p + 1) * (t * b t + β * (α - p - q - 2))) / 2 +
        q * β * (p + 1) * t ^ (p + 1) / 4 + β * t ^ (p + 2) =
      (t ^ (p + 1) / 18) *
        (18 * β * t + 9 * β * derivWithin lam (Ici t₀) t -
          9 * t * b t * (derivWithin lam (Ici t₀) t + 2 * β) +
          3 * (α + 3) * β ^ 2 + α ^ 2 * β) := by
    rw [← htp_1, halph]; dsimp only [p, q]; ring
  have hsplit_eps : 0 ≤ (q * t ^ (p + 1) * eps t / 2) * ‖x t - xStar‖ ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hq_nn (Real.rpow_nonneg ht_pos.le _))
      (heps_nonneg t ht.le)) zero_le_two) (sq_nonneg _)
  rw [hzero1, zero_mul, zero_mul, add_zero, hzero2]
  have h1 :
      t ^ p * ((p + 2) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t +
          (p + 1) * β * (α - p - q - 2)) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) -
        q * t ^ (p + 1) * b t *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) =
      t ^ p * ((1 - α / 3) * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - α * β / 3) *
        (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) := by
    rw [← hcoeff_phi]; ring
  have h2 :
      (p * q ^ 2 * t ^ (p - 1) / 2) * ‖x t - xStar‖ ^ 2 -
          (q * t ^ (p + 1) * eps t / 2) * ‖x t - xStar‖ ^ 2 +
        q * β * (p + 1) * t ^ (p - 1) * ‖x t - xStar‖ ^ 2 =
      t ^ (p - 1) * (α / 27) * (2 * α * (α - 3) - 9 * t ^ 2 * eps t + 6 * α * β) *
        ‖x t - xStar‖ ^ 2 := by
    rw [← hcoeff_u2]; ring
  have h3 :
      (((p + 2) * β ^ 2 * t ^ (p + 1) - 2 * β * t ^ (p + 2) * b t -
          derivWithin lam (Ici t₀) t * t ^ (p + 1) * (t * b t + β * (α - p - q - 2))) / 2) *
          ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
        (q * β * (p + 1) * t ^ (p + 1) / 4) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 +
        (β * t ^ (p + 2)) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 =
      (t ^ (p + 1) / 18) *
        (18 * β * t + 9 * β * derivWithin lam (Ici t₀) t -
          9 * t * b t * (derivWithin lam (Ici t₀) t + 2 * β) +
          3 * (α + 3) * β ^ 2 + α ^ 2 * β) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 := by
    rw [← hcoeff_g]; ring
  linarith [hpq_grad, hyoung_x, hyoung_u, ha_le, hcoeff_eps_diff, h1, h2, h3, hsplit_eps]

/-- Unified lower bound `\eqref{LBE}` on `energyPQ` for `p = (α - 3) / 3`, `q = 2 * α / 3`
(`α ≥ 3`) when `t / 2 ≤ t * b t - β`. -/
theorem energyPQ_lower_bound {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {α β t : ℝ} {lam b eps : ℝ → ℝ}
    {xStar : H} {x dx : ℝ → H} (ht : 0 < t) (hlam : 0 < lam t) (heps : 0 < eps t)
    (htb_half : t / 2 ≤ t * b t - β) :
    let p := (α - 3) / 3
    let q := 2 * α / 3
    let xtk := tikhonovMinimizer Φ (lam t) (2 * eps t)
    (t ^ (p + 2) * eps t / 2) * (‖x t - xtk‖ ^ 2 + ‖xtk‖ ^ 2 - ‖xStar‖ ^ 2) ≤
      energyPQ Φ α β p q (optimalValue Φ) lam b eps xStar x dx t := by
  intro p q xtk
  have halph : α - p - q - 2 = -1 := by dsimp only [p, q]; ring
  have htp2 : t ^ (p + 1) * t = t ^ (p + 2) := by
    rw [show p + 2 = p + 1 + 1 by ring, Real.rpow_add_one ht.ne' (p + 1)]
  have htp1_nn : 0 ≤ t ^ (p + 1) := Real.rpow_nonneg ht.le _
  have htp2_nn : 0 ≤ t ^ (p + 2) := Real.rpow_nonneg ht.le _
  have henv_nn : 0 ≤ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ :=
    sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne hlam (x t))
  have h1 : (t ^ (p + 2) / 2) * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) ≤
      t ^ (p + 1) * (t * b t + β * (α - p - q - 2)) *
        (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) := by
    rw [halph, mul_neg_one, ← htp2]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htb_half henv_nn) htp1_nn
    linarith
  have hv_nn : 0 ≤ (t ^ p / 2) *
      ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) zero_le_two) (sq_nonneg _)
  have hgrow := half_moreauEnvelope_add_tikhonov_sub_ge hΦ hconv hlsc hlam heps (x t)
  have hxtk_ge := optimalValue_le_moreauEnvelope hΦ hconv hlsc hne hlam xtk
  have h_one : (eps t / 2) * (‖x t - xtk‖ ^ 2 + ‖xtk‖ ^ 2 - ‖xStar‖ ^ 2) ≤
      (1 / 2) * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) +
        (eps t / 2) * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) := by
    dsimp only [xtk] at hgrow hxtk_ge ⊢
    linarith
  have hmul := mul_le_mul_of_nonneg_left h_one htp2_nn
  rw [energyPQ_apply]
  linarith

/-- Unified Case I strong convergence from `energyPQ` for `α ≥ 3`: whenever `‖x*‖ ≤ ‖x(t)‖` on a
tail `[T, ∞)` (`t₀ ≤ T`), `\eqref{A_9}`, `\eqref{A_10}`, and tail bounds for `\eqref{A_2}`,
`\eqref{A_3}`, `\eqref{A_5}` plus `t^{α/3 + 1} ε(t) → +∞` yield `x(t) → x^*`. -/
theorem strongConv_caseI_of_energyPQ {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ T α β a : ℝ} {lam b eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hT : t₀ ≤ T) (hα : 3 ≤ α) (hβ : 0 ≤ β) (ha : 1 ≤ a)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hlam_bdd : ∃ Λ : ℝ, ∀ t ≥ t₀, lam t ≤ Λ)
    (hb_half : 1 / 2 + β / t₀ ≤ b t₀) (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_pos : ∀ t ≥ t₀, 0 < eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (heps_lim : Tendsto eps atTop (𝓝 0))
    (hA9 : condA9 t₀ β a eps) (hA10 : condA10 t₀ α β b)
    (hA2_tail : ∀ t ≥ T, 2 * α * (α - 3) - 9 * t ^ 2 * eps t + 6 * α * β ≤ 0)
    (hA3_tail : ∀ t ≥ T,
      18 * β * t + 9 * β * derivWithin lam (Ici t₀) t -
        9 * t * b t * (derivWithin lam (Ici t₀) t + 2 * β) +
        3 * (α + 3) * β ^ 2 + α ^ 2 * β ≤ 0)
    (hA5_lim : Tendsto
      (fun t ↦ (β / (t ^ (α / 3 + 1) * eps t)) * ∫ s in T..t, s ^ (α / 3 + 1) * eps s ^ 2)
      atTop (𝓝 0))
    (hden_lim : Tendsto (fun t ↦ t ^ (α / 3 + 1) * eps t) atTop atTop)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x)
    (hcaseI : ∀ t ≥ T, ‖minNormMinimizer hconv hlsc hne‖ ≤ ‖x t‖) :
    Tendsto x atTop (𝓝 (minNormMinimizer hconv hlsc hne)) := by
  set xStar := minNormMinimizer hconv hlsc hne
  set dx := derivWithin x (Ici t₀)
  set p : ℝ := (α - 3) / 3
  set q : ℝ := 2 * α / 3
  have hp_nn : 0 ≤ p := by dsimp only [p]; linarith
  have hp2_eq : p + 2 = α / 3 + 1 := by dsimp only [p]; ring
  have hxStar_mem := minNormMinimizer_mem_argminSet hconv hlsc hne
  have hb_nn : 0 ≤ b t₀ := by
    have : 0 ≤ 1 / 2 + β / t₀ := by positivity
    linarith
  have heps_nn : ∀ t ≥ t₀, 0 ≤ eps t := fun t ht ↦ (heps_pos t ht).le
  obtain ⟨hac, hae⟩ := energyPQ_ac_and_ae_deriv_le hΦ hconv hlsc ht₀ hα hβ ha hxStar_mem
    hlam_pos hlam_mono hlam_diff hb_nn hb_mono hb_diff heps_nn heps_anti heps_diff hsol
  have heps_cont := monotoneOn_continuousOn_of_differentiableWithinAt heps_diff
  set E := energyPQ Φ α β p q (optimalValue Φ) lam b eps xStar x dx
  have hE_int : ∀ t ≥ T, E t ≤ E T +
      (a * β * ‖xStar‖ ^ 2 / 4) * ∫ s in T..t, s ^ (α / 3 + 1) * eps s ^ 2 := by
    intro t ht
    have hEac := hac T t hT ht
    have hsub : E t - E T = ∫ s in T..t, deriv E s := hEac.integral_deriv_eq_sub.symm
    have hrhs_cont : ContinuousOn
        (fun s ↦ (a * β * ‖xStar‖ ^ 2 / 4) * (s ^ (α / 3 + 1) * eps s ^ 2)) (Ici t₀) :=
      continuousOn_const.mul ((ContinuousOn.rpow_const continuousOn_id
        fun s hs ↦ Or.inl (ht₀.trans_le hs).ne').mul (heps_cont.pow 2))
    have hrhs_int := intervalIntegrable_of_continuousOn hrhs_cont hT ht
    have hae_T : ∀ᵐ s ∂volume.restrict (Ici T),
        deriv E s ≤ (a * β * ‖xStar‖ ^ 2 / 4) * (s ^ (α / 3 + 1) * eps s ^ 2) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hT) hae,
        ae_restrict_mem measurableSet_Ici] with s hs_ae hs_T
      have hs_ge : t₀ ≤ s := hT.trans hs_T
      have hs_pos : 0 < s := ht₀.trans_le hs_ge
      have henv_nn := sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne
        (hlam_pos s hs_ge) (x s))
      have hc1 : (1 - α / 3) * s * b s + s ^ 2 * derivWithin b (Ici t₀) s - α * β / 3 ≤ 0 := by
        linarith [hA10 s hs_ge]
      have hp1 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg hs_pos.le p) hc1) henv_nn
      have hnorm_ge : 0 ≤ ‖x s‖ ^ 2 - ‖xStar‖ ^ 2 := by
        have := hcaseI s hs_T
        nlinarith [norm_nonneg (x s), norm_nonneg xStar]
      have hc2_le : 2 * (1 - α / 3) * eps s +
          s * (2 * derivWithin eps (Ici t₀) s + a * β * eps s ^ 2) ≤ 0 := by
        have h21 : 2 * (1 - α / 3) * eps s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (heps_nn s hs_ge)
        have h22 : s * (2 * derivWithin eps (Ici t₀) s + a * β * eps s ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith [hA9 s hs_ge])
        linarith
      have hp2 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (Real.rpow_nonneg hs_pos.le (p + 1)) zero_le_four) hc2_le) hnorm_ge
      have hp_u : s ^ (p - 1) * (α / 27) * (2 * α * (α - 3) - 9 * s ^ 2 * eps s + 6 * α * β) *
          ‖x s - xStar‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.rpow_nonneg hs_pos.le (p - 1)) (by positivity)) (hA2_tail s hs_T))
          (sq_nonneg _)
      have hp_g : (s ^ (p + 1) / 18) *
          (18 * β * s + 9 * β * derivWithin lam (Ici t₀) s -
            9 * s * b s * (derivWithin lam (Ici t₀) s + 2 * β) +
            3 * (α + 3) * β ^ 2 + α ^ 2 * β) * ‖moreauGrad Φ (lam s) (x s)‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (Real.rpow_nonneg hs_pos.le (p + 1)) (by norm_num)) (hA3_tail s hs_T))
          (sq_nonneg _)
      have hp_dx : 0 ≤ (p / 2) * s ^ (p + 1) * ‖dx s‖ ^ 2 := by
        have := Real.rpow_nonneg hs_pos.le (p + 1); positivity
      have hpow_eq : s ^ ((α - 3) / 3 + 2) = s ^ (α / 3 + 1) := by
        rw [show (α - 3) / 3 + 2 = α / 3 + 1 by ring]
      have hconst_eq : a * β * s ^ (α / 3 + 1) * eps s ^ 2 / 4 * ‖xStar‖ ^ 2 =
          a * β * ‖xStar‖ ^ 2 / 4 * (s ^ (α / 3 + 1) * eps s ^ 2) := by ring
      dsimp only [E, p, q] at hs_ae hp1 hp2 hp_u hp_g hp_dx ⊢
      rw [hpow_eq, hconst_eq] at hs_ae
      linarith
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht hEac.intervalIntegrable_deriv
      hrhs_int (ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hae_T)
    rw [← hsub, intervalIntegral.integral_const_mul] at hint_le
    linarith
  set xtk : ℝ → H := fun t ↦ tikhonovMinimizer Φ (lam t) (2 * eps t)
  have hA0_2 : condA0 lam (fun t ↦ 2 * eps t) := by
    have heps2 : Tendsto (fun t ↦ 2 * eps t) atTop (𝓝 0) := by
      simpa only [mul_zero] using heps_lim.const_mul 2
    exact condA0_of_bdd_of_tendsto_zero hlam_pos hlam_bdd
      (fun t ht ↦ mul_nonneg zero_le_two (heps_nn t ht)) heps2
  have htk_lim : Tendsto xtk atTop (𝓝 xStar) :=
    tendsto_tikhonovMinimizer hΦ hconv hlsc hne hlam_pos
      (fun t ht ↦ mul_pos two_pos (heps_pos t ht))
      (by simpa only [mul_zero] using heps_lim.const_mul 2) hA0_2
  have hnorm_diff_lim : Tendsto (fun t ↦ ‖xStar‖ ^ 2 - ‖xtk t‖ ^ 2) atTop (𝓝 0) := by
    have h2' := (tendsto_const_nhds (x := ‖xStar‖ ^ 2)).sub (htk_lim.norm.pow 2)
    rw [sub_self] at h2'
    exact h2'
  have hconst_lim : Tendsto (fun t ↦ 2 * E T / (t ^ (α / 3 + 1) * eps t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_lim
  have hrhs_lim : Tendsto (fun t ↦ (‖xStar‖ ^ 2 - ‖xtk t‖ ^ 2) +
      2 * E T / (t ^ (α / 3 + 1) * eps t) + (a * ‖xStar‖ ^ 2 / 2) *
      ((β / (t ^ (α / 3 + 1) * eps t)) * ∫ s in T..t, s ^ (α / 3 + 1) * eps s ^ 2))
      atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      (hnorm_diff_lim.add hconst_lim).add (hA5_lim.const_mul (a * ‖xStar‖ ^ 2 / 2))
  have hsq_lim : Tendsto (fun t ↦ ‖x t - xtk t‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with _ _; positivity
    · filter_upwards [eventually_ge_atTop T] with t ht
      have ht_ge : t₀ ≤ t := hT.trans ht
      have ht_pos : 0 < t := ht₀.trans_le ht_ge
      have htb_half : t / 2 ≤ t * b t - β := by
        have hbt_ge : 1 / 2 + β / t₀ ≤ b t := hb_half.trans (hb_mono le_rfl ht_ge ht_ge)
        have hmul := mul_le_mul_of_nonneg_left hbt_ge ht_pos.le
        have hβ_le : β ≤ t * (β / t₀) := by
          calc β = t₀ * (β / t₀) := by field_simp
            _ ≤ t * (β / t₀) := mul_le_mul_of_nonneg_right ht_ge (div_nonneg hβ ht₀.le)
        linarith
      have hlb := energyPQ_lower_bound (α := α) (β := β) (xStar := xStar) (x := x) (dx := dx)
        hΦ hconv hlsc hne ht_pos (hlam_pos t ht_ge) (heps_pos t ht_ge) htb_half
      change (t ^ (p + 2) * eps t / 2) * (‖x t - xtk t‖ ^ 2 + ‖xtk t‖ ^ 2 - ‖xStar‖ ^ 2) ≤
        E t at hlb
      have hcomb := hlb.trans (hE_int t ht)
      have hden_pos : 0 < t ^ (α / 3 + 1) * eps t / 2 :=
        div_pos (mul_pos (Real.rpow_pos_of_pos ht_pos _) (heps_pos t ht_ge)) two_pos
      rw [hp2_eq] at hcomb
      have hdiv := (le_div_iff₀' hden_pos).mpr hcomb
      have hne_den : t ^ (α / 3 + 1) * eps t ≠ 0 :=
        mul_ne_zero (Real.rpow_pos_of_pos ht_pos _).ne' (heps_pos t ht_ge).ne'
      have heq_r : (E T + a * β * ‖xStar‖ ^ 2 / 4 * ∫ s in T..t, s ^ (α / 3 + 1) * eps s ^ 2) /
          (t ^ (α / 3 + 1) * eps t / 2) =
          2 * E T / (t ^ (α / 3 + 1) * eps t) + (a * ‖xStar‖ ^ 2 / 2) *
          ((β / (t ^ (α / 3 + 1) * eps t)) * ∫ s in T..t, s ^ (α / 3 + 1) * eps s ^ 2) := by
        field_simp; ring
      linarith
  have hnorm_lim : Tendsto (fun t ↦ ‖x t - xtk t‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hsq_lim.sqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hdiff_lim : Tendsto (fun t ↦ x t - xtk t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim
  simpa only [sub_add_cancel, zero_add] using hdiff_lim.add htk_lim

end EnergyPQCalculus

section CaseReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma weak_cluster_eq_minNormMinimizer {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ : ℝ} {lam : ℝ → ℝ} {x : ℝ → H}
    (hprox : Tendsto (fun t ↦ ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) atTop (𝓝 0))
    (hval : Tendsto (fun t ↦ (Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal -
      optimalValue Φ) atTop (𝓝 0))
    {s : ℕ → ℝ} (hs_lim : Tendsto s atTop atTop) (hs_ge : ∀ n, t₀ ≤ s n)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t)
    (hx_bdd : ∀ n, ‖x (s n)‖ ≤ ‖minNormMinimizer hconv hlsc hne‖)
    {w : H} (hw_lim : Tendsto (fun n ↦ toWeakSpace ℝ H (x (s n))) atTop (𝓝 (toWeakSpace ℝ H w))) :
    w = minNormMinimizer hconv hlsc hne := by
  set xStar := minNormMinimizer hconv hlsc hne
  have hxStar_mem := minNormMinimizer_mem_argminSet hconv hlsc hne
  set ξ : ℕ → H := fun n ↦ TauCeti.proximalMap Φ (lam (s n)).toNNReal (x (s n))
  have hξ_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (ξ n)) atTop (𝓝 (toWeakSpace ℝ H w)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hf_u := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim) f
    have hdiff_0 : Tendsto (fun n ↦ f (ξ n - x (s n))) atTop (𝓝 0) := by
      have hmul_lim : Tendsto (fun n ↦ ‖f‖ * ‖ξ n - x (s n)‖) atTop (𝓝 0) := by
        dsimp only [ξ]
        simpa only [mul_zero, Function.comp_apply] using (hprox.comp hs_lim).const_mul ‖f‖
      refine squeeze_zero_norm (fun n ↦ ?_) hmul_lim
      rw [Real.norm_eq_abs]
      exact f.le_opNorm (ξ n - x (s n))
    simpa only [map_sub, sub_add_cancel, zero_add] using hdiff_0.add hf_u
  have hwlsc := TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
    (hlsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hconv) hξ_weak
  have hval_lim : Tendsto (fun n ↦ Φ (ξ n)) atTop (𝓝 (optimalValue Φ : EReal)) := by
    have hreal : Tendsto (fun n ↦ (Φ (ξ n)).toReal) atTop (𝓝 (optimalValue Φ)) := by
      dsimp only [ξ]
      simpa only [sub_add_cancel, zero_add, Function.comp_apply] using
        (hval.comp hs_lim).add (tendsto_const_nhds (x := optimalValue Φ))
    have hereal := continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
    refine hereal.congr fun n ↦ ?_
    have hlam' : (0 : ℝ≥0) < (lam (s n)).toNNReal :=
      Real.toNNReal_pos.mpr (hlam_pos (s n) (hs_ge n))
    exact EReal.coe_toReal (TauCeti.apply_proximalMap_ne_top hΦ hconv hlsc hlam' (x (s n)))
      (hΦ.ne_bot _)
  have hw_min : w ∈ argminSet Φ := by
    rw [mem_argminSet_iff]
    intro z
    have h1 := hwlsc.trans_eq hval_lim.liminf_eq
    rw [coe_optimalValue_eq_apply hΦ hxStar_mem] at h1
    exact h1.trans (mem_argminSet_iff.mp hxStar_mem z)
  have hw_norm : ‖w‖ ≤ ‖xStar‖ := by
    have h1 := TauCeti.norm_le_liminf_of_tendsto_toWeakSpace hw_lim
    have h2 : liminf (fun n ↦ ‖x (s n)‖) atTop ≤ ‖xStar‖ :=
      liminf_le_of_frequently_le (Eventually.of_forall hx_bdd).frequently
        ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ (norm_nonneg (x (s n)) : _))⟩
    exact h1.trans h2
  exact eq_minNormMinimizer_of_mem_argminSet_of_norm_le hconv hlsc hne hw_min hw_norm

/-- Unified Case I / Case II / Case III conclusion from proximal convergence
(`\eqref{Str_conv_aux_th}` or `\eqref{Str_conv_aux_th_0}`) and Case I strong convergence on
arbitrary tails. -/
theorem strongConv_of_prox_and_caseI {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ : ℝ} {lam : ℝ → ℝ} {x : ℝ → H}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hx_cont : ContinuousOn x (Ici t₀))
    (hprox : Tendsto (fun t ↦ ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) atTop (𝓝 0))
    (hval : Tendsto (fun t ↦ (Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal -
      optimalValue Φ) atTop (𝓝 0))
    (hcaseI : ∀ T ≥ t₀, (∀ t ≥ T, ‖minNormMinimizer hconv hlsc hne‖ ≤ ‖x t‖) →
      Tendsto x atTop (𝓝 (minNormMinimizer hconv hlsc hne))) :
    ((∃ T ≥ t₀, (∀ t ≥ T, ‖minNormMinimizer hconv hlsc hne‖ ≤ ‖x t‖) ∨
        (∀ t ≥ T, ‖x t‖ ≤ ‖minNormMinimizer hconv hlsc hne‖)) →
      Tendsto x atTop (𝓝 (minNormMinimizer hconv hlsc hne))) ∧
      Filter.liminf (fun t ↦ ‖x t - minNormMinimizer hconv hlsc hne‖) atTop = 0 := by
  set xStar := minNormMinimizer hconv hlsc hne
  have hcomp := TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    (Metric.isBounded_closedBall (x := (0 : H)) (r := ‖xStar‖))
  have hcaseII : ∀ T ≥ t₀, (∀ t ≥ T, ‖x t‖ ≤ ‖xStar‖) → Tendsto x atTop (𝓝 xStar) := by
    intro T hT hx_le
    have hweak : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hfreq⟩ := hnot
      choose s hs_ge hs_far using fun n : ℕ ↦ hfreq (max T n)
      have hs_T : ∀ n, T ≤ s n := fun n ↦ (le_max_left T n).trans (hs_ge n)
      have hs_t₀ : ∀ n, t₀ ≤ s n := fun n ↦ hT.trans (hs_T n)
      have hs_lim : Tendsto s atTop atTop :=
        tendsto_atTop_mono (fun n ↦ (le_max_right T n).trans (hs_ge n)) tendsto_natCast_atTop_atTop
      have hmem : ∀ n, x (s n) ∈ Metric.closedBall (0 : H) ‖xStar‖ := fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx_le (s n) (hs_T n)
      obtain ⟨w, φ, hφ_mono, hw_lim⟩ :=
        TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hmem
      have hw_eq := weak_cluster_eq_minNormMinimizer hΦ hconv hlsc hne hprox hval
        (hs_lim.comp hφ_mono.tendsto_atTop) (fun m ↦ hs_t₀ (φ m)) hlam_pos
        (fun m ↦ hx_le (s (φ m)) (hs_T (φ m))) hw_lim
      have hf_lim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim) f
      rw [hw_eq] at hf_lim
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hf_lim ε hε
      exact not_lt_of_ge (hs_far (φ M)) (hM M le_rfl)
    have hinner : Tendsto (fun t ↦ ⟪xStar, x t⟫) atTop (𝓝 (‖xStar‖ ^ 2)) := by
      have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (innerSL ℝ xStar)
      simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using h
    have hsq_lim : Tendsto (fun t ↦ ‖x t - xStar‖ ^ 2) atTop (𝓝 0) := by
      have h2_lim : Tendsto (fun t ↦ 2 * (‖xStar‖ ^ 2 - ⟪xStar, x t⟫)) atTop (𝓝 0) := by
        have h2' := ((tendsto_const_nhds (x := ‖xStar‖ ^ 2)).sub hinner).const_mul 2
        rw [sub_self, mul_zero] at h2'
        exact h2'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop t₀] with _ _; positivity
      · filter_upwards [eventually_ge_atTop T] with t ht
        rw [norm_sub_sq_real, real_inner_comm (x t) xStar]
        have hnx : ‖x t‖ ^ 2 ≤ ‖xStar‖ ^ 2 := by nlinarith [norm_nonneg (x t), hx_le t ht]
        linarith
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa only [Real.sqrt_zero] using hsq_lim.sqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _))
  have hconv_either : (∃ T ≥ t₀, (∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖) ∨ (∀ t ≥ T, ‖x t‖ ≤ ‖xStar‖)) →
      Tendsto x atTop (𝓝 xStar) := by
    rintro ⟨T, hT, h_or⟩
    exact h_or.elim (hcaseI T hT) (hcaseII T hT)
  refine ⟨hconv_either, ?_⟩
  by_cases hstay : ∃ T ≥ t₀, (∀ t ≥ T, ‖xStar‖ ≤ ‖x t‖) ∨ (∀ t ≥ T, ‖x t‖ ≤ ‖xStar‖)
  · exact (tendsto_iff_norm_sub_tendsto_zero.mp (hconv_either hstay)).liminf_eq
  · have hcross : ∀ n : ℕ, ∃ t ≥ max t₀ n, ‖x t‖ = ‖xStar‖ := by
      intro n
      have h1 : ∃ s₁ ≥ max t₀ n, ‖x s₁‖ < ‖xStar‖ := by
        by_contra hnot; push Not at hnot
        exact hstay ⟨max t₀ n, le_max_left _ _, Or.inl hnot⟩
      obtain ⟨s₁, hs₁_ge, hs₁_lt⟩ := h1
      have h2 : ∃ s₂ ≥ s₁, ‖xStar‖ < ‖x s₂‖ := by
        by_contra hnot; push Not at hnot
        exact hstay ⟨s₁, (le_max_left _ _).trans hs₁_ge, Or.inr hnot⟩
      obtain ⟨s₂, hs₂_ge, hs₂_gt⟩ := h2
      have hcont_n : ContinuousOn (fun t ↦ ‖x t‖) (Icc s₁ s₂) :=
        hx_cont.norm.mono fun t ht ↦ ((le_max_left _ _).trans hs₁_ge).trans ht.1
      obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hs₂_ge hcont_n
        ⟨hs₁_lt.le, hs₂_gt.le⟩
      exact ⟨t, hs₁_ge.trans ht_mem.1, ht_eq⟩
    choose s hs_ge hs_eq using hcross
    have hs_t₀ : ∀ n, t₀ ≤ s n := fun n ↦ (le_max_left _ _).trans (hs_ge n)
    have hs_lim : Tendsto s atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (le_max_right t₀ n).trans (hs_ge n)) tendsto_natCast_atTop_atTop
    have hmem : ∀ n, x (s n) ∈ Metric.closedBall (0 : H) ‖xStar‖ := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, hs_eq n]
    obtain ⟨w, φ, hφ_mono, hw_lim⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hmem
    have hw_eq := weak_cluster_eq_minNormMinimizer hΦ hconv hlsc hne hprox hval
      (hs_lim.comp hφ_mono.tendsto_atTop) (fun m ↦ hs_t₀ (φ m)) hlam_pos
      (fun m ↦ (hs_eq (φ m)).le) hw_lim
    have hinner : Tendsto (fun m ↦ ⟪xStar, x (s (φ m))⟫) atTop (𝓝 (‖xStar‖ ^ 2)) := by
      have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim) (innerSL ℝ xStar)
      rw [hw_eq] at h
      change Tendsto (fun m ↦ ⟪xStar, x (s (φ m))⟫) atTop (𝓝 ⟪xStar, xStar⟫) at h
      rwa [real_inner_self_eq_norm_sq] at h
    have hsub_lim : Tendsto (fun m ↦ ‖x (s (φ m)) - xStar‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun m ↦ ‖x (s (φ m)) - xStar‖ ^ 2) atTop (𝓝 0) := by
        have h2 : Tendsto (fun m ↦ 2 * (‖xStar‖ ^ 2 - ⟪xStar, x (s (φ m))⟫)) atTop (𝓝 0) := by
          have h2' := ((tendsto_const_nhds (x := ‖xStar‖ ^ 2)).sub hinner).const_mul 2
          rw [sub_self, mul_zero] at h2'
          exact h2'
        refine h2.congr fun m ↦ ?_
        rw [norm_sub_sq_real, real_inner_comm (x (s (φ m))) xStar, hs_eq (φ m)]
        ring
      simpa only [Real.sqrt_zero] using hsq.sqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)
    have hfreq_lt : ∀ ε > 0, ∃ᶠ t in atTop, ‖x t - xStar‖ ≤ ε := by
      intro ε hε
      rw [Filter.frequently_atTop]
      intro M
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        ((hs_lim.comp hφ_mono.tendsto_atTop).eventually_ge_atTop M)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hsub_lim ε hε
      set N := max N₁ N₂
      have hd := (hN₂ N (le_max_right _ _)).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
      exact ⟨s (φ N), hN₁ N (le_max_left _ _), hd⟩
    have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - xStar‖) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun t ↦ (norm_nonneg (x t - xStar) : _))⟩
    have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖x t - xStar‖) :=
      ⟨1, fun a ha ↦ by
        obtain ⟨t, h1, h2⟩ :=
          ((hfreq_lt 1 zero_lt_one).and_eventually (eventually_map.mp ha)).exists
        have h2' : a ≤ ‖x t - xStar‖ := h2
        linarith⟩
    refine le_antisymm ?_ (le_liminf_of_le hcobdd (Eventually.of_forall fun _ ↦ norm_nonneg _))
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le (hfreq_lt ε hε) hbdd_below

end CaseReduction

end Papers.arxiv_2207_12023
