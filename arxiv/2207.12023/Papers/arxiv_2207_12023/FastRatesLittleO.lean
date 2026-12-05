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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2207_12023.Defs
public import Papers.arxiv_2207_12023.EnergyQLyapunov
public import Papers.arxiv_2207_12023.FastRates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2207_12023.MoreauTikhonov

/-!
# Little-`o` Convergence Rates and Asymptotic Limits for `arxiv-2207.12023`

Improved `o(...)` asymptotic convergence rates from Section 3 (Theorem `Th_1`) of
Csetnek–Karapetyants (`arXiv:2207.12023`) under `α > 3` and `\eqref{A_6}`: `L^1([t₀, ∞))`
integrability of `t ⟪(b(t) - β / t) ∇Φ_{λ(t)}(x(t)), x(t) - x^*⟫`, convergence of
`‖x(t) - x^*‖` and `t ⟪x'(t) + β ∇Φ_{λ(t)}(x(t)), x(t) - x^*⟫`, vanishing of `ψ_q(t)` for every
`q ∈ [2, α - 1]`, and little-`o` rates for the Moreau envelope, damped velocity, objective values
along `prox_{λ(t)Φ}(x(t))`, proximal residual, and Moreau gradient norm.

## Main declarations

* `Papers.arxiv_2207_12023.exists_tendsto_norm_sub_and_inner`: parts (i)–(ii) of Theorem
  `Th_1`, proving `\eqref{3}` and existence of limits of `‖x(t) - x^*‖` and
  `t ⟪x'(t) + β ∇Φ_{λ(t)}(x(t)), x(t) - x^*⟫`.
* `Papers.arxiv_2207_12023.fastRates_littleO`: complete Theorem `Th_1`, establishing `\eqref{3}`,
  `ψ_q(t) → 0` for `q ∈ [2, α - 1]`, and the five little-`o` rates `\eqref{Rates}`.

## Source correspondence

* `arXiv:2207.12023`, Section 3 (,
  `\eqref{3}`, `\eqref{Rates}`, lines 451–612): `exists_tendsto_norm_sub_and_inner`,
  `fastRates_littleO`.

## Formalization Notes

* Section 1 states `α, β, t₀ > 0`, whereas Theorem `Th_1` holds verbatim for `0 ≤ β`.
* In the proof of `\eqref{Energy_Pre}` (line 372), `\eqref{tbt}` yields `b(t) - β / t ≥ 0` on
  `[t₀, ∞)` rather than strict positivity at `t = t₀` when `b(t₀) = β / t₀`; the proof of
  `exists_tendsto_norm_sub_and_inner` only needs `b(t) - β / t ≥ 0` on `[t₀, ∞)` and strict
  positivity on `[T₂, ∞)` for `T₂ = max t₀ (2 β / b t₀)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2207_12023

section Th1Section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isLittleO_of_tendsto_div (f g : ℝ → ℝ) {t₀ : ℝ}
    (hg_ne : ∀ t ≥ t₀, g t ≠ 0) (hlim : Tendsto (fun t ↦ f t / g t) atTop (𝓝 0)) :
    f =o[atTop] g :=
  (Asymptotics.isLittleO_iff_tendsto'
    ((eventually_ge_atTop t₀).mono fun t ht h0 ↦ absurd h0 (hg_ne t ht))).mpr hlim

/-- Auxiliary `L^1([t₀, ∞))` estimate (`\eqref{3}`) and asymptotic convergence of `‖x(t) - x^*‖`
and `t ⟪x'(t) + β ∇Φ_{λ(t)}(x(t)), x(t) - x^*⟫` under `α > 3`, `\eqref{A_9}`,
`\eqref{integrability_T}`, `\eqref{tbt}`, and `\eqref{A_6}` (Theorem `Th_1`, parts (i)–(ii)). -/
theorem exists_tendsto_norm_sub_and_inner {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ α β a : ℝ} {lam b eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 ≤ β) (ha : 1 ≤ a)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA9 : condA9 t₀ β a eps) (hIntT : condIntT t₀ eps) (hTbt : condTbt t₀ β a b)
    (hA6 : condA6 t₀ α β b)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let xStar := minNormMinimizer hconv hlsc hne
    let dx := derivWithin x (Ici t₀)
    IntegrableOn
        (fun t ↦ t * ⟪(b t - β / t) • moreauGrad Φ (lam t) (x t), x t - xStar⟫) (Ici t₀) ∧
      ∃ L₁ L₂ : ℝ, Tendsto (fun t ↦ ‖x t - xStar‖) atTop (𝓝 L₁) ∧
        Tendsto (fun t ↦ t * ⟪dx t + β • moreauGrad Φ (lam t) (x t), x t - xStar⟫)
          atTop (𝓝 L₂) := by
  intro xStar dx
  have hxStar_mem := minNormMinimizer_mem_argminSet hconv hlsc hne
  have hb_pos_t₀ : 0 < b t₀ :=
    lt_of_le_of_lt (one_div_nonneg.mpr (zero_lt_one.trans_le ha).le) hTbt.2
  have hb_nonneg : ∀ t ≥ t₀, 0 ≤ b t := fun t ht ↦ hb_pos_t₀.le.trans (hb_mono le_rfl ht ht)
  obtain ⟨δ, hδ, hA6_δ, hlim_q⟩ := exists_tendsto_energyQ hΦ hconv hlsc hne ht₀ hα hβ ha
    hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
    hA9 hIntT hTbt hA6 hsol
  obtain ⟨hbigO_env, _, hint_eps_sub, hint_eps_x, _, _⟩ :=
    fastRates_bigO_and_integrability hΦ hconv hlsc hne ht₀ hα.le hβ ha
      hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
      (condA6_imp_condA6_0 ht₀ hb_nonneg hA6) hA9 hIntT hTbt hsol
  have hint_tb := (fastRates_extra_integrability hΦ hconv hlsc hne ht₀ hα hβ ha
    hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
    hA9 hIntT hTbt hA6 hsol).2.2
  obtain ⟨_, _, hdx_cont, hderiv_x, _, _, _, _, _, _, _, _, _⟩ :=
    isStrongGlobalSolution_derivWithin hsol
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hderiv_x t ht).continuousWithinAt
  have hb_cont := monotoneOn_continuousOn_of_differentiableWithinAt hb_diff
  have hg_cont := continuousOn_moreauGrad_comp hΦ hconv hlsc hlam_pos hlam_diff hx_cont
  have hinner_cont : ContinuousOn (fun t ↦ ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫) (Ici t₀) :=
    hg_cont.inner (hx_cont.sub continuousOn_const)
  have hinner_nn : ∀ t ≥ t₀, 0 ≤ ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫ := fun t ht ↦
    inner_moreauGrad_argmin_nonneg hΦ hconv hlsc (hlam_pos t ht) (x t) hxStar_mem
  have hbβ_nn : ∀ t ≥ t₀, 0 ≤ b t - β / t := fun t ht ↦ by
    have ht_pos : 0 < t := ht₀.trans_le ht
    have htb := mul_b_ge_beta ht₀ hβ hb_mono hTbt ht
    rw [sub_nonneg, div_le_iff₀ ht_pos]; linarith
  set q₀ : ℝ := α - 1 - δ / 2
  have hq₀_pos : 0 < q₀ := by dsimp only [q₀]; linarith [hδ.1, hδ.2, hα]
  have hq₀_ub : q₀ ≤ α - 1 := by dsimp only [q₀]; linarith [hδ.1]
  have ⟨L₀, hL₀⟩ := hlim_q q₀ ⟨by dsimp only [q₀]; linarith [hδ.1], hq₀_ub⟩
  obtain ⟨hac₀, hpre₀, _⟩ := energyQ_ac_and_ae_deriv_le (q := q₀) hΦ hconv hlsc ht₀ hβ ha
    hxStar_mem hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_anti heps_diff hsol
  set T₁ : ℝ := max t₀ (β / (b t₀ - 1 / a))
  have hT₁_ge : t₀ ≤ T₁ := le_max_left _ _
  have hbdd_T₁ : BddBelow (energyQ Φ α β q₀ (optimalValue Φ) lam b eps xStar x dx '' Ici T₁) :=
    (energyQ_bddBelow_on (q := q₀) (xStar := xStar) (x := x) (dx := dx)
      hΦ hconv hlsc hne ht₀ hβ hq₀_pos.le hq₀_ub hlam_pos hb_mono heps_nonneg hTbt).2.mono
      (image_mono (Ici_subset_Ici.mpr hT₁_ge))
  set g_eq3 : ℝ → ℝ :=
    fun t ↦ t * ⟪(b t - β / t) • moreauGrad Φ (lam t) (x t), x t - xStar⟫
  have hg3_loc : ∀ c d, t₀ ≤ c → c ≤ d → IntervalIntegrable g_eq3 volume c d :=
    fun c d hc hcd ↦ by
    have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ici t₀) :=
      continuousOn_inv₀.mono fun t ht ↦ (ht₀.trans_le ht).ne'
    exact intervalIntegrable_of_continuousOn
      (continuousOn_id.mul (((hb_cont.sub (continuousOn_const.mul hinv)).smul hg_cont).inner
        (hx_cont.sub continuousOn_const))) hc hcd
  have hint_q0g3 : IntegrableOn (fun t ↦ q₀ * g_eq3 t) (Ici t₀) := by
    set δ₁ : ℝ := α - 1 - δ
    set h_ub : ℝ → ℝ := fun t ↦ δ₁ * (t * b t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal
      (x t) - optimalValue Φ)) + (1 + q₀ / 2) * (t * eps t * ‖x t‖ ^ 2) +
      (q₀ / 2) * (t * eps t * ‖x t - xStar‖ ^ 2)
    have hh_int : IntegrableOn h_ub (Ici t₀) :=
      ((hint_tb.const_mul δ₁).add (hint_eps_x.const_mul (1 + q₀ / 2))).add
        (hint_eps_sub.const_mul (q₀ / 2))
    refine integrableOn_ae_bound_of_energyQ hT₁_ge hac₀ hbdd_T₁
      (fun c d hc hcd ↦ (hg3_loc c d hc hcd).const_mul q₀) ?_ hh_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht_ge : t₀ ≤ t := hT₁_ge.trans ht
      dsimp only [g_eq3]; rw [real_inner_smul_left]
      exact mul_nonneg hq₀_pos.le
        (mul_nonneg (ht₀.trans_le ht_ge).le (mul_nonneg (hbβ_nn t ht_ge) (hinner_nn t ht_ge)))
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hT₁_ge) hpre₀,
        ae_restrict_mem measurableSet_Ici] with t hle ht
      have ht_ge : t₀ ≤ t := hT₁_ge.trans ht; have ht_pos : 0 < t := ht₀.trans_le ht_ge
      have hA6t := hA6_δ t ht_ge
      have htb_nn : 0 ≤ t * b t := mul_nonneg ht_pos.le (hb_nonneg t ht_ge)
      have hcoeff_phi : 2 * t * b t + t ^ 2 * derivWithin b (Ici t₀) t - β * (q₀ + 2 - α) ≤
          δ₁ * (t * b t) := by
        have hβq : β * (α - 2 - q₀) ≤ β * (α - 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hq₀_pos]) hβ
        have hA6_re : 2 * t * b t + t ^ 2 * derivWithin b (Ici t₀) t + β * (α - 2) ≤
            δ₁ * (t * b t) := by
          dsimp only [δ₁]; linarith [hA6t]
        linarith [hA6_re, hβq, show -(β * (q₀ + 2 - α)) = β * (α - 2 - q₀) by ring]
      have henv_nn : 0 ≤ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ :=
        sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne (hlam_pos t ht_ge) (x t))
      have hp1 := mul_le_mul_of_nonneg_right hcoeff_phi henv_nn
      have hp2 : (q₀ + 1 - α) * t * ‖dx t‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (by dsimp only [q₀]; linarith [hδ.1]) ht_pos.le) (sq_nonneg _)
      have hp3 := mul_nonneg (energyQ_coeff_nonneg_of_condTbt ht₀ hβ hq₀_ub hlam_mono hb_mono hTbt
        t ht).2 (sq_nonneg ‖moreauGrad Φ (lam t) (x t)‖)
      have hp4 : ((4 * t * eps t + 2 * t ^ 2 * derivWithin eps (Ici t₀) t +
          a * β * t ^ 2 * eps t ^ 2) / 4) * ‖x t‖ ^ 2 ≤ (t * eps t) * ‖x t‖ ^ 2 := by
        have hA9t := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t)
          (by linarith [hA9 t ht_ge] : 2 * derivWithin eps (Ici t₀) t + a * β * eps t ^ 2 ≤ 0)
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hyoung_eps : -(q₀ * t * ⟪eps t • x t, x t - xStar⟫) ≤
          (q₀ / 2) * (t * eps t * ‖x t‖ ^ 2) + (q₀ / 2) * (t * eps t * ‖x t - xStar‖ ^ 2) := by
        rw [real_inner_smul_left]
        have hcs : -(⟪x t, x t - xStar⟫) ≤ ‖x t‖ ^ 2 / 2 + ‖x t - xStar‖ ^ 2 / 2 := by
          have hsq : 0 ≤ ‖x t + (x t - xStar)‖ ^ 2 := sq_nonneg _; rw [norm_add_sq_real] at hsq
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hcs
          (mul_nonneg (mul_nonneg hq₀_pos.le ht_pos.le) (heps_nonneg t ht_ge))]
      have hsplit_inner : q₀ * t * ⟪(b t - β / t) • moreauGrad Φ (lam t) (x t) + eps t • x t,
          x t - xStar⟫ = q₀ * g_eq3 t + q₀ * t * ⟪eps t • x t, x t - xStar⟫ := by
        dsimp only [g_eq3]; rw [inner_add_left]; ring
      dsimp only [dx, xStar, h_ub] at hle ⊢; linarith
  have hint_g3 : IntegrableOn g_eq3 (Ici t₀) :=
    IntegrableOn.congr_fun (hint_q0g3.const_mul q₀⁻¹)
      (fun t _ ↦ by field_simp [hq₀_pos.ne']) measurableSet_Ici
  have hint_inner : IntegrableOn (fun t ↦ ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫) (Ici t₀) := by
    set T₂ : ℝ := max t₀ (2 * β / b t₀)
    have hT₂_ge : t₀ ≤ T₂ := le_max_left _ _
    refine integrableOn_Ici_of_tail_le hT₂_ge (fun c d hc hcd ↦
      intervalIntegrable_of_continuousOn hinner_cont hc hcd) ?_
      (hint_g3.const_mul (t₀ * b t₀ / 2)⁻¹)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht_ge : t₀ ≤ t := hT₂_ge.trans ht; have ht_pos : 0 < t := ht₀.trans_le ht_ge
    have h2β : 2 * β ≤ t * b t₀ := (div_le_iff₀ hb_pos_t₀).mp ((le_max_right _ _).trans ht)
    have htb_lb : t₀ * b t₀ / 2 ≤ t * (b t - β / t) := by
      have ht_ne : t ≠ 0 := ht_pos.ne'
      rw [show t * (b t - β / t) = t * b t - β by field_simp]
      nlinarith [hb_mono le_rfl ht_ge ht_ge, mul_le_mul_of_nonneg_left ht_ge hb_pos_t₀.le]
    have hprod : (t₀ * b t₀ / 2) * ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫ ≤ g_eq3 t := by
      dsimp only [g_eq3]; rw [real_inner_smul_left]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right htb_lb (hinner_nn t ht_ge)
    refine ⟨hinner_nn t ht_ge, ?_⟩
    calc ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫
        = (t₀ * b t₀ / 2)⁻¹ * ((t₀ * b t₀ / 2) * ⟪moreauGrad Φ (lam t) (x t), x t - xStar⟫) := by
          field_simp
      _ ≤ (t₀ * b t₀ / 2)⁻¹ * g_eq3 t := mul_le_mul_of_nonneg_left hprod (by positivity)
  set q₁ : ℝ := α - 1 - δ; set q₂ : ℝ := α - 1
  have ⟨L₁e, hL₁e⟩ := hlim_q q₁ ⟨le_rfl, by linarith [hδ.1]⟩
  have ⟨L₂e, hL₂e⟩ := hlim_q q₂ ⟨by linarith [hδ.1], le_rfl⟩
  have htenv_zero := tendsto_t_mul_moreauEnvelope_sub_zero ht₀ ha β hb_mono hTbt hbigO_env
  set k : ℝ → ℝ := fun t ↦ t * ⟪dx t + β • moreauGrad Φ (lam t) (x t), x t - xStar⟫ +
    ((α - 1) / 2) * ‖x t - xStar‖ ^ 2
  have hk_eq : ∀ t, energyQ Φ α β q₁ (optimalValue Φ) lam b eps xStar x dx t -
      energyQ Φ α β q₂ (optimalValue Φ) lam b eps xStar x dx t =
      (-δ) * (-(β * t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) +
        k t) := fun t ↦ by
    dsimp only [k, q₁, q₂]; simp only [energyQ_apply]
    simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm (x t - xStar)]
    ring
  have hk_lim : Tendsto k atTop (𝓝 ((L₁e - L₂e) / (-δ))) := by
    have hdiff_lim := (hL₁e.sub hL₂e).div_const (-δ)
    have hrearr : (fun t ↦ (energyQ Φ α β q₁ (optimalValue Φ) lam b eps xStar x dx t -
        energyQ Φ α β q₂ (optimalValue Φ) lam b eps xStar x dx t) / (-δ) +
        β * (t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ))) = k := by
      ext t; rw [hk_eq t]; have hne_d : δ ≠ 0 := hδ.1.ne'; field_simp [hne_d]; ring
    rw [← hrearr]
    simpa only [mul_zero, add_zero] using hdiff_lim.add (htenv_zero.const_mul β)
  set f_in : ℝ → ℝ := fun s ↦ ⟪moreauGrad Φ (lam s) (x s), x s - xStar⟫
  set r : ℝ → ℝ := fun t ↦ (1 / 2) * ‖x t - xStar‖ ^ 2 + β * ∫ s in t₀..t, f_in s
  set dr : ℝ → ℝ := fun t ↦ ⟪x t - xStar, dx t⟫ + β * f_in t
  have hdr_cont : ContinuousOn dr (Ici t₀) :=
    ((hx_cont.sub continuousOn_const).inner hdx_cont).add (continuousOn_const.mul hinner_cont)
  have hr_deriv : ∀ t ≥ t₀, HasDerivWithinAt r (dr t) (Ici t₀) t := fun t ht ↦ by
    have hx_sub_d : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖x s - xStar‖ ^ 2)
        ⟪x t - xStar, dx t⟫ (Ici t₀) t := by
      simpa only [one_div, inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using
        (((hderiv_x t ht).sub_const xStar).norm_sq.const_mul (1 / 2 : ℝ))
    have hint_d : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, f_in s) (f_in t) (Ici t₀) t := by
      have hf_ab := intervalIntegrable_of_continuousOn hinner_cont le_rfl ht
      rcases eq_or_lt_of_le ht with rfl | ht_gt
      · have hmeas : StronglyMeasurableAtFilter f_in (𝓝[>] t₀) :=
          (hinner_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi t₀
        have hcont_r : ContinuousWithinAt f_in (Ioi t₀) t₀ :=
          (hinner_cont t₀ le_rfl).mono Ioi_subset_Ici_self
        exact intervalIntegral.integral_hasDerivWithinAt_right hf_ab hmeas hcont_r
      · have hmeas : StronglyMeasurableAtFilter f_in (𝓝 t) :=
          (hinner_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_gt
        have hcont_t : ContinuousAt f_in t := (hinner_cont t ht).continuousAt (Ici_mem_nhds ht_gt)
        exact (intervalIntegral.integral_hasDerivAt_right hf_ab hmeas hcont_t).hasDerivWithinAt
    exact hx_sub_d.add (hint_d.const_mul β)
  have hint_lim : Tendsto (fun t ↦ ∫ s in t₀..t, f_in s) atTop (𝓝 (∫ s in Ioi t₀, f_in s)) :=
    intervalIntegral_tendsto_integral_Ioi t₀
      (hint_inner.mono_set Ioi_subset_Ici_self) tendsto_id
  have hr_eq : ∀ t, r t + (t / (α - 1)) * dr t =
      (α - 1)⁻¹ * (k t + β * (α - 1) * ∫ s in t₀..t, f_in s) := fun t ↦ by
    dsimp only [r, dr, k, f_in]; have hα1 : α - 1 ≠ 0 := by linarith
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (dx t)]
    field_simp; ring
  have hr_add_lim : Tendsto (fun t ↦ r t + (t / (α - 1)) * dr t) atTop
      (𝓝 ((α - 1)⁻¹ * ((L₁e - L₂e) / (-δ) + β * (α - 1) * ∫ s in Ioi t₀, f_in s))) :=
    ((hk_lim.add (hint_lim.const_mul (β * (α - 1)))).const_mul (α - 1)⁻¹).congr
      fun t ↦ (hr_eq t).symm
  have hr_lim := tendsto_of_add_div_mul_deriv_tendsto_real ht₀ (by linarith : 0 < α - 1)
    hdr_cont hr_deriv hr_add_lim
  set Lr : ℝ := (α - 1)⁻¹ * ((L₁e - L₂e) / (-δ) + β * (α - 1) * ∫ s in Ioi t₀, f_in s)
  have hnorm_sq_lim : Tendsto (fun t ↦ ‖x t - xStar‖ ^ 2) atTop
      (𝓝 (2 * (Lr - β * ∫ s in Ioi t₀, f_in s))) :=
    ((hr_lim.sub (hint_lim.const_mul β)).const_mul 2).congr fun t ↦ by dsimp only [r]; ring
  have hnorm_lim : Tendsto (fun t ↦ ‖x t - xStar‖) atTop
      (𝓝 (Real.sqrt (2 * (Lr - β * ∫ s in Ioi t₀, f_in s)))) :=
    hnorm_sq_lim.sqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  have hinner_t_lim : Tendsto (fun t ↦ t * ⟪dx t + β • moreauGrad Φ (lam t) (x t), x t - xStar⟫)
      atTop (𝓝 ((L₁e - L₂e) / (-δ) - ((α - 1) / 2) * (2 * (Lr - β * ∫ s in Ioi t₀, f_in s)))) :=
    (hk_lim.sub (hnorm_sq_lim.const_mul ((α - 1) / 2))).congr fun t ↦ by dsimp only [k]; ring
  exact ⟨hint_g3, _, _, hnorm_lim, hinner_t_lim⟩

/-- Main Theorem `Th_1` (Section 3, lines 451–480): under `α > 3` and `\eqref{A_9}`,
`\eqref{integrability_T}`, `\eqref{tbt}`, `\eqref{A_6}`, we have `\eqref{3}`, `ψ_q(t) → 0` for
every `q ∈ [2, α - 1]`, and the five little-`o` convergence rates:
- `Φ_{λ(t)}(x(t)) - Φ^* = o(1 / (t^2 b(t)))`,
- `‖x'(t) + β ∇Φ_{λ(t)}(x(t))‖ = o(1 / t)`,
- `Φ(prox_{λ(t) Φ}(x(t))) - Φ^* = o(1 / (t^2 b(t)))`,
- `‖prox_{λ(t) Φ}(x(t)) - x(t)‖ = o(√λ(t) / (t √b(t)))`,
- `‖∇Φ_{λ(t)}(x(t))‖ = o(1 / (t √(b(t) λ(t))))`. -/
theorem fastRates_littleO {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {t₀ α β a : ℝ} {lam b eps : ℝ → ℝ} {x₀ dx₀ : H} {x : ℝ → H}
    (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 ≤ β) (ha : 1 ≤ a)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_mono : MonotoneOn lam (Ici t₀))
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (hb_mono : MonotoneOn b (Ici t₀))
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (heps_nonneg : ∀ t ≥ t₀, 0 ≤ eps t) (heps_anti : AntitoneOn eps (Ici t₀))
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (hA9 : condA9 t₀ β a eps) (hIntT : condIntT t₀ eps) (hTbt : condTbt t₀ β a b)
    (hA6 : condA6 t₀ α β b)
    (hsol : IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x) :
    let xStar := minNormMinimizer hconv hlsc hne
    let dx := derivWithin x (Ici t₀)
    IntegrableOn
        (fun t ↦ t * ⟪(b t - β / t) • moreauGrad Φ (lam t) (x t), x t - xStar⟫) (Ici t₀) ∧
      (∀ q ∈ Icc 2 (α - 1), Tendsto (psiQ Φ α β q (optimalValue Φ) lam b eps x dx) atTop (𝓝 0)) ∧
      (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) =o[atTop]
        (fun t ↦ 1 / (t ^ 2 * b t)) ∧
      (fun t ↦ ‖dx t + β • moreauGrad Φ (lam t) (x t)‖) =o[atTop] (fun t ↦ 1 / t) ∧
      (fun t ↦ (Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal - optimalValue Φ)
        =o[atTop] (fun t ↦ 1 / (t ^ 2 * b t)) ∧
      (fun t ↦ ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) =o[atTop]
        (fun t ↦ Real.sqrt (lam t) / (t * Real.sqrt (b t))) ∧
      (fun t ↦ ‖moreauGrad Φ (lam t) (x t)‖) =o[atTop]
        (fun t ↦ 1 / (t * Real.sqrt (b t * lam t))) := by
  intro xStar dx
  have hb_pos_t₀ : 0 < b t₀ :=
    lt_of_le_of_lt (one_div_nonneg.mpr (zero_lt_one.trans_le ha).le) hTbt.2
  have hb_nonneg : ∀ t ≥ t₀, 0 ≤ b t := fun t ht ↦ hb_pos_t₀.le.trans (hb_mono le_rfl ht ht)
  obtain ⟨hint_eq3, L₁, L₂, hnorm_lim, hinner_lim⟩ :=
    exists_tendsto_norm_sub_and_inner hΦ hconv hlsc hne ht₀ hα hβ ha
      hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
      hA9 hIntT hTbt hA6 hsol
  obtain ⟨δ, hδ, _, hlim_q⟩ := exists_tendsto_energyQ hΦ hconv hlsc hne ht₀ hα hβ ha
    hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
    hA9 hIntT hTbt hA6 hsol
  have ⟨hbigO_env, _, _, hint_eps_x, _, hint_lam_a'⟩ :=
    fastRates_bigO_and_integrability hΦ hconv hlsc hne ht₀ hα.le hβ ha
      hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
      (condA6_imp_condA6_0 ht₀ hb_nonneg hA6) hA9 hIntT hTbt hsol
  have ⟨_, hint_dx, hint_tb⟩ :=
    fastRates_extra_integrability hΦ hconv hlsc hne ht₀ hα hβ ha
      hlam_pos hlam_mono hlam_diff hb_mono hb_diff heps_nonneg heps_anti heps_diff
      hA9 hIntT hTbt hA6 hsol
  obtain ⟨_, _, hdx_cont, hderiv_x, _, _, _, _, _, _, _, _, _⟩ :=
    isStrongGlobalSolution_derivWithin hsol
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht ↦ (hderiv_x t ht).continuousWithinAt
  have heps_cont := monotoneOn_continuousOn_of_differentiableWithinAt heps_diff
  have hb_cont := monotoneOn_continuousOn_of_differentiableWithinAt hb_diff
  have hg_cont := continuousOn_moreauGrad_comp hΦ hconv hlsc hlam_pos hlam_diff hx_cont
  have henv_cont := continuousOn_moreauEnvelope_sub hΦ hconv hlsc hlam_pos hlam_mono hlam_diff
    hdx_cont hderiv_x (phiStar := optimalValue Φ)
  set q := α - 1; have ⟨LEq, hLEq⟩ := hlim_q q ⟨by linarith [hδ.1], le_rfl⟩
  have hE_psi : ∀ t, energyQ Φ α β q (optimalValue Φ) lam b eps xStar x dx t =
      psiQ Φ α β q (optimalValue Φ) lam b eps x dx t +
        q * t * ⟪dx t + β • moreauGrad Φ (lam t) (x t), x t - xStar⟫ +
        (q * (α - 1) / 2) * ‖x t - xStar‖ ^ 2 := fun t ↦ by
    simp only [energyQ_apply, psiQ_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (x t - xStar)]
    ring
  set Lpsi : ℝ := LEq - q * L₂ - (q * (α - 1) / 2) * L₁ ^ 2
  have hpsi_q_lim : Tendsto (psiQ Φ α β q (optimalValue Φ) lam b eps x dx) atTop (𝓝 Lpsi) :=
    ((hLEq.sub (hinner_lim.const_mul q)).sub
      ((hnorm_lim.pow 2).const_mul (q * (α - 1) / 2))).congr fun t ↦ by rw [hE_psi t]; ring
  have hpsi_nn : ∀ t ≥ t₀, 0 ≤ psiQ Φ α β q (optimalValue Φ) lam b eps x dx t := fun t ht ↦ by
    have ht_pos : 0 < t := ht₀.trans_le ht
    have htb := mul_b_ge_beta ht₀ hβ hb_mono hTbt ht
    have hc1 : 0 ≤ t ^ 2 * b t - β * (q + 2 - α) * t := by
      rw [show q + 2 - α = 1 by dsimp only [q]; ring, mul_one]
      nlinarith [mul_nonneg ht_pos.le (by linarith : 0 ≤ t * b t - β)]
    have henv := sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne
      (hlam_pos t ht) (x t))
    have hc2 : 0 ≤ (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 := by
      have := heps_nonneg t ht; positivity
    have hc3 : 0 ≤ (t ^ 2 / 2) * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2 := by positivity
    rw [psiQ_apply]; linarith [mul_nonneg hc1 henv]
  have hint_vel_sq : IntegrableOn
      (fun t ↦ t * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2) (Ici t₀) := by
    have hloc : ∀ c d, t₀ ≤ c → c ≤ d → IntervalIntegrable
        (fun t ↦ t * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2) volume c d :=
      fun c d hc hcd ↦ intervalIntegrable_of_continuousOn
        (continuousOn_id.mul ((hdx_cont.add (continuousOn_const.smul hg_cont)).norm.pow 2)) hc hcd
    by_cases hβ0 : β = 0
    · subst hβ0
      exact IntegrableOn.congr_fun hint_dx
        (fun t _ ↦ by dsimp only [dx]; simp only [zero_smul, add_zero]) measurableSet_Ici
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      have hba_pos : 0 < b t₀ - 1 / a := sub_pos.mpr hTbt.2
      set T₁ : ℝ := max t₀ (β / (b t₀ - 1 / a))
      set T₃ : ℝ := max T₁ (3 * β / (2 * (b t₀ - 1 / a)))
      have hT₃_ge : t₀ ≤ T₃ := (le_max_left _ _).trans (le_max_left _ _)
      have hint_g : IntegrableOn (fun t ↦ 2 * (t * ‖dx t‖ ^ 2) + (4 : ℝ) *
          (((t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
            β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2))
          (Ici t₀) := (hint_dx.const_mul 2).add ((hint_lam_a' a ha).const_mul 4)
      refine integrableOn_Ici_of_tail_le hT₃_ge hloc ?_ hint_g
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht
      have ht_ge : t₀ ≤ t := (le_max_left _ _).trans ht_T₁
      have ht_pos : 0 < t := ht₀.trans_le ht_ge
      have hcoeff_t := energyQ_coeff_nonneg_of_condTbt (α := α) (q := α - 1) ht₀ hβ le_rfl
        hlam_mono hb_mono hTbt t ht_T₁
      have htb1 : 0 ≤ t ^ 2 * b t - β * t := by
        have := hcoeff_t.1; rw [show α - 1 + 2 - α = 1 by ring, mul_one] at this; exact this
      have h3β : 3 * β / 2 ≤ t * (b t₀ - 1 / a) := by
        have h := (div_le_iff₀ (mul_pos two_pos hba_pos)).mp ((le_max_right _ _).trans ht)
        linarith
      have hbt_sub : 0 ≤ (b t - 1 / a) - (b t₀ - 1 / a) := by
        linarith [hb_mono le_rfl ht_ge ht_ge]
      have hlam_lb : (β ^ 2 * t / 2) ≤ (t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
          β ^ 2 * t + β * t ^ 2 * (b t - 1 / a) := by
        have h1 := mul_nonneg htb1
          (div_nonneg (monotoneOn_derivWithin_nonneg hlam_mono t) zero_le_two)
        have hmul := mul_le_mul_of_nonneg_left h3β (mul_nonneg hβ_pos.le ht_pos.le)
        nlinarith [mul_le_mul_of_nonneg_left hbt_sub (mul_nonneg hβ_pos.le (sq_nonneg t))]
      have hnorm_vel : ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2 ≤
          2 * ‖dx t‖ ^ 2 + 2 * β ^ 2 * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 := by
        have hsq : 0 ≤ ‖dx t - β • moreauGrad Φ (lam t) (x t)‖ ^ 2 := sq_nonneg _
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hβ_pos.le, mul_pow]
        have hsub_sq := norm_sub_sq_real (dx t) (β • moreauGrad Φ (lam t) (x t))
        rw [norm_smul, Real.norm_of_nonneg hβ_pos.le, mul_pow] at hsub_sq
        linarith
      refine ⟨mul_nonneg ht_pos.le (sq_nonneg _), ?_⟩
      have h2β : 2 * β ^ 2 * t * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2 ≤ 4 *
          (((t ^ 2 * b t - β * t) * (derivWithin lam (Ici t₀) t / 2) -
            β ^ 2 * t + β * t ^ 2 * (b t - 1 / a)) * ‖moreauGrad Φ (lam t) (x t)‖ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_right hlam_lb (sq_nonneg ‖moreauGrad Φ (lam t) (x t)‖)]
      nlinarith [mul_le_mul_of_nonneg_left hnorm_vel ht_pos.le]
  have hint_psi_div : IntegrableOn
      (fun t ↦ psiQ Φ α β q (optimalValue Φ) lam b eps x dx t / t) (Ici t₀) := by
    have hloc : ∀ c d, t₀ ≤ c → c ≤ d → IntervalIntegrable
        (fun t ↦ psiQ Φ α β q (optimalValue Φ) lam b eps x dx t / t) volume c d := by
      intro c d hc hcd
      have hpsi_cont : ContinuousOn (psiQ Φ α β q (optimalValue Φ) lam b eps x dx) (Ici t₀) := by
        have hp1 := (((continuousOn_id.pow 2).mul hb_cont).sub
          (continuousOn_const.mul continuousOn_id :
            ContinuousOn (fun t : ℝ ↦ β * (q + 2 - α) * t) (Ici t₀))).mul henv_cont
        have hp2 := (((continuousOn_id.pow 2).mul heps_cont).div_const 2).mul (hx_cont.norm.pow 2)
        have hp3 := ((continuousOn_id.pow 2).div_const 2).mul
          ((hdx_cont.add (hg_cont.const_smul β)).norm.pow 2)
        exact ((hp1.add hp2).add hp3).congr fun t _ ↦ (psiQ_apply ..).symm
      exact intervalIntegrable_of_continuousOn
        (hpsi_cont.div continuousOn_id fun t ht ↦ (ht₀.trans_le ht).ne') hc hcd
    refine integrableOn_Ici_of_tail_le le_rfl hloc ?_
      (((hint_tb.const_mul 2).add (hint_eps_x.const_mul (1 / 2))).add
        (hint_vel_sq.const_mul (1 / 2)))
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have hψ_ub : psiQ Φ α β q (optimalValue Φ) lam b eps x dx t / t ≤
        2 * (t * b t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) +
        (1 / 2) * (t * eps t * ‖x t‖ ^ 2) +
        (1 / 2) * (t * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2) := by
      rw [psiQ_apply, show q + 2 - α = 1 by dsimp only [q]; ring, mul_one, div_le_iff₀ ht_pos]
      have henv := sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne
        (hlam_pos t ht) (x t))
      have hc1_ub : t ^ 2 * b t - β * t ≤ 2 * t ^ 2 * b t := by
        have : 0 ≤ t ^ 2 * b t := mul_nonneg (sq_nonneg t) (hb_nonneg t ht)
        have : 0 ≤ β * t := mul_nonneg hβ ht_pos.le
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hc1_ub henv]
    exact ⟨div_nonneg (hpsi_nn t ht) ht_pos.le, hψ_ub⟩
  have hLpsi_zero : Lpsi = 0 := by
    have hLpsi_nn : 0 ≤ Lpsi := ge_of_tendsto hpsi_q_lim
      ((eventually_ge_atTop t₀).mono fun t ht ↦ hpsi_nn t ht)
    by_contra hne0
    have hLpsi_pos : 0 < Lpsi := lt_of_le_of_ne hLpsi_nn (Ne.symm hne0)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hpsi_q_lim (Lpsi / 2) (half_pos hLpsi_pos)
    set T' : ℝ := max t₀ (max T 1)
    have hT'_pos : 0 < T' :=
      lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
    apply not_integrableOn_Ioi_rpow_of_neg_one_le (a := T') (s := -1) le_rfl
    refine ((hint_psi_div.mono_set (Ici_subset_Ici.mpr (le_max_left _ _))).mono_set
      Ioi_subset_Ici_self).const_mul (2 / Lpsi) |>.mono'
      (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_T' : T' < t := ht; have ht_pos : 0 < t := hT'_pos.trans ht_T'
    have ht_T : T ≤ t := (le_max_left T 1).trans ((le_max_right t₀ _).trans ht_T'.le)
    have hdist := (hT t ht_T).le; rw [Real.dist_eq] at hdist
    have hψ_lb : Lpsi / 2 ≤ psiQ Φ α β q (optimalValue Φ) lam b eps x dx t := by
      linarith [(abs_le.mp hdist).1]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), Real.rpow_neg_one, ← one_div]
    calc 1 / t = (2 / Lpsi) * ((Lpsi / 2) / t) := by field_simp
      _ ≤ (2 / Lpsi) * (psiQ Φ α β q (optimalValue Φ) lam b eps x dx t / t) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hψ_lb ht_pos.le) (by positivity)
  rw [hLpsi_zero] at hpsi_q_lim
  have htenv_zero := tendsto_t_mul_moreauEnvelope_sub_zero ht₀ ha β hb_mono hTbt hbigO_env
  have hpsi_all : ∀ q' ∈ Icc 2 (α - 1),
      Tendsto (psiQ Φ α β q' (optimalValue Φ) lam b eps x dx) atTop (𝓝 0) := fun q' _ ↦ by
    have hdiff : psiQ Φ α β q' (optimalValue Φ) lam b eps x dx = fun t ↦
        psiQ Φ α β q (optimalValue Φ) lam b eps x dx t +
          (β * (q - q')) * (t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) -
            optimalValue Φ)) := by ext t; simp only [psiQ_apply]; ring
    rw [hdiff]
    simpa only [mul_zero, add_zero] using hpsi_q_lim.add (htenv_zero.const_mul (β * (q - q')))
  have ht2b_env_lim : Tendsto (fun t ↦ t ^ 2 * b t *
      (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) atTop (𝓝 0) := by
    have hterm1 : Tendsto (fun t ↦ (t ^ 2 * b t - β * t) *
        (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpsi_q_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop t₀] with t ht
        have ht_pos : 0 < t := ht₀.trans_le ht
        have htb := mul_b_ge_beta ht₀ hβ hb_mono hTbt ht
        have hc1 : 0 ≤ t ^ 2 * b t - β * t := by
          nlinarith [mul_nonneg ht_pos.le (by linarith : 0 ≤ t * b t - β)]
        exact mul_nonneg hc1 (sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne
          (hlam_pos t ht) (x t)))
      · filter_upwards [eventually_ge_atTop t₀] with t ht
        rw [psiQ_apply, show q + 2 - α = 1 by dsimp only [q]; ring, mul_one]
        have h2 : 0 ≤ (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 := by
          have := heps_nonneg t ht; positivity
        have h3 : 0 ≤ (t ^ 2 / 2) * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2 := by positivity
        linarith
    have heq : (fun t ↦ t ^ 2 * b t *
        (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) =
        fun t ↦ (t ^ 2 * b t - β * t) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) +
          β * (t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)) := by
      ext t; ring
    rw [heq]; simpa only [mul_zero, add_zero] using hterm1.add (htenv_zero.const_mul β)
  have hvel_lim : Tendsto (fun t ↦ t * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto
        (fun t ↦ (t ^ 2 / 2) * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpsi_q_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop t₀] with _ _; positivity
      · filter_upwards [eventually_ge_atTop t₀] with t ht
        have ht_pos : 0 < t := ht₀.trans_le ht
        have htb := mul_b_ge_beta ht₀ hβ hb_mono hTbt ht
        have hc1 : 0 ≤ t ^ 2 * b t - β * (q + 2 - α) * t := by
          rw [show q + 2 - α = 1 by dsimp only [q]; ring, mul_one]
          nlinarith [mul_nonneg ht_pos.le (by linarith : 0 ≤ t * b t - β)]
        have henv := sub_nonneg.mpr (optimalValue_le_moreauEnvelope hΦ hconv hlsc hne
          (hlam_pos t ht) (x t))
        have h2 : 0 ≤ (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 := by
          have := heps_nonneg t ht; positivity
        rw [psiQ_apply]; linarith [mul_nonneg hc1 henv]
    have hsq_norm : Tendsto (fun t ↦ (t * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖) ^ 2)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hsq_lim.const_mul 2).congr fun t ↦ by ring
    simpa only [Real.sqrt_zero] using hsq_norm.sqrt.congr'
      ((eventually_ge_atTop t₀).mono fun t ht ↦ Real.sqrt_sq
        (mul_nonneg (ht₀.trans_le ht).le (norm_nonneg _)))
  have hsplit_env : ∀ t ≥ t₀,
      t ^ 2 * b t * (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ) =
        t ^ 2 * b t * ((Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal -
          optimalValue Φ) +
        (t ^ 2 * b t / (2 * lam t)) *
          ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2 := fun t ht ↦ by
    have hlam' : (0 : ℝ≥0) < (lam t).toNNReal := Real.toNNReal_pos.mpr (hlam_pos t ht)
    rw [TauCeti.moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hlam' (x t),
      Real.coe_toNNReal (lam t) (hlam_pos t ht).le, norm_sub_rev (x t)]
    ring
  have hterm_prox_val : Tendsto (fun t ↦ t ^ 2 * b t *
      ((Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal - optimalValue Φ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2b_env_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      have hlam' : (0 : ℝ≥0) < (lam t).toNNReal := Real.toNNReal_pos.mpr (hlam_pos t ht)
      have hge := optimalValue_le_toReal_of_ne_top hΦ hne
        (TauCeti.apply_proximalMap_ne_top hΦ hconv hlsc hlam' (x t))
      exact mul_nonneg (mul_nonneg (sq_nonneg t) (hb_nonneg t ht)) (sub_nonneg.mpr hge)
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [hsplit_env t ht]
      have hnn : 0 ≤ (t ^ 2 * b t / (2 * lam t)) *
          ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2 := by
        have := hlam_pos t ht; have := hb_nonneg t ht; positivity
      linarith
  have hterm_prox_sq : Tendsto (fun t ↦ (t ^ 2 * b t / (2 * lam t)) *
      ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2b_env_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      have := hlam_pos t ht; have := hb_nonneg t ht; positivity
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      have hlam' : (0 : ℝ≥0) < (lam t).toNNReal := Real.toNNReal_pos.mpr (hlam_pos t ht)
      have hge := optimalValue_le_toReal_of_ne_top hΦ hne
        (TauCeti.apply_proximalMap_ne_top hΦ hconv hlsc hlam' (x t))
      have hnn : 0 ≤ t ^ 2 * b t *
          ((Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal - optimalValue Φ) :=
        mul_nonneg (mul_nonneg (sq_nonneg t) (hb_nonneg t ht)) (sub_nonneg.mpr hge)
      rw [hsplit_env t ht]; linarith
  have hlo_env := isLittleO_of_tendsto_div
    (fun t ↦ TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - optimalValue Φ)
    (fun t ↦ 1 / (t ^ 2 * b t))
    (fun t ht ↦ one_div_ne_zero (mul_ne_zero (pow_ne_zero 2 (ht₀.trans_le ht).ne')
      (hb_pos_t₀.trans_le (hb_mono le_rfl ht ht)).ne'))
    (ht2b_env_lim.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
      have ht_pos := ht₀.trans_le ht; have hb_pos := hb_pos_t₀.trans_le (hb_mono le_rfl ht ht)
      field_simp))
  have hlo_vel := isLittleO_of_tendsto_div
    (fun t ↦ ‖dx t + β • moreauGrad Φ (lam t) (x t)‖) (fun t ↦ 1 / t)
    (fun t ht ↦ one_div_ne_zero (ht₀.trans_le ht).ne')
    (hvel_lim.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
      have ht_pos := ht₀.trans_le ht; field_simp))
  have hlo_prox_val := isLittleO_of_tendsto_div
    (fun t ↦ (Φ (TauCeti.proximalMap Φ (lam t).toNNReal (x t))).toReal - optimalValue Φ)
    (fun t ↦ 1 / (t ^ 2 * b t))
    (fun t ht ↦ one_div_ne_zero (mul_ne_zero (pow_ne_zero 2 (ht₀.trans_le ht).ne')
      (hb_pos_t₀.trans_le (hb_mono le_rfl ht ht)).ne'))
    (hterm_prox_val.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
      have ht_pos := ht₀.trans_le ht; have hb_pos := hb_pos_t₀.trans_le (hb_mono le_rfl ht ht)
      field_simp))
  have hprox_norm_lim : Tendsto
      (fun t ↦ (t * Real.sqrt (b t) / Real.sqrt (lam t)) *
        ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun t ↦ ((t * Real.sqrt (b t) / Real.sqrt (lam t)) *
        ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) ^ 2) atTop (𝓝 0) := by
      have h2 := hterm_prox_sq.const_mul 2; rw [mul_zero] at h2
      refine h2.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ ?_)
      have hlam_p := hlam_pos t ht; have hb_nn := hb_nonneg t ht
      dsimp only
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hb_nn, Real.sq_sqrt hlam_p.le]; ring
    simpa only [Real.sqrt_zero] using hsq_lim.sqrt.congr'
      ((eventually_ge_atTop t₀).mono fun t ht ↦ Real.sqrt_sq (mul_nonneg
        (div_nonneg (mul_nonneg (ht₀.trans_le ht).le (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) (norm_nonneg _)))
  have hlo_prox := isLittleO_of_tendsto_div
    (fun t ↦ ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖)
    (fun t ↦ Real.sqrt (lam t) / (t * Real.sqrt (b t)))
    (fun t ht ↦ div_ne_zero (Real.sqrt_pos.mpr (hlam_pos t ht)).ne'
      (mul_ne_zero (ht₀.trans_le ht).ne'
        (Real.sqrt_pos.mpr (hb_pos_t₀.trans_le (hb_mono le_rfl ht ht))).ne'))
    (hprox_norm_lim.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
      have h1 : t * Real.sqrt (b t) ≠ 0 := mul_ne_zero (ht₀.trans_le ht).ne'
        (Real.sqrt_pos.mpr (hb_pos_t₀.trans_le (hb_mono le_rfl ht ht))).ne'
      have h2 : Real.sqrt (lam t) ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos t ht)).ne'
      field_simp))
  have hgrad_lim : Tendsto
      (fun t ↦ t * Real.sqrt (b t * lam t) * ‖moreauGrad Φ (lam t) (x t)‖) atTop (𝓝 0) := by
    refine hprox_norm_lim.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ ?_)
    have hlam_p := hlam_pos t ht; have hb_p := hb_pos_t₀.trans_le (hb_mono le_rfl ht ht)
    have hnorm_g : ‖moreauGrad Φ (lam t) (x t)‖ =
        (lam t)⁻¹ * ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖ := by
      rw [moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hlam_p (x t), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hlam_p.le), norm_sub_rev (x t)]
    have hlam_sq : Real.sqrt (lam t) * Real.sqrt (lam t) = lam t :=
      Real.mul_self_sqrt hlam_p.le
    have hs : Real.sqrt (lam t) ≠ 0 := (Real.sqrt_pos.mpr hlam_p).ne'
    dsimp only
    rw [hnorm_g, Real.sqrt_mul hb_p.le]
    calc t * Real.sqrt (b t) / Real.sqrt (lam t) *
          ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖
        = t * (Real.sqrt (b t) * Real.sqrt (lam t)) *
            ((Real.sqrt (lam t) * Real.sqrt (lam t))⁻¹ *
              ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) := by field_simp
      _ = t * (Real.sqrt (b t) * Real.sqrt (lam t)) *
            ((lam t)⁻¹ * ‖TauCeti.proximalMap Φ (lam t).toNNReal (x t) - x t‖) := by
          rw [hlam_sq]
  have hlo_grad := isLittleO_of_tendsto_div
    (fun t ↦ ‖moreauGrad Φ (lam t) (x t)‖)
    (fun t ↦ 1 / (t * Real.sqrt (b t * lam t)))
    (fun t ht ↦ one_div_ne_zero (mul_ne_zero (ht₀.trans_le ht).ne'
      (Real.sqrt_pos.mpr (mul_pos (hb_pos_t₀.trans_le (hb_mono le_rfl ht ht))
        (hlam_pos t ht))).ne'))
    (hgrad_lim.congr' ((eventually_ge_atTop t₀).mono fun t ht ↦ by
      have hden : t * Real.sqrt (b t * lam t) ≠ 0 := mul_ne_zero (ht₀.trans_le ht).ne'
        (Real.sqrt_pos.mpr (mul_pos (hb_pos_t₀.trans_le (hb_mono le_rfl ht ht))
          (hlam_pos t ht))).ne'
      dsimp only; rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]))
  exact ⟨hint_eq3, hpsi_all, hlo_env, hlo_vel, hlo_prox_val, hlo_prox, hlo_grad⟩

end Th1Section

end Papers.arxiv_2207_12023
