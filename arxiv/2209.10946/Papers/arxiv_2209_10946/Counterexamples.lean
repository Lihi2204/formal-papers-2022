module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, Su Pan, "Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over
   Time-Correlated Nakagami Fading Channels", arXiv:2209.10946 (v2),
   https://arxiv.org/abs/2209.10946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10946.ChannelModel
public import Papers.arxiv_2209_10946.MomentDivergence
public import Papers.arxiv_2209_10946.OutageRepresentation
public import Papers.arxiv_2209_10946.InverseMomentMatching

import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Statement-Discrepancy Counterexamples for Cooperative HARQ-IR Analysis

Formalizes concrete, genuine-carrier counterexamples for the six mathematical discrepancies
identified in `TVT_round2.tex` (`arXiv:2209.10946v2`), under
standard Lean axioms:

1. **Boundary rate `R = 0` (Eq. (15), `\label{eqn:out_rel_def_1}`, line 234)**: with `Y_0^R = 0`,
   `Pr(Y_0^R < 2^0) = 1` whereas `Pr(I_0^R < 0) = 0`, refuting the difference-of-CDFs and
   terminal-round broadcast probability formulas at `R = 0` (`broadcastProb_zero_rate_ne_last`,
   `broadcastProb_zero_rate_ne_sub`).
2. **Nonpositive MGF argument `s ≤ 0` (Eq. (67), `\label{eqn:series_conve}`, lines 749, 758)**:
   for `s = -1` on a valid `bealieuGammaMeasure`, `exp (s * Y_K^D)` is integrable and
   `mgfLowerTerm` is strictly negative (`integrable_exp_neg_one_mul_shiftedSNRProd`,
   `mgfLowerTerm_neg_one_lt_zero`).
3. **Spurious `Γ(m)^K` prefactor (App. B Eq. (72) `\label{eqn_use_int}`, line 788 & §III-A
   Eq. (16) `\label{eqn_inv_mom_def}`, line 264)**: at `m = 3, K = 2`, the Gamma-weighted
   `{}_0F_1` product integral equals `Γ(3) Ψ₂^(2)` rather than `Γ(3)^2 Ψ₂^(2)`, leaving an
   uncancelled `Γ(3)^(2 - 1)` factor in the source quadrature formula
   (`integral_rpow_exp_prod_0F1_ne_gamma_pow`, `gamma_mul_invMomentQuadApprox_ne`).
4. **Spurious `exp(m / Ω)` and `1 / Γ(m)` factors (App. F Eqs. (95), (98) `\label{eqn_exp_log_xl}`,
   lines 394, 1045 & `\label{eqn_exp_log_log_fur}`, lines 396, 1069)**: at `m = 1, Ω = 1`,
   `exp(1 / 1) * Γ(1)⁻¹` differs from `Γ(1)⁻¹` and scales the strictly positive second log-moment
   integral away from its true value (`second_log_moment_prefactor_ne`), while at `m = 3`,
   `Γ(3)⁻¹ ≠ (Γ(3)^2)⁻¹` (`inv_gamma_ne_inv_gamma_sq`).
5. **Missing `ς` factor in `B` (line 484, following Eq. (46) `\label{eqn:epsilon_sq_der_upp}`)**:
   for `ς = exp(1) > 1` (`q = exp(-1)`) and `A = 1`, the source's `B` is strictly smaller than the
   upper-bound prefactor of line 481, so `B * (0 + 1)^2 * ς^(-0) ≤ ε` does not enforce the error
   bound (`degreeSelection_prefactor_lt_upper_bound`).
6. **Theorem 1 literal series-existence (`\label{the:inverse_mom_based1}`, lines 288–297)**: for any
   measurable base density `fb > 0` on `(0, ∞)` (such as the lognormal base density of Eq. (31))
   and any sequence `ξ` whose inverse-power series converges absolutely at some `y₀ ∈ (0, 1)`,
   `fb y * ∑' l, ξ l * y⁻¹ ^ l` cannot equal the density of `Y_K^D` when `1 ≤ K ≤ M`, because
   `Y_K^D > 1` a.s. forces the analytic series to vanish identically on `(1, y₀⁻¹)` and hence on
   `(0, 1)` (`not_exists_analytic_invPow_series_eq_shiftedSNRProd_density`).
-/

public section
noncomputable section
namespace Papers.arxiv_2209_10946

open Filter Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators Topology

/-! ### 1. Boundary Rate `R = 0` in Broadcast Probability Reformulation -/

/-- With `Y_0^R = 0` and `R = 0`, `Pr(Y_0^R < 2^0) = 1` whereas `Pr(I_0^R < 0) = 0` on a valid
1-round `bealieuGammaMeasure`. -/
theorem broadcastProb_zero_rate_ne_last :
    let μ := bealieuGammaMeasure 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ))
    μ.real {γ | relayShiftedSNRProd (1 - 1) γ < (2 : ℝ) ^ (0 : ℝ)} = 1 ∧
      μ.real {γ | relayMutualInfo (1 - 1) γ < (0 : ℝ)} = 0 ∧
      broadcastProb 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) 1 1 0 ≠
        μ.real {γ | relayShiftedSNRProd (1 - 1) γ < (2 : ℝ) ^ (0 : ℝ)} := by
  intro μ
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_bealieuGammaMeasure zero_lt_one (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)
  have h1 : μ.real {γ | relayShiftedSNRProd (1 - 1) γ < (2 : ℝ) ^ (0 : ℝ)} = 1 := by
    rw [show {γ : Fin 1 → ℝ | relayShiftedSNRProd (1 - 1) γ < (2 : ℝ) ^ (0 : ℝ)} = Set.univ by
      ext γ; simp, MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
  have h2 : μ.real {γ | relayMutualInfo (1 - 1) γ < (0 : ℝ)} = 0 := by
    rw [show {γ : Fin 1 → ℝ | relayMutualInfo (1 - 1) γ < (0 : ℝ)} = ∅ by ext γ; simp,
      MeasureTheory.measureReal_def, measure_empty, ENNReal.toReal_zero]
  have h3 : broadcastProb 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) 1 1 0 = 0 := by
    rw [broadcastProb_def, broadcastEvent_def]; simp
  exact ⟨h1, h2, by rw [h1, h3]; norm_num⟩

/-- At `R = 0`, the interior `r = 1 < K = 2` difference-of-CDFs formula fails on a valid 2-round
`bealieuGammaMeasure`. -/
theorem broadcastProb_zero_rate_ne_sub :
    let μ := bealieuGammaMeasure 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ))
    broadcastProb 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) 2 1 0 ≠
      μ.real {γ | relayShiftedSNRProd (1 - 1) γ < (2 : ℝ) ^ (0 : ℝ)} -
        μ.real {γ | relayShiftedSNRProd 1 γ < (2 : ℝ) ^ (0 : ℝ)} := by
  intro μ
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_bealieuGammaMeasure zero_lt_one (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)
  have h0 : broadcastProb 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) 2 1 0 = 0 := by
    rw [broadcastProb_def, broadcastEvent_def, ite_eq_left_iff.mpr (by omega),
      show {γ_SR : Fin 2 → ℝ | relayMutualInfo (1 - 1) γ_SR < 0 ∧
        0 ≤ relayMutualInfo 1 γ_SR} = ∅ by ext γ; simp,
      MeasureTheory.measureReal_def, measure_empty, ENNReal.toReal_zero]
  have h1 : μ.real {γ | relayShiftedSNRProd (1 - 1) γ < (2 : ℝ) ^ (0 : ℝ)} = 1 := by
    rw [show {γ : Fin 2 → ℝ | relayShiftedSNRProd (1 - 1) γ < (2 : ℝ) ^ (0 : ℝ)} = Set.univ by
      ext γ; simp, MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
  have h2 : μ.real {γ | relayShiftedSNRProd 1 γ < (2 : ℝ) ^ (0 : ℝ)} = 0 := by
    have hnull : μ {γ | relayShiftedSNRProd 1 γ < (2 : ℝ) ^ (0 : ℝ)} = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine (measure_mono ?_).trans_eq
        (ae_iff.mp (bealieuGammaMeasure_ae_pos 1 (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 0)))
      rintro γ (hlt : relayShiftedSNRProd 1 γ < (2 : ℝ) ^ (0 : ℝ)) hpos
      rw [relayShiftedSNRProd_of_pos zero_lt_one, shiftedSNRProd_def, Real.rpow_zero] at hlt
      have hfilt : Finset.univ.filter (fun l : Fin 2 ↦ (l : ℕ) < 1) = {⟨0, by omega⟩} := by
        ext l; fin_cases l <;> simp
      rw [hfilt, Finset.prod_singleton] at hlt
      linarith [hpos ⟨0, by omega⟩]
    rw [MeasureTheory.measureReal_def, hnull, ENNReal.toReal_zero]
  rw [h0, h1, h2]; norm_num

/-! ### 2. Nonpositive MGF Argument `s ≤ 0` in Appendix A -/

/-- For `s = -1 ≤ 0`, `exp ((-1) * shiftedSNRProd 2 γ)` is integrable under
`bealieuGammaMeasure`. -/
theorem integrable_exp_neg_one_mul_shiftedSNRProd :
    Integrable (fun γ : Fin 2 → ℝ ↦ Real.exp ((-1 : ℝ) * shiftedSNRProd 2 γ))
      (bealieuGammaMeasure 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ))) :=
  integrable_exp_mul_shiftedSNRProd_of_nonpos 1 (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 0) 2
    (by norm_num)

/-- At `s = -1`, the Appendix A lower-bound term `mgfLowerTerm` at `n = 1` equals `-1 < 0`. -/
theorem mgfLowerTerm_neg_one_lt_zero :
    mgfLowerTerm 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) 2 (-1) 1 = -1 ∧
      mgfLowerTerm 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) 2 (-1) 1 < 0 := by
  have hval : mgfLowerTerm 1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) 2 (-1) 1 = -1 := by
    rw [mgfLowerTerm_def, show (1 : ℝ) + (1 : ℕ) = 2 by norm_num, Real.Gamma_two]
    simp [Real.Gamma_one]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-! ### 3. Spurious `Γ(m)^K` Prefactor in Appendix B Eq. (72) and §III-A Eq. (16) -/

/-- At `m = 3, K = 2`, the Gamma-weighted `{}_0F_1` product integral equals `Γ(3) Ψ₂^(2)` rather
than `Γ(3)^2 Ψ₂^(2)`. -/
theorem integral_rpow_exp_prod_0F1_ne_gamma_pow :
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((3 : ℝ) - 1) * Real.exp (-t) *
        ∏ _i : Fin 2, (Complex.hypergeometric0F1 (3 : ℂ) ((0 : ℂ) * (t : ℂ))).re ≠
      Real.Gamma 3 ^ 2 * lauricellaPsi2 3 (fun _ : Fin 2 ↦ 3) (fun _ ↦ 0) :=
  integral_rpow_exp_prod_hypergeometric0F1_ne_gamma_pow

/-- Retaining an uncancelled `Γ(3)^(2 - 1)` prefactor alters `invMomentQuadApprox` at
`m = 3, K = 2`. -/
theorem gamma_mul_invMomentQuadApprox_ne :
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let ζ : Fin 1 → ℝ := fun _ ↦ 0
    let Ω : Fin 2 → ℝ := fun _ ↦ 1
    let lam : Fin 2 → ℝ := fun _ ↦ 0
    Real.Gamma 3 ^ (2 - 1) * invMomentQuadApprox 3 Ω lam w ζ 1 ≠
      invMomentQuadApprox 3 Ω lam w ζ 1 := by
  intro w ζ Ω lam
  have hg3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hquad : invMomentQuadApprox 3 Ω lam w ζ 1 = 1 / 4 := by
    rw [invMomentQuadApprox_def]
    simp only [w, ζ, Ω, lam, varpi_apply, mul_zero, zero_div, add_zero, inv_one, one_pow, mul_one,
      Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_one]
    rw [show (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 from rfl, lauricellaPsi2_zero, hg3]
    norm_num
  rw [hquad, hg3]; norm_num

/-! ### 4. Spurious `exp(m / Ω)` and `1 / Γ(m)` Factors in Appendix F -/

/-- At `m = 1, Ω = 1`, the prefactor `exp(1 / 1) * Γ(1)⁻¹` differs from `Γ(1)⁻¹`, and multiplying
the strictly positive integral `∫_0^∞ t^{1-1} e^{-t} ln^2(1 + t) dt` by `exp(1 / 1)` refutes
Appendix F Eq. (95). -/
theorem second_log_moment_prefactor_ne :
    Real.exp ((1 : ℝ) / 1) * (Real.Gamma 1)⁻¹ ≠ (Real.Gamma 1)⁻¹ ∧
      Real.exp ((1 : ℝ) / 1) * (Real.Gamma 1)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-t) *
          (Real.log (1 + 1 / 1 * t)) ^ 2 ≠
        ∫ γ : ℝ, (Real.log (1 + γ)) ^ 2 ∂gammaMeasure 1 (1 / 1) := by
  have hpre : Real.exp ((1 : ℝ) / 1) * (Real.Gamma 1)⁻¹ ≠ (Real.Gamma 1)⁻¹ := by
    rw [Real.Gamma_one, inv_one, mul_one, div_one]
    exact ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)
  have heq : ∫ γ : ℝ, (Real.log (1 + γ)) ^ 2 ∂gammaMeasure 1 (1 / 1) =
      (Real.Gamma 1)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-t) *
        (Real.log (1 + 1 / 1 * t)) ^ 2 := by
    rw [div_one, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, Real.one_rpow, one_mul]
    ring
  have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), t ^ ((1 : ℝ) - 1) * Real.exp (-t) *
      (Real.log (1 + 1 / 1 * t)) ^ 2 := by
    let f : ℝ → ℝ := fun t ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-t) * (Real.log (1 + 1 / 1 * t)) ^ 2
    have hf_nn (t : ℝ) : 0 ≤ f t := by
      dsimp only [f]; simp only [sub_self, Real.rpow_zero, one_mul]; positivity
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ ((3 : ℝ) - 1) * Real.exp (-(1 * t))) (Set.Ioi 0) :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num) zero_lt_one
    have hfi : IntegrableOn f (Set.Ioi 0) := by
      refine hdom.mono' (((measurable_id.pow_const _).mul (Real.measurable_exp.comp
        measurable_neg)).mul ((Real.measurable_log.comp (measurable_const.add
        (measurable_const.mul measurable_id))).pow_const 2)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hlog_nn : 0 ≤ Real.log (1 + 1 / 1 * t) := Real.log_nonneg (by linarith)
      have hlog_le : Real.log (1 + 1 / 1 * t) ≤ t := by
        simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 1 / 1 * t)
      rw [Real.norm_of_nonneg (hf_nn t)]
      dsimp only [f]
      calc t ^ ((1 : ℝ) - 1) * Real.exp (-t) * (Real.log (1 + 1 / 1 * t)) ^ 2
          = Real.exp (-t) * (Real.log (1 + 1 / 1 * t)) ^ 2 := by simp
        _ ≤ Real.exp (-t) * t ^ 2 := by gcongr
        _ = t ^ ((3 : ℝ) - 1) * Real.exp (-(1 * t)) := by
            rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae (.of_forall hf_nn) hfi]
    have hsupp : Function.support f ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext t; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
      intro ht
      have hlog_pos : 0 < Real.log (1 + 1 / 1 * t) := Real.log_pos (by linarith)
      dsimp only [f]; positivity
    rw [Measure.restrict_apply' measurableSet_Ioi, hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  refine ⟨hpre, fun hcontra ↦ hpre ?_⟩
  rw [heq] at hcontra
  exact mul_right_cancel₀ hint_pos.ne' hcontra

/-- At `m = 3`, `(Real.Gamma 3)⁻¹ ≠ (Real.Gamma 3 ^ 2)⁻¹`, refuting the uncancelled `Γ(m)/Γ³(m)`
prefactor in Appendix F Eq. (98). -/
theorem inv_gamma_ne_inv_gamma_sq : (Real.Gamma 3)⁻¹ ≠ (Real.Gamma 3 ^ 2)⁻¹ := by
  have hg3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  rw [hg3]; norm_num

/-! ### 5. Missing `ς` Factor in `B` in Section III-B -/

/-- For `q = exp(-1) ∈ (0, 1)` (`ς = exp(1) > 1`) and `A = 1`, the source's `B` (line 484) is
strictly smaller than the true upper-bound prefactor of Eq. (46) (line 481), so `B * (0 + 1)^2 *
q^0 ≤ ε` does not guarantee the Eq. (46) bound. -/
theorem degreeSelection_prefactor_lt_upper_bound :
    let q : ℝ := Real.exp (-1)
    let bText : ℝ := 1 ^ 2 * (q / (1 - q)) * ((1 + q) / (1 - q) ^ 2 + 2 * q / (1 - q) + 1)
    let bUpper : ℝ := 1 ^ 2 * (q / (1 - q)) * ((1 + q) / (1 - q) ^ 2 + 2 / (1 - q) + 1)
    bText < bUpper ∧
      ∃ ε : ℝ, 0 < ε ∧ bText * ((0 : ℝ) + 1) ^ 2 * q ^ (0 : ℕ) ≤ ε ∧
        ¬ (bUpper * ((0 : ℝ) + 1) ^ 2 * q ^ (0 : ℕ) ≤ ε) := by
  intro q bText bUpper
  have hq_pos : 0 < q := Real.exp_pos (-1)
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have hlt : bText < bUpper := by
    dsimp only [bText, bUpper]
    have hmid : 2 * q / (1 - q) < 2 / (1 - q) :=
      div_lt_div_of_pos_right (by linarith) h1q_pos
    have hfac : 0 < 1 ^ 2 * (q / (1 - q)) := mul_pos (by norm_num) (div_pos hq_pos h1q_pos)
    nlinarith
  have hb_pos : 0 < bText := by
    dsimp only [bText]
    have hfac : 0 < 1 ^ 2 * (q / (1 - q)) := mul_pos (by norm_num) (div_pos hq_pos h1q_pos)
    have hsum : 0 < (1 + q) / (1 - q) ^ 2 + 2 * q / (1 - q) + 1 := by positivity
    exact mul_pos hfac hsum
  refine ⟨hlt, (bText + bUpper) / 2, by linarith, ?_, ?_⟩
  · simp only [zero_add, one_pow, mul_one, pow_zero]; linarith
  · simp only [zero_add, one_pow, mul_one, pow_zero]; linarith

/-! ### 6. Theorem 1 Literal Series-Existence Failure for Positive Base Densities -/

/-- For any measurable strictly positive base density `fb` on `(0, ∞)` (in particular any lognormal
density) and any sequence `ξ` whose inverse-power series converges absolutely at some `y₀ ∈ (0, 1)`,
the density `fb y * ∑' l, ξ l * y⁻¹ ^ l` cannot represent the law of `shiftedSNRProd K` for
`1 ≤ K ≤ M`. -/
theorem not_exists_analytic_invPow_series_eq_shiftedSNRProd_density
    {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) {m : ℝ} {Ω lam : Fin M → ℝ}
    (hm : 0 < m) (hΩ : ∀ l, 0 < Ω l) (hlam : ∀ l, |lam l| < 1)
    {fb : ℝ → ℝ} (hfb_meas : Measurable fb) (hfb_pos : ∀ y, 0 < y → 0 < fb y)
    (ξ : ℕ → ℝ) {y₀ : ℝ} (hy₀_pos : 0 < y₀) (hy₀_lt : y₀ < 1)
    (hsum : Summable fun l : ℕ ↦ |ξ l| * y₀⁻¹ ^ l)
    (hf_nn : ∀ y, 0 < y → 0 ≤ fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l) :
    volume.withDensity (fun y : ℝ ↦
        ENNReal.ofReal (if 0 < y then fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l else 0)) ≠
      (bealieuGammaMeasure m Ω lam).map (shiftedSNRProd K) := by
  intro heq
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ ξ
  let r : NNReal := ⟨y₀⁻¹, (inv_pos.mpr hy₀_pos).le⟩
  have hr_gt_one : (1 : ℝ) < (r : ℝ) := one_lt_inv₀ hy₀_pos |>.mpr hy₀_lt
  have hr_pos : (0 : NNReal) < r := by exact_mod_cast inv_pos.mpr hy₀_pos
  have hr_coe : (r : ℝ) = y₀⁻¹ := rfl
  have hr_le : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    simpa only [p, hr_coe, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using hsum
  have hp_pos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hr_pos) hr_le
  have hps : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hp_pos
  have hp_sum_eq (z : ℝ) : p.sum z = ∑' l : ℕ, ξ l * z ^ l := by
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  have hball_sub : Metric.ball (0 : ℝ) (r : ℝ) ⊆ Metric.eball (0 : ℝ) p.radius := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hy₀_pos)).mpr hz) hr_le
  have hanal : AnalyticOnNhd ℝ p.sum (Metric.ball (0 : ℝ) (r : ℝ)) := fun z hz ↦
    hps.analyticAt_of_mem (hball_sub hz)
  have hcont : ContinuousOn p.sum (Metric.ball (0 : ℝ) (r : ℝ)) := hanal.continuousOn
  have hmeas_Ioo : (volume.withDensity (fun y : ℝ ↦
      ENNReal.ofReal (if 0 < y then fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l else 0)))
      (Set.Ioo y₀ 1) = 0 := by
    rw [heq, Measure.map_apply (measurable_shiftedSNRProd K) measurableSet_Ioo]
    rw [← nonpos_iff_eq_zero]
    refine (measure_mono ?_).trans_eq (ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω lam))
    intro γ hγ hpos
    have hge : 1 ≤ shiftedSNRProd K γ := by
      rw [shiftedSNRProd_def]
      simpa using Finset.prod_le_prod₀ (s := Finset.univ.filter fun l : Fin M ↦ (l : ℕ) < K)
        (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) fun l _ ↦ by linarith [hpos l]
    exact not_lt_of_ge hge hγ.2
  have hgm : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (if 0 < y then fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l else 0)) :=
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hfb_meas.mul (Measurable.tsum fun l ↦
        measurable_const.mul (measurable_id.inv.pow_const l)))
      measurable_const).ennreal_ofReal
  rw [withDensity_apply _ measurableSet_Ioo,
    lintegral_eq_zero_iff hgm] at hmeas_Ioo
  have hzero_Ioo : ∀ z ∈ Set.Ioo (1 : ℝ) (r : ℝ), p.sum z = 0 := by
    intro z hz
    by_contra hne
    have hopen : IsOpen (Set.Ioo (1 : ℝ) (r : ℝ) ∩ {x | p.sum x ≠ 0}) := by
      have h1 : IsOpen ((Metric.ball (0 : ℝ) (r : ℝ)) ∩ {x | p.sum x ≠ 0}) :=
        hcont.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne
      have heq_set : Set.Ioo (1 : ℝ) (r : ℝ) ∩ {x | p.sum x ≠ 0} =
          Set.Ioo (1 : ℝ) (r : ℝ) ∩ (Metric.ball (0 : ℝ) (r : ℝ) ∩ {x | p.sum x ≠ 0}) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Metric.mem_ball, dist_zero_right]
        exact ⟨fun ⟨hx, hne'⟩ ↦ ⟨hx, ⟨by rw [Real.norm_of_nonneg (by linarith [hx.1])]; exact hx.2,
          hne'⟩⟩, fun ⟨hx, _, hne'⟩ ↦ ⟨hx, hne'⟩⟩
      rw [heq_set]
      exact isOpen_Ioo.inter h1
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen z ⟨hz, hne⟩
    let a := z - δ / 2
    let b := z + δ / 2
    have hab : a < b := by dsimp [a, b]; linarith
    have ha_gt : 1 < a := by
      have : a ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, Real.dist_eq, show a - z = -(δ / 2) by dsimp [a]; ring, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        linarith
      exact (hδ_sub this).1.1
    have hb_lt : b < (r : ℝ) := by
      have : b ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, Real.dist_eq, show b - z = δ / 2 by dsimp [b]; ring,
          abs_of_pos (half_pos hδ_pos)]
        linarith
      exact (hδ_sub this).1.2
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hinv_sub : Set.Ioo b⁻¹ a⁻¹ ⊆
        Set.Ioo y₀ 1 ∩ {y : ℝ | ENNReal.ofReal (if 0 < y then fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l
          else 0) ≠ 0} := by
      intro y hy
      have hy_pos : 0 < y := lt_trans (inv_pos.mpr hb_pos) hy.1
      have hyinv_mem : y⁻¹ ∈ Set.Ioo a b :=
        ⟨(lt_inv_comm₀ ha_pos hy_pos).mpr hy.2, (inv_lt_comm₀ hy_pos hb_pos).mpr hy.1⟩
      have hyinv_ball : y⁻¹ ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        dsimp only [a, b] at hyinv_mem
        constructor <;> linarith [hyinv_mem.1, hyinv_mem.2]
      have hne_y : p.sum y⁻¹ ≠ 0 := (hδ_sub hyinv_ball).2
      have hprod_pos : 0 < fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l := by
        rw [← hp_sum_eq]
        have hnn := hf_nn y hy_pos
        rw [← hp_sum_eq] at hnn
        exact lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero (hfb_pos y hy_pos).ne' hne_y))
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hy₀_eq : y₀ = (r : ℝ)⁻¹ := by rw [hr_coe, inv_inv]
        rw [hy₀_eq]
        exact lt_trans (inv_strictAnti₀ hb_pos hb_lt) hy.1
      · exact lt_trans hy.2 (inv_lt_one_of_one_lt₀ ha_gt)
      · simp only [Set.mem_ofPred_eq, ite_eq_left hy_pos]
        exact (ENNReal.ofReal_pos.mpr hprod_pos).ne'
    have hmeas_pos : 0 < volume (Set.Ioo b⁻¹ a⁻¹) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (inv_strictAnti₀ ha_pos hab))
    have hmeas_zero : volume (Set.Ioo y₀ 1 ∩ {y : ℝ | ENNReal.ofReal (if 0 < y then
        fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l else 0) ≠ 0}) = 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at hmeas_Ioo
      rw [← nonpos_iff_eq_zero]
      refine (measure_mono ?_).trans_eq (ae_iff.mp hmeas_Ioo)
      intro y ⟨hy1, hy2⟩ hEq
      exact hy2 (hEq hy1)
    exact hmeas_pos.ne' (le_antisymm ((measure_mono hinv_sub).trans_eq hmeas_zero) bot_le)
  let z₀ : ℝ := (1 + (r : ℝ)) / 2
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℝ) (r : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by dsimp [z₀]; linarith)]
    dsimp [z₀]; linarith
  have hfreq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, p.sum z = 0 := by
    have hev : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∈ Set.Ioo (1 : ℝ) (r : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩)
    exact (hev.mono hzero_Ioo).frequently
  have hall_zero : Set.EqOn p.sum 0 (Metric.ball (0 : ℝ) (r : ℝ)) :=
    hanal.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
      hz₀_mem hfreq
  have hmeas_Ioi : (volume.withDensity (fun y : ℝ ↦
      ENNReal.ofReal (if 0 < y then fb y * ∑' l : ℕ, ξ l * y⁻¹ ^ l else 0))) (Set.Ioi 1) = 0 := by
    rw [withDensity_apply _ measurableSet_Ioi]
    refine setLIntegral_eq_zero measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
    have hyinv_ball : y⁻¹ ∈ Metric.ball (0 : ℝ) (r : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (inv_pos.mpr (by linarith)).le]
      exact lt_trans (inv_lt_one_of_one_lt₀ hy) hr_gt_one
    have hz : ∑' l : ℕ, ξ l * y⁻¹ ^ l = 0 := by
      rw [← hp_sum_eq]; exact hall_zero hyinv_ball
    rw [hz]; simp
  have hmap_Ioi : ((bealieuGammaMeasure m Ω lam).map (shiftedSNRProd K)) (Set.Ioi 1) = 1 := by
    have _ : IsProbabilityMeasure (bealieuGammaMeasure m Ω lam) :=
      isProbabilityMeasure_bealieuGammaMeasure hm hΩ hlam
    rw [Measure.map_apply (measurable_shiftedSNRProd K) measurableSet_Ioi]
    have hcompl : (bealieuGammaMeasure m Ω lam)
        ((shiftedSNRProd K ⁻¹' Set.Ioi 1)ᶜ) = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine (measure_mono ?_).trans_eq (ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω lam))
      intro γ hγ hpos
      have hgt : 1 < shiftedSNRProd K γ := by
        rw [shiftedSNRProd_def]
        have hi₀ : (⟨0, by omega⟩ : Fin M) ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < K by omega⟩
        rw [← Finset.mul_prod_erase _ _ hi₀]
        have h1 : 1 < 1 + γ ⟨0, by omega⟩ := by linarith [hpos ⟨0, by omega⟩]
        have h2 : 1 ≤ ∏ l ∈ (Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < K)).erase ⟨0, by omega⟩,
            (1 + γ l) := by
          simpa using Finset.prod_le_prod₀
            (s := (Finset.univ.filter fun l : Fin M ↦ (l : ℕ) < K).erase ⟨0, by omega⟩)
            (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) fun l _ ↦ by linarith [hpos l]
        nlinarith
      exact hγ hgt
    have hadd := measure_add_measure_compl
      (μ := bealieuGammaMeasure m Ω lam)
      (measurable_shiftedSNRProd K (measurableSet_Ioi (a := (1 : ℝ))))
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  rw [heq] at hmeas_Ioi
  exact zero_ne_one (hmeas_Ioi.symm.trans hmap_Ioi)

end Papers.arxiv_2209_10946
end
