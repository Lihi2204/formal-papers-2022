module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundar Ganesh, Fabio Nobile,
   "Gradient-based optimisation of the conditional-value-at-risk using the multi-level Monte
   Carlo method", arXiv:2210.03485, https://arxiv.org/abs/2210.03485, DOI:
   https://doi.org/10.1016/j.jcp.2023.112523. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03485.ProblemFormulation

/-!
# Fréchet Differentiability of the Parametric CVaR Risk Functional (`arXiv:2210.03485`)

Joint Fréchet differentiability of the parametric Rockafellar–Uryasev CVaR functional
$\mathcal{R}(\theta, Q)$ (`sections/ouu_problem_formulation.tex`,
lines 58–71) via $L^p$ overlap convergence and the $l_1 \circ l_2$ excess-loss decomposition
(`sections/appendix.tex`, lines 1–104) of Sundar Ganesh and Fabio
Nobile (`arXiv:2210.03485v4`, *J. Comput. Phys.* 495, 112523, 2023).

* **Appendix A (`\label{lemma:dom_conv}`, `\label{eq:lem_pos}`, `\label{eq:lem_neg}`,
  `\label{eq:two_terms}`)**: `overlap_pos_integral_split`, `lemma_dom_conv_pos`,
  `lemma_dom_conv_neg`.
* **Appendix A (`\label{sec:proof-q-t-diff}`, `\label{eq:limit}`–`\label{eq:t3_bound}`)**:
  `excessLossExpectation`, `excessLossExpectationFDeriv`,
  `opNorm_excessLossExpectationFDeriv_le_one`, `excessLoss_remainder_eq_three_split`,
  `hasFDerivAt_excessLossExpectation`, `excessLossShift`, `excessLossShiftFDeriv`,
  `hasFDerivAt_excessLossShift`, `isAtomFreeRV_excessLossShift`.
* **Section 2 (`\label{thm:q_t_diff}`, `\label{eq:J_frechet}`) & $p = 1$ boundary sharpness**:
  `parametricRisk`, `parametricRisk_eq_comp_excessLoss`, `parametricRisk_eq_rockafellarUryasevObj`,
  `cvarPhi_eq_parametricRisk`, `parametricRiskFDeriv`, `thm_q_t_diff`,
  `not_hasFDerivAt_excessLossExpectation_one`, `not_thm_q_t_diff_at_p_one` (proving that $1 < p <
  \infty$ is required for Hölder's inequality in `\label{eq:t1_bound}`–`\label{eq:t3_bound}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### 1. $L^p$ Markov power-threshold bounds and sign-flip overlap convergence -/

private lemma aemeasurable_zero {P : Measure Ω} : AEMeasurable (fun _ : Ω ↦ (0 : ℝ)) P :=
  aemeasurable_const
private lemma aemeasurable_coeFn_lp {P : Measure Ω} {p : ℝ≥0∞} (f : Lp ℝ p P) :
    AEMeasurable (f : Ω → ℝ) P := (Lp.aestronglyMeasurable f).aemeasurable
private lemma aemeasurable_abs_coeFn_lp {P : Measure Ω} {p : ℝ≥0∞} (f : Lp ℝ p P) :
    AEMeasurable (fun ω ↦ |f ω|) P :=
  continuous_abs.measurable.comp_aemeasurable (aemeasurable_coeFn_lp f)

private lemma nullMeas_pos_overlap {P : Measure Ω} {p : ℝ≥0∞} (Y δY : Lp ℝ p P) :
    NullMeasurableSet {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)} P :=
  (nullMeasurableSet_le aemeasurable_zero (aemeasurable_coeFn_lp Y)).inter
    (nullMeasurableSet_le (aemeasurable_coeFn_lp Y) (aemeasurable_coeFn_lp δY).neg)

private lemma tendsto_norm_rpow_nhds_zero {E : Type*} [SeminormedAddCommGroup E] {r : ℝ}
    (hr : 0 < r) : Tendsto (fun x : E ↦ ‖x‖ ^ r) (𝓝 0) (𝓝 0) := by
  have h0 : Tendsto (fun x : E ↦ ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0 : E)
  simpa only [Function.comp_def, Real.zero_rpow hr.ne'] using
    ((Real.continuous_rpow_const hr.le).tendsto 0).comp h0

private lemma measureReal_abs_ge_le_norm_rpow_mul_rpow_neg {P : Measure Ω} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (X : Lp ℝ p P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |X ω|} ≤ ‖X‖ ^ p.toReal * ε ^ (-p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hmarkov := Lp.mul_meas_ge_le_pow_eNorm' X hp0 hp_top (ENNReal.ofReal ε)
  have hset : {ω | ENNReal.ofReal ε ≤ ‖X ω‖ₑ} = {ω | ε ≤ |X ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, ← ofReal_norm (X ω), Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  rw [hset] at hmarkov
  have hmul : ε ^ p.toReal * P.real {ω | ε ≤ |X ω|} ≤ ‖X‖ ^ p.toReal := by
    have htoReal := ENNReal.toReal_mono (by finiteness) hmarkov
    rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal (norm_nonneg _)] at htoReal
  rw [Real.rpow_neg hε.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hε _)]; linarith

private lemma measureReal_abs_ge_norm_rpow_le {P : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {X : Lp ℝ p P} (hX : X ≠ 0) (β : ℝ) :
    P.real {ω | ‖X‖ ^ β ≤ |X ω|} ≤ ‖X‖ ^ (p.toReal * (1 - β)) := by
  have hnorm_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  calc P.real {ω | ‖X‖ ^ β ≤ |X ω|}
      ≤ ‖X‖ ^ p.toReal * (‖X‖ ^ β) ^ (-p.toReal) :=
        measureReal_abs_ge_le_norm_rpow_mul_rpow_neg hp_top X (Real.rpow_pos_of_pos hnorm_pos β)
    _ = ‖X‖ ^ p.toReal * ‖X‖ ^ (-(β * p.toReal)) := by rw [← Real.rpow_mul hnorm_pos.le, mul_neg]
    _ = ‖X‖ ^ (p.toReal * (1 - β)) := by rw [← Real.rpow_add hnorm_pos]; congr 1; ring

private lemma integrable_indicator_mul_one {P : Measure Ω} [IsFiniteMeasure P] {S B : Set Ω}
    (hS : NullMeasurableSet S P) (hB : NullMeasurableSet B P) :
    Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω * B.indicator (fun _ ↦ (1 : ℝ)) ω) P := by
  have heq : (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω * B.indicator (fun _ ↦ (1 : ℝ)) ω) =
      (S ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h1 : ω ∈ S <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  rw [heq]; exact (integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ (hS.inter hB)

/-- Two-term indicator split of the upper sign-reversal overlap expectation at `‖δY‖ ^ β`. -/
theorem overlap_pos_integral_split {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ≥0∞}
    (Y δY : Lp ℝ p P) (β : ℝ) :
    ∫ ω, Set.indicator {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)} (fun _ ↦ (1 : ℝ)) ω ∂P =
      (∫ ω, Set.indicator {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)} (fun _ ↦ (1 : ℝ)) ω *
          Set.indicator {ω | |δY ω| < ‖δY‖ ^ β} (fun _ ↦ (1 : ℝ)) ω ∂P) +
        ∫ ω, Set.indicator {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)} (fun _ ↦ (1 : ℝ)) ω *
          Set.indicator {ω | ‖δY‖ ^ β ≤ |δY ω|} (fun _ ↦ (1 : ℝ)) ω ∂P := by
  have hS := nullMeas_pos_overlap Y δY
  have hB₁ : NullMeasurableSet {ω | |δY ω| < ‖δY‖ ^ β} P :=
    nullMeasurableSet_lt (aemeasurable_abs_coeFn_lp δY) aemeasurable_const
  have hB₂ : NullMeasurableSet {ω | ‖δY‖ ^ β ≤ |δY ω|} P :=
    nullMeasurableSet_le aemeasurable_const (aemeasurable_abs_coeFn_lp δY)
  rw [← integral_add (integrable_indicator_mul_one hS hB₁) (integrable_indicator_mul_one hS hB₂)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rcases lt_or_ge (|δY ω|) (‖δY‖ ^ β) with hlt | hge
  · simp [hlt, not_le.mpr hlt]
  · simp [not_lt.mpr hge, hge]

private lemma tendsto_integral_indicator_pos_rpow {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Y : Lp ℝ p P} (hY : IsAtomFreeRV P (Y : Ω → ℝ)) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun δY : Lp ℝ p P ↦
      ∫ ω, Set.indicator {ω | 0 ≤ Y ω ∧ Y ω ≤ ‖δY‖ ^ β} (fun _ ↦ (1 : ℝ)) ω ∂P) (𝓝 0) (𝓝 0) := by
  let F : Lp ℝ p P → Ω → ℝ :=
    fun δY ω ↦ Set.indicator {ω | 0 ≤ Y ω ∧ Y ω ≤ ‖δY‖ ^ β} (fun _ ↦ (1 : ℝ)) ω
  have hY_meas := aemeasurable_coeFn_lp Y
  have hF_meas : ∀ᶠ δY in 𝓝 (0 : Lp ℝ p P), AEStronglyMeasurable (F δY) P :=
    Eventually.of_forall fun δY ↦ aestronglyMeasurable_const.indicator₀
      ((nullMeasurableSet_le aemeasurable_zero hY_meas).inter
        (nullMeasurableSet_le hY_meas aemeasurable_const))
  have hF_bound : ∀ᶠ δY in 𝓝 (0 : Lp ℝ p P), ∀ᵐ ω ∂P, ‖F δY ω‖ ≤ 1 :=
    Eventually.of_forall fun δY ↦ ae_of_all _ fun ω ↦ by
      dsimp only [F]; by_cases hω : 0 ≤ Y ω ∧ Y ω ≤ ‖δY‖ ^ β <;> simp [hω]
  have hrpow_tend : Tendsto (fun δY : Lp ℝ p P ↦ ‖δY‖ ^ β) (𝓝 0) (𝓝 0) :=
    tendsto_norm_rpow_nhds_zero hβ
  have hF_lim : ∀ᵐ ω ∂P,
      Tendsto (fun δY ↦ F δY ω) (𝓝 0) (𝓝 (Set.indicator {ω | Y ω = 0} (fun _ ↦ (1 : ℝ)) ω)) := by
    refine ae_of_all _ fun ω ↦ ?_
    rcases lt_trichotomy (Y ω) 0 with hneg | hzero | hpos
    · have hall : ∀ δY : Lp ℝ p P, F δY ω = 0 := fun δY ↦
        Set.indicator_of_notMem (fun (h : 0 ≤ Y ω ∧ Y ω ≤ ‖δY‖ ^ β) ↦ not_le_of_gt hneg h.1) _
      simp [hneg.ne, hall]
    · have hall : ∀ δY : Lp ℝ p P, F δY ω = 1 := fun δY ↦
        Set.indicator_of_mem (s := {ω | 0 ≤ Y ω ∧ Y ω ≤ ‖δY‖ ^ β})
          ⟨hzero.ge, hzero.le.trans (Real.rpow_nonneg (norm_nonneg _) β)⟩ _
      simp [hzero, hall]
    · rw [Set.indicator_of_notMem (by simp [hpos.ne'] : ω ∉ {ω | Y ω = 0})]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hrpow_tend.eventually (gt_mem_nhds hpos)] with δY hlt
      exact (Set.indicator_of_notMem
        (fun (h : 0 ≤ Y ω ∧ Y ω ≤ ‖δY‖ ^ β) ↦ not_lt_of_ge h.2 hlt) _).symm
  have htend := tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    hF_meas hF_bound (integrable_const 1) hF_lim
  rw [integral_indicator₀ (nullMeasurableSet_eq_fun hY_meas aemeasurable_zero), setIntegral_const,
    smul_eq_mul, mul_one, measureReal_def, (isAtomFreeRV_iff_measure_eq_zero hY_meas).mp hY 0,
    ENNReal.toReal_zero] at htend
  exact htend

/-- Upper sign-reversal overlap convergence in $L^p$ (`1 ≤ p < ∞`) for atom-free `Y`. -/
theorem lemma_dom_conv_pos {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {Y : Lp ℝ p P} (hY : IsAtomFreeRV P (Y : Ω → ℝ)) :
    Tendsto (fun δY : Lp ℝ p P ↦ P.real {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)}) (𝓝 0) (𝓝 0) := by
  let β : ℝ := 1 / 2; let γ : ℝ := p.toReal * (1 - β)
  have hγ_pos : 0 < γ :=
    mul_pos (ENNReal.toReal_pos (zero_lt_one.trans_le hp.out).ne' hp_top) (by norm_num [β])
  have hY_meas := aemeasurable_coeFn_lp Y
  have h_upper : ∀ δY : Lp ℝ p P, P.real {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)} ≤
      (∫ ω, Set.indicator {ω | 0 ≤ Y ω ∧ Y ω ≤ ‖δY‖ ^ β} (fun _ ↦ (1 : ℝ)) ω ∂P) +
        ‖δY‖ ^ γ := fun δY ↦ by
    by_cases hδ0 : δY = 0
    · subst hδ0
      have hae0 : ({ω | 0 ≤ Y ω ∧ Y ω ≤ -((0 : Lp ℝ p P) ω)} : Set Ω) =ᵐ[P] {ω | Y ω = 0} := by
        filter_upwards [Lp.coeFn_zero ℝ p P] with ω hω
        simp only [Pi.zero_apply] at hω
        simp only [hω, neg_zero]
        exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
      rw [measureReal_congr hae0, measureReal_def,
        (isAtomFreeRV_iff_measure_eq_zero hY_meas).mp hY 0, ENNReal.toReal_zero, norm_zero,
        Real.zero_rpow hγ_pos.ne', add_zero]
      exact integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    · set S : Set Ω := {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)}
      set B₁ : Set Ω := {ω | |δY ω| < ‖δY‖ ^ β}; set B₂ : Set Ω := {ω | ‖δY‖ ^ β ≤ |δY ω|}
      have hS := nullMeas_pos_overlap Y δY
      have hB₁ : NullMeasurableSet B₁ P :=
        nullMeasurableSet_lt (aemeasurable_abs_coeFn_lp δY) aemeasurable_const
      have hB₂ : NullMeasurableSet B₂ P :=
        nullMeasurableSet_le aemeasurable_const (aemeasurable_abs_coeFn_lp δY)
      have h_b1 : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * B₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤
          ∫ ω, Set.indicator {ω | 0 ≤ Y ω ∧ Y ω ≤ ‖δY‖ ^ β} (fun _ ↦ (1 : ℝ)) ω ∂P := by
        refine integral_mono (integrable_indicator_mul_one hS hB₁)
          ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀
            ((nullMeasurableSet_le aemeasurable_zero hY_meas).inter
              (nullMeasurableSet_le hY_meas aemeasurable_const))) fun ω ↦ ?_
        by_cases hm : ω ∈ S ∧ ω ∈ B₁
        · have hsub : ω ∈ {ω | 0 ≤ Y ω ∧ Y ω ≤ ‖δY‖ ^ β} :=
            ⟨hm.1.1, (hm.1.2.trans (neg_le_abs _)).trans hm.2.le⟩
          rw [Set.indicator_of_mem hm.1, Set.indicator_of_mem hm.2, Set.indicator_of_mem hsub,
            mul_one]
        · have h0 : S.indicator (fun _ ↦ (1 : ℝ)) ω * B₁.indicator (fun _ ↦ (1 : ℝ)) ω = 0 := by
            by_cases hs : ω ∈ S
            · rw [Set.indicator_of_notMem (fun hb ↦ hm ⟨hs, hb⟩), mul_zero]
            · rw [Set.indicator_of_notMem hs, zero_mul]
          rw [h0]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
      have h_b2 : ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω * B₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂P ≤
          ‖δY‖ ^ γ := by
        refine (integral_mono (integrable_indicator_mul_one hS hB₂)
          ((integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ hB₂) fun ω ↦ by
            by_cases hb : ω ∈ B₂
            · by_cases hs : ω ∈ S <;> simp [S, hs, hb]
            · simp [hb]).trans ?_
        rw [integral_indicator₀ hB₂, setIntegral_const, smul_eq_mul, mul_one]
        exact measureReal_abs_ge_norm_rpow_le hp_top hδ0 β
      have h_eq_int : P.real S = ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_one]
      rw [h_eq_int, overlap_pos_integral_split Y δY β]; exact add_le_add h_b1 h_b2
  have ht1 := tendsto_integral_indicator_pos_rpow hY (by norm_num : (0 : ℝ) < β)
  have ht2 : Tendsto (fun δY : Lp ℝ p P ↦ ‖δY‖ ^ γ) (𝓝 0) (𝓝 0) :=
    tendsto_norm_rpow_nhds_zero hγ_pos
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using ht1.add ht2) (fun _ ↦ measureReal_nonneg) h_upper

private lemma isAtomFreeRV_neg_lp {P : Measure Ω} {p : ℝ≥0∞} {Y : Lp ℝ p P}
    (hY : IsAtomFreeRV P (Y : Ω → ℝ)) : IsAtomFreeRV P ((-Y : Lp ℝ p P) : Ω → ℝ) := by
  have hY_meas := aemeasurable_coeFn_lp Y
  refine ((isAtomFreeRV_iff_measure_eq_zero hY_meas.neg).mpr fun c ↦ ?_).congr_ae
    (Lp.coeFn_neg Y).symm
  have hpre : {ω | -(Y ω) = c} = {ω | Y ω = -c} := by ext ω; simp [neg_eq_iff_eq_neg]
  change P {ω | -(Y ω) = c} = 0; rw [hpre]
  exact (isAtomFreeRV_iff_measure_eq_zero hY_meas).mp hY (-c)

/-- Lower sign-reversal overlap convergence in $L^p$ (`1 ≤ p < ∞`) for atom-free `Y`. -/
theorem lemma_dom_conv_neg {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) {Y : Lp ℝ p P} (hY : IsAtomFreeRV P (Y : Ω → ℝ)) :
    Tendsto (fun δY : Lp ℝ p P ↦ P.real {ω | -(δY ω) ≤ Y ω ∧ Y ω ≤ 0}) (𝓝 0) (𝓝 0) := by
  have hneg_tend : Tendsto (fun δY : Lp ℝ p P ↦ -δY) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : Lp ℝ p P)
  refine ((lemma_dom_conv_pos hp_top (isAtomFreeRV_neg_lp hY)).comp hneg_tend).congr fun δY ↦ ?_
  dsimp only [Function.comp_apply]; refine measureReal_congr ?_
  filter_upwards [Lp.coeFn_neg Y, Lp.coeFn_neg δY] with ω hYω hδYω
  simp only [Pi.neg_apply] at hYω hδYω
  simp only [hYω, hδYω, neg_neg]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-! ### 2. Excess-loss expectation $l_1$, shift map $l_2$, and $T_1, T_2, T_3$ Hölder bounds -/

/-- Excess-loss expectation $l_1(Y) = \mathbb{E}[Y^+]$ on `Lp ℝ p P`. -/
def excessLossExpectation (P : Measure Ω) {p : ℝ≥0∞} (Y : Lp ℝ p P) : ℝ := ∫ ω, max (Y ω) 0 ∂P

lemma excessLossExpectation_def (P : Measure Ω) (p : ℝ≥0∞) :
    (excessLossExpectation P : Lp ℝ p P → ℝ) = fun Y ↦ ∫ ω, max (Y ω) 0 ∂P := by rfl

@[simp, grind =] lemma excessLossExpectation_apply (P : Measure Ω) {p : ℝ≥0∞} (Y : Lp ℝ p P) :
    excessLossExpectation P Y = ∫ ω, max (Y ω) 0 ∂P := by rfl

private lemma integrable_coeFn_lp {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (f : Lp ℝ p P) : Integrable (f : Ω → ℝ) P := (Lp.memLp f).integrable hp.out
private lemma integrable_max_zero_lp {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (f : Lp ℝ p P) : Integrable (fun ω ↦ max (f ω) 0) P :=
  (integrable_coeFn_lp f).sup (integrable_zero Ω ℝ P)
private lemma integral_sub_sub {P : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) :
    (∫ ω, f ω ∂P) - (∫ ω, g ω ∂P) - ∫ ω, h ω ∂P = ∫ ω, (f ω - g ω - h ω) ∂P := by
  rw [(integral_sub hf hg).symm]; exact (integral_sub (hf.sub hg) hh).symm
private lemma integral_add_sub {P : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) :
    (∫ ω, f ω ∂P) + (∫ ω, g ω ∂P) - ∫ ω, h ω ∂P = ∫ ω, (f ω + g ω - h ω) ∂P := by
  rw [(integral_add hf hg).symm]; exact (integral_sub (hf.add hg) hh).symm

private lemma integral_norm_lp_le_norm {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (f : Lp ℝ p P) : ∫ ω, ‖f ω‖ ∂P ≤ ‖f‖ := by
  have hint : Integrable (fun ω ↦ ‖f ω‖) P := (integrable_coeFn_lp f).norm
  have htoReal : ∫ ω, ‖f ω‖ ∂P = (eLpNorm (f : Ω → ℝ) 1 P).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
        hint.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun ω ↦ ?_; rw [← ofReal_norm]
  rw [htoReal, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le Fact.out)

private def indicatorIntegralLM (P : Measure Ω) [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : Set Ω} (hs : NullMeasurableSet s P) : Lp ℝ p P →ₗ[ℝ] ℝ where
  toFun δY := ∫ ω, s.indicator (δY : Ω → ℝ) ω ∂P
  map_add' f g := by
    have hae : s.indicator (⇑(f + g)) =ᵐ[P] fun ω ↦ s.indicator ⇑f ω + s.indicator ⇑g ω := by
      filter_upwards [Lp.coeFn_add f g] with ω hω
      by_cases hωs : ω ∈ s
      · simp only [Set.indicator_of_mem hωs]; exact hω
      · simp only [Set.indicator_of_notMem hωs, add_zero]
    rw [integral_congr_ae hae, integral_add
      ((integrable_coeFn_lp f).integrableOn.integrable_indicator₀ hs)
      ((integrable_coeFn_lp g).integrableOn.integrable_indicator₀ hs)]
  map_smul' c f := by
    have hae : s.indicator (⇑(c • f)) =ᵐ[P] fun ω ↦ c • s.indicator ⇑f ω := by
      filter_upwards [Lp.coeFn_smul c f] with ω hω
      by_cases hωs : ω ∈ s
      · simp only [Set.indicator_of_mem hωs]; exact hω
      · simp only [Set.indicator_of_notMem hωs, smul_zero]
    rw [integral_congr_ae hae, integral_smul, RingHom.id_apply, smul_eq_mul]

private def indicatorIntegralCLM (P : Measure Ω) [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : Set Ω} (hs : NullMeasurableSet s P) : Lp ℝ p P →L[ℝ] ℝ :=
  (indicatorIntegralLM P hs).mkContinuous 1 fun δY ↦ by
    simp only [indicatorIntegralLM, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono ((integrable_coeFn_lp δY).integrableOn.integrable_indicator₀ hs).norm
        (integrable_coeFn_lp δY).norm fun _ ↦ norm_indicator_le_norm_self _ _).trans
        (integral_norm_lp_le_norm δY))
private lemma indicatorIntegralCLM_apply (P : Measure Ω) [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : Set Ω} (hs : NullMeasurableSet s P) (δY : Lp ℝ p P) :
    indicatorIntegralCLM P hs δY = ∫ ω, s.indicator (δY : Ω → ℝ) ω ∂P := by rfl
private lemma opNorm_indicatorIntegralCLM_le_one (P : Measure Ω) [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : Set Ω} (hs : NullMeasurableSet s P) :
    ‖indicatorIntegralCLM (p := p) P hs‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le (indicatorIntegralLM (p := p) P hs) zero_le_one _

/-- Continuous linear Fréchet derivative `δY ↦ ∫ ω, Set.indicator {ω | 0 ≤ Y ω} δY ω ∂P`. -/
def excessLossExpectationFDeriv (P : Measure Ω) [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (Y : Lp ℝ p P) : Lp ℝ p P →L[ℝ] ℝ :=
  indicatorIntegralCLM P (nullMeasurableSet_le aemeasurable_zero (aemeasurable_coeFn_lp Y))

@[simp, grind =] lemma excessLossExpectationFDeriv_apply (P : Measure Ω) [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Y δY : Lp ℝ p P) :
    excessLossExpectationFDeriv P Y δY = ∫ ω, Set.indicator {ω | 0 ≤ Y ω} (δY : Ω → ℝ) ω ∂P := by
  rfl

/-- Operator norm bound `‖excessLossExpectationFDeriv P Y‖ ≤ 1` for `1 ≤ p`. -/
theorem opNorm_excessLossExpectationFDeriv_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Y : Lp ℝ p P) : ‖excessLossExpectationFDeriv P Y‖ ≤ 1 :=
  opNorm_indicatorIntegralCLM_le_one P _

/-- Three-region decomposition of the Fréchet remainder of `excessLossExpectation`. -/
theorem excessLoss_remainder_eq_three_split {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (Y δY : Lp ℝ p P) :
    excessLossExpectation P (Y + δY) - excessLossExpectation P Y -
        excessLossExpectationFDeriv P Y δY =
      (∫ ω, (Set.indicator {ω | 0 ≤ Y ω + δY ω ∧ 0 ≤ Y ω} (δY : Ω → ℝ) ω -
          Set.indicator {ω | 0 ≤ Y ω} (δY : Ω → ℝ) ω) ∂P) +
        (∫ ω, Set.indicator {ω | 0 ≤ Y ω + δY ω ∧ Y ω < 0} (fun ω' ↦ Y ω' + δY ω') ω ∂P) -
        ∫ ω, Set.indicator {ω | Y ω + δY ω < 0 ∧ 0 ≤ Y ω} (Y : Ω → ℝ) ω ∂P := by
  have hY_meas := aemeasurable_coeFn_lp Y; have hsum_meas := hY_meas.add (aemeasurable_coeFn_lp δY)
  have hA₀ : NullMeasurableSet {ω | 0 ≤ Y ω} P := nullMeasurableSet_le aemeasurable_zero hY_meas
  have hA₁ : NullMeasurableSet {ω | 0 ≤ Y ω + δY ω ∧ 0 ≤ Y ω} P :=
    (nullMeasurableSet_le aemeasurable_zero hsum_meas).inter hA₀
  have hA₂ : NullMeasurableSet {ω | 0 ≤ Y ω + δY ω ∧ Y ω < 0} P :=
    (nullMeasurableSet_le aemeasurable_zero hsum_meas).inter
      (nullMeasurableSet_lt hY_meas aemeasurable_zero)
  have hA₃ : NullMeasurableSet {ω | Y ω + δY ω < 0 ∧ 0 ≤ Y ω} P :=
    (nullMeasurableSet_lt hsum_meas aemeasurable_zero).inter hA₀
  have hi_add : excessLossExpectation P (Y + δY) = ∫ ω, max (Y ω + δY ω) 0 ∂P := by
    rw [excessLossExpectation_apply]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add Y δY] with ω hω; rw [hω, Pi.add_apply]
  have hint_m1 : Integrable (fun ω ↦ max (Y ω + δY ω) 0) P :=
    ((integrable_coeFn_lp Y).add (integrable_coeFn_lp δY)).sup (integrable_zero Ω ℝ P)
  have hint_i0 : Integrable (Set.indicator {ω | 0 ≤ Y ω} (δY : Ω → ℝ)) P :=
    (integrable_coeFn_lp δY).integrableOn.integrable_indicator₀ hA₀
  have hint_t1 : Integrable (fun ω ↦
      Set.indicator {ω | 0 ≤ Y ω + δY ω ∧ 0 ≤ Y ω} (δY : Ω → ℝ) ω -
        Set.indicator {ω | 0 ≤ Y ω} (δY : Ω → ℝ) ω) P :=
    ((integrable_coeFn_lp δY).integrableOn.integrable_indicator₀ hA₁).sub hint_i0
  have hint_t2 : Integrable
      (Set.indicator {ω | 0 ≤ Y ω + δY ω ∧ Y ω < 0} (fun ω' ↦ Y ω' + δY ω')) P :=
    ((integrable_coeFn_lp Y).add (integrable_coeFn_lp δY)).integrableOn.integrable_indicator₀ hA₂
  have hint_t3 : Integrable (Set.indicator {ω | Y ω + δY ω < 0 ∧ 0 ≤ Y ω} (Y : Ω → ℝ)) P :=
    (integrable_coeFn_lp Y).integrableOn.integrable_indicator₀ hA₃
  rw [hi_add, excessLossExpectation_apply, excessLossExpectationFDeriv_apply,
    integral_sub_sub hint_m1 (integrable_max_zero_lp Y) hint_i0,
    integral_add_sub hint_t1 hint_t2 hint_t3]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hy : 0 ≤ Y ω <;> by_cases hyd : 0 ≤ Y ω + δY ω
  · simp [hy, hyd, not_lt_of_ge hy, not_lt_of_ge hyd]
  · have hlt := not_le.mp hyd
    simp only [hy, hyd, hlt, and_true, false_and, ↓reduceIte, max_eq_left hy, max_eq_right hlt.le]
    ring
  · have hy_lt := not_le.mp hy; simp [hy, hyd, hy_lt, max_eq_right hy_lt.le]
  · simp [hy, hyd, max_eq_right (not_le.mp hy).le, max_eq_right (not_le.mp hyd).le]

private lemma set_indicator_holder_bound {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (f : Lp ℝ p P) {s : Set Ω} (hs : NullMeasurableSet s P) :
    ∫ ω, s.indicator (fun ω ↦ |f ω|) ω ∂P ≤
      ‖f‖ * (P.real s) ^ (1 / Real.conjExponent p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpq : p.toReal.HolderConjugate (Real.conjExponent p.toReal) :=
    Real.HolderConjugate.conjExponent hp_real
  have hind_mem : MemLp (s.indicator (fun _ ↦ (1 : ℝ)))
      (ENNReal.ofReal (Real.conjExponent p.toReal)) P :=
    memLp_indicator_const _ hs 1 (Or.inr (measure_ne_top P s))
  have hf_mem : MemLp (fun ω ↦ |f ω|) (ENNReal.ofReal p.toReal) P := by
    rw [ENNReal.ofReal_toReal hp_top]; simpa only [Real.norm_eq_abs] using (Lp.memLp f).norm
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
    (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (ae_of_all _ fun ω ↦ abs_nonneg (f ω)) hind_mem hf_mem
  have hprod : (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω * |f ω|) =
      s.indicator (fun ω ↦ |f ω|) := by ext ω; by_cases hω : ω ∈ s <;> simp [hω]
  have hpow_ind : (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω ^ Real.conjExponent p.toReal) =
      s.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [hω, Real.zero_rpow hpq.symm.pos.ne']
  have hint_ind : ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real s := by
    rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one]
  have hnorm_f : (∫ ω, |f ω| ^ p.toReal ∂P) ^ (1 / p.toReal) = ‖f‖ := by
    have hf_rpow := (Lp.memLp f).integrable_norm_rpow hp0 hp_top
    have hcongr : (∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ p.toReal) ∂P) = ∫⁻ ω, ‖f ω‖ₑ ^ p.toReal ∂P :=
      lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.pos.le]
    have hlt_top := (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top
      (Lp.eLpNorm_lt_top f)).ne
    have hlint : ENNReal.ofReal (∫ ω, ‖f ω‖ ^ p.toReal ∂P) = ∫⁻ ω, ‖f ω‖ₑ ^ p.toReal ∂P := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
        hf_rpow.aestronglyMeasurable, hcongr, ENNReal.ofReal_toReal hlt_top]
    rw [Lp.norm_def, eLpNorm_eq_eLpNorm' hp0 hp_top (Lp.aestronglyMeasurable f),
      eLpNorm'_eq_lintegral_eNorm, ← hlint, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
    simp only [Real.norm_eq_abs]
  rw [hprod, hpow_ind, hint_ind, hnorm_f, mul_comm] at hhold; exact hhold

private lemma abs_integral_le_holder_of_le_indicator {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) {g : Ω → ℝ} (hg : Integrable g P)
    (δY : Lp ℝ p P) {S : Set Ω} (hS : NullMeasurableSet S P)
    (hpt : ∀ ω, |g ω| ≤ S.indicator (fun ω' ↦ |δY ω'|) ω) :
    |∫ ω, g ω ∂P| ≤ ‖δY‖ * (P.real S) ^ (1 / Real.conjExponent p.toReal) :=
  abs_integral_le_integral_abs.trans ((integral_mono hg.abs
    ((integrable_coeFn_lp δY).abs.integrableOn.integrable_indicator₀ hS) hpt).trans
    (set_indicator_holder_bound hp1 hp_top δY hS))

private lemma excessLoss_term1_bound {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (Y δY : Lp ℝ p P) :
    |∫ ω, (Set.indicator {ω | 0 ≤ Y ω + δY ω ∧ 0 ≤ Y ω} (δY : Ω → ℝ) ω -
        Set.indicator {ω | 0 ≤ Y ω} (δY : Ω → ℝ) ω) ∂P| ≤
      ‖δY‖ * (P.real {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)}) ^ (1 / Real.conjExponent p.toReal) := by
  have hY_meas := aemeasurable_coeFn_lp Y
  have hA₀ : NullMeasurableSet {ω | 0 ≤ Y ω} P := nullMeasurableSet_le aemeasurable_zero hY_meas
  have hA₁ : NullMeasurableSet {ω | 0 ≤ Y ω + δY ω ∧ 0 ≤ Y ω} P :=
    (nullMeasurableSet_le aemeasurable_zero (hY_meas.add (aemeasurable_coeFn_lp δY))).inter hA₀
  refine abs_integral_le_holder_of_le_indicator hp1 hp_top
    (((integrable_coeFn_lp δY).integrableOn.integrable_indicator₀ hA₁).sub
      ((integrable_coeFn_lp δY).integrableOn.integrable_indicator₀ hA₀))
    δY (nullMeas_pos_overlap Y δY) fun ω ↦ ?_
  dsimp only [Pi.sub_apply]
  by_cases hy : 0 ≤ Y ω <;> by_cases hyd : 0 ≤ Y ω + δY ω
  · have hm1 : ω ∈ {ω | 0 ≤ Y ω + δY ω ∧ 0 ≤ Y ω} := ⟨hyd, hy⟩
    rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hy, sub_self, abs_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω
  · have hm1 : ω ∉ {ω | 0 ≤ Y ω + δY ω ∧ 0 ≤ Y ω} := fun h ↦ hyd h.1
    have hs1 : ω ∈ {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)} := ⟨hy, by linarith [not_le.mp hyd]⟩
    rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hy, Set.indicator_of_mem hs1, zero_sub,
      abs_neg]
  all_goals
    have hm1 : ω ∉ {ω | 0 ≤ Y ω + δY ω ∧ 0 ≤ Y ω} := fun h ↦ hy h.2
    rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hy, sub_self, abs_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω

private lemma excessLoss_term2_bound {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (Y δY : Lp ℝ p P) :
    |∫ ω, Set.indicator {ω | 0 ≤ Y ω + δY ω ∧ Y ω < 0} (fun ω' ↦ Y ω' + δY ω') ω ∂P| ≤
      ‖δY‖ * (P.real {ω | -(δY ω) ≤ Y ω ∧ Y ω ≤ 0}) ^ (1 / Real.conjExponent p.toReal) := by
  have hY_meas := aemeasurable_coeFn_lp Y; have hd_meas := aemeasurable_coeFn_lp δY
  have hA₂ : NullMeasurableSet {ω | 0 ≤ Y ω + δY ω ∧ Y ω < 0} P :=
    (nullMeasurableSet_le aemeasurable_zero (hY_meas.add hd_meas)).inter
      (nullMeasurableSet_lt hY_meas aemeasurable_zero)
  refine abs_integral_le_holder_of_le_indicator hp1 hp_top
    ((show Integrable (fun ω' ↦ Y ω' + δY ω') P from
      (integrable_coeFn_lp Y).add (integrable_coeFn_lp δY)).integrableOn.integrable_indicator₀ hA₂)
    δY ((nullMeasurableSet_le hd_meas.neg hY_meas).inter
      (nullMeasurableSet_le hY_meas aemeasurable_zero) :
        NullMeasurableSet {ω | -(δY ω) ≤ Y ω ∧ Y ω ≤ 0} P) fun ω ↦ ?_
  by_cases hm : ω ∈ {ω | 0 ≤ Y ω + δY ω ∧ Y ω < 0}
  · have hs2 : ω ∈ {ω | -(δY ω) ≤ Y ω ∧ Y ω ≤ 0} := ⟨by linarith [hm.1], hm.2.le⟩
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hs2, abs_of_nonneg hm.1]
    exact (by linarith [hm.2] : Y ω + δY ω ≤ δY ω).trans (le_abs_self _)
  · rw [Set.indicator_of_notMem hm, abs_zero]; exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω

private lemma excessLoss_term3_bound {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) (Y δY : Lp ℝ p P) :
    |∫ ω, Set.indicator {ω | Y ω + δY ω < 0 ∧ 0 ≤ Y ω} (Y : Ω → ℝ) ω ∂P| ≤
      ‖δY‖ * (P.real {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)}) ^ (1 / Real.conjExponent p.toReal) := by
  have hY_meas := aemeasurable_coeFn_lp Y
  have hA₃ : NullMeasurableSet {ω | Y ω + δY ω < 0 ∧ 0 ≤ Y ω} P :=
    (nullMeasurableSet_lt (hY_meas.add (aemeasurable_coeFn_lp δY)) aemeasurable_zero).inter
      (nullMeasurableSet_le aemeasurable_zero hY_meas)
  refine abs_integral_le_holder_of_le_indicator hp1 hp_top
    ((integrable_coeFn_lp Y).integrableOn.integrable_indicator₀ hA₃) δY
    (nullMeas_pos_overlap Y δY) fun ω ↦ ?_
  by_cases hm : ω ∈ {ω | Y ω + δY ω < 0 ∧ 0 ≤ Y ω}
  · have hs1 : ω ∈ {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)} := ⟨hm.2, by linarith [hm.1]⟩
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hs1, abs_of_nonneg hm.2]
    exact hs1.2.trans (neg_le_abs _)
  · rw [Set.indicator_of_notMem hm, abs_zero]; exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω

/-- Fréchet differentiability of `excessLossExpectation P` on `Lp ℝ p P` for `1 < p < ∞`. -/
theorem hasFDerivAt_excessLossExpectation {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : Lp ℝ p P) (hY : IsAtomFreeRV P (Y : Ω → ℝ)) :
    HasFDerivAt (excessLossExpectation P) (excessLossExpectationFDeriv P Y) Y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hq_pos : 0 < 1 / Real.conjExponent p.toReal :=
    one_div_pos.mpr (Real.HolderConjugate.conjExponent hp_real).symm.pos
  let S₁ : Lp ℝ p P → Set Ω := fun δY ↦ {ω | 0 ≤ Y ω ∧ Y ω ≤ -(δY ω)}
  let S₂ : Lp ℝ p P → Set Ω := fun δY ↦ {ω | -(δY ω) ≤ Y ω ∧ Y ω ≤ 0}
  have ht1 : Tendsto (fun δY : Lp ℝ p P ↦ (P.real (S₁ δY)) ^ (1 / Real.conjExponent p.toReal))
      (𝓝 0) (𝓝 0) := by
    simpa only [S₁, Function.comp_def, Real.zero_rpow hq_pos.ne'] using
      ((Real.continuous_rpow_const hq_pos.le).tendsto 0).comp (lemma_dom_conv_pos hp_top hY)
  have ht2 : Tendsto (fun δY : Lp ℝ p P ↦ (P.real (S₂ δY)) ^ (1 / Real.conjExponent p.toReal))
      (𝓝 0) (𝓝 0) := by
    simpa only [S₂, Function.comp_def, Real.zero_rpow hq_pos.ne'] using
      ((Real.continuous_rpow_const hq_pos.le).tendsto 0).comp (lemma_dom_conv_neg hp_top hY)
  have hsum : Tendsto (fun δY : Lp ℝ p P ↦
      2 * (P.real (S₁ δY)) ^ (1 / Real.conjExponent p.toReal) +
        (P.real (S₂ δY)) ^ (1 / Real.conjExponent p.toReal)) (𝓝 0) (𝓝 0) := by
    simpa using (ht1.const_mul 2).add ht2
  filter_upwards [hsum.eventually (eventually_le_nhds hc)] with δY hδY_bound
  rw [Real.norm_eq_abs, excessLoss_remainder_eq_three_split Y δY]
  set I₁ := ∫ ω, (Set.indicator {ω | 0 ≤ Y ω + δY ω ∧ 0 ≤ Y ω} (δY : Ω → ℝ) ω -
    Set.indicator {ω | 0 ≤ Y ω} (δY : Ω → ℝ) ω) ∂P
  set I₂ := ∫ ω, Set.indicator {ω | 0 ≤ Y ω + δY ω ∧ Y ω < 0} (fun ω' ↦ Y ω' + δY ω') ω ∂P
  set I₃ := ∫ ω, Set.indicator {ω | Y ω + δY ω < 0 ∧ 0 ≤ Y ω} (Y : Ω → ℝ) ω ∂P
  calc |I₁ + I₂ - I₃|
      ≤ |I₁| + |I₂| + |I₃| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ‖δY‖ * (P.real (S₁ δY)) ^ (1 / Real.conjExponent p.toReal) +
          ‖δY‖ * (P.real (S₂ δY)) ^ (1 / Real.conjExponent p.toReal) +
          ‖δY‖ * (P.real (S₁ δY)) ^ (1 / Real.conjExponent p.toReal) :=
        add_le_add (add_le_add (excessLoss_term1_bound hp1 hp_top Y δY)
          (excessLoss_term2_bound hp1 hp_top Y δY)) (excessLoss_term3_bound hp1 hp_top Y δY)
    _ = (2 * (P.real (S₁ δY)) ^ (1 / Real.conjExponent p.toReal) +
          (P.real (S₂ δY)) ^ (1 / Real.conjExponent p.toReal)) * ‖δY‖ := by ring
    _ ≤ c * ‖δY‖ := mul_le_mul_of_nonneg_right hδY_bound (norm_nonneg δY)

/-- Threshold shift map $l_2(\theta, Q) = Q - \theta$ on `ℝ × Lp ℝ p P`. -/
def excessLossShift (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ≥0∞)
    (x : ℝ × Lp ℝ p P) : Lp ℝ p P := x.2 - Lp.const p P x.1
lemma excessLossShift_def (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ≥0∞) :
    excessLossShift P p = fun x : ℝ × Lp ℝ p P ↦ x.2 - Lp.const p P x.1 := by rfl
@[simp, grind =] lemma excessLossShift_apply (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℝ≥0∞) (x : ℝ × Lp ℝ p P) : excessLossShift P p x = x.2 - Lp.const p P x.1 := by rfl

/-- Bounded linear Fréchet derivative $Dl_2(\theta, Q)(\delta\theta, \delta Q) = \delta Q -
\delta\theta$ of `excessLossShift`. -/
def excessLossShiftFDeriv (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ℝ × Lp ℝ p P →L[ℝ] Lp ℝ p P :=
  ContinuousLinearMap.snd ℝ ℝ (Lp ℝ p P) -
    (Lp.constL p P ℝ : ℝ →L[ℝ] Lp ℝ p P).comp (ContinuousLinearMap.fst ℝ ℝ (Lp ℝ p P))
lemma excessLossShiftFDeriv_def (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    excessLossShiftFDeriv P p = ContinuousLinearMap.snd ℝ ℝ (Lp ℝ p P) -
      (Lp.constL p P ℝ : ℝ →L[ℝ] Lp ℝ p P).comp (ContinuousLinearMap.fst ℝ ℝ (Lp ℝ p P)) := by rfl
@[simp, grind =] lemma excessLossShiftFDeriv_apply (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ℝ × Lp ℝ p P) :
    excessLossShiftFDeriv P p x = x.2 - Lp.const p P x.1 := by simp [excessLossShiftFDeriv]

private lemma excessLossShift_coeFn_ae {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    (x : ℝ × Lp ℝ p P) : (excessLossShift P p x : Ω → ℝ) =ᵐ[P] fun ω ↦ x.2 ω - x.1 := by
  rw [excessLossShift_apply]
  filter_upwards [Lp.coeFn_sub x.2 (Lp.const p P x.1), Lp.coeFn_const p P x.1] with ω hsub hc
  simp only [hsub, Pi.sub_apply, hc, Function.const_apply]

/-- `excessLossShift` is bounded linear with Fréchet derivative `excessLossShiftFDeriv`. -/
theorem hasFDerivAt_excessLossShift (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (x : ℝ × Lp ℝ p P) :
    HasFDerivAt (excessLossShift P p) (excessLossShiftFDeriv P p) x := by
  have heq : excessLossShift P p = ⇑(excessLossShiftFDeriv P p) := by
    ext y; simp [excessLossShift_apply, excessLossShiftFDeriv_apply]
  rw [heq]; exact (excessLossShiftFDeriv P p).hasFDerivAt

/-- Shifting an atom-free `Q : Lp ℝ p P` by `θ` via `excessLossShift` preserves `IsAtomFreeRV`. -/
theorem isAtomFreeRV_excessLossShift {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ≥0∞}
    (θ : ℝ) {Q : Lp ℝ p P} (hQ : IsAtomFreeRV P (Q : Ω → ℝ)) :
    IsAtomFreeRV P (excessLossShift P p (θ, Q) : Ω → ℝ) :=
  (isAtomFreeRV_sub_const hQ θ).congr_ae (excessLossShift_coeFn_ae (θ, Q)).symm

/-! ### 3. Parametric risk functional $\mathcal{R}(\theta, Q)$ and joint Fréchet derivative -/

/-- Parametric Rockafellar–Uryasev risk functional on `ℝ × Lp ℝ p P`. -/
def parametricRisk (P : Measure Ω) (τ : ℝ) {p : ℝ≥0∞} (x : ℝ × Lp ℝ p P) : ℝ :=
  x.1 + (1 - τ)⁻¹ * ∫ ω, max (x.2 ω - x.1) 0 ∂P
lemma parametricRisk_def (P : Measure Ω) (τ : ℝ) (p : ℝ≥0∞) :
    (parametricRisk P τ : ℝ × Lp ℝ p P → ℝ) =
      fun x ↦ x.1 + (1 - τ)⁻¹ * ∫ ω, max (x.2 ω - x.1) 0 ∂P := by rfl
@[simp, grind =] lemma parametricRisk_apply (P : Measure Ω) (τ : ℝ) {p : ℝ≥0∞}
    (x : ℝ × Lp ℝ p P) : parametricRisk P τ x = x.1 + (1 - τ)⁻¹ * ∫ ω, max (x.2 ω - x.1) 0 ∂P := by
  rfl

/-- Composition representation `R(θ, Q) = θ + (1 - τ)⁻¹ * l₁(l₂(θ, Q))`. -/
theorem parametricRisk_eq_comp_excessLoss (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℝ)
    {p : ℝ≥0∞} (x : ℝ × Lp ℝ p P) :
    parametricRisk P τ x = x.1 + (1 - τ)⁻¹ * excessLossExpectation P (excessLossShift P p x) := by
  rw [parametricRisk_apply, excessLossExpectation_apply]; congr 2; refine integral_congr_ae ?_
  filter_upwards [excessLossShift_coeFn_ae x] with ω hω; rw [hω]

/-- Bridge expressing `parametricRisk` via `ProbabilityTheory.rockafellarUryasevObj`. -/
theorem parametricRisk_eq_rockafellarUryasevObj (P : Measure Ω) (τ : ℝ) {p : ℝ≥0∞}
    (x : ℝ × Lp ℝ p P) :
    parametricRisk P τ x = rockafellarUryasevObj (P.map (x.2 : Ω → ℝ)) τ x.1 := by
  rw [parametricRisk_apply, rockafellarUryasevObj_apply,
    integral_map (aemeasurable_coeFn_lp x.2) (Continuous.aestronglyMeasurable (by fun_prop))]

/-- Bridge connecting `cvarPhi` to `parametricRisk` on `Lp ℝ p P`. -/
theorem cvarPhi_eq_parametricRisk {d : ℕ} (P : Measure Ω) (τ : ℝ) {p : ℝ≥0∞}
    {Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hQ : MemLp (Q z) p P) (θ : ℝ) :
    cvarPhi P τ Q θ z = parametricRisk P τ (θ, hQ.toLp (Q z)) := by
  rw [cvarPhi_apply, parametricRisk_apply]; congr 2; refine integral_congr_ae ?_
  filter_upwards [hQ.coeFn_toLp] with ω hω; rw [hω]

/-- Joint Fréchet derivative operator of `parametricRisk` at `(θ, Q)`. -/
def parametricRiskFDeriv (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℝ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (θ : ℝ) (Q : Lp ℝ p P) : ℝ × Lp ℝ p P →L[ℝ] ℝ :=
  (1 - (1 - τ)⁻¹ * P.real {ω | θ ≤ Q ω}) • ContinuousLinearMap.fst ℝ ℝ (Lp ℝ p P) +
    (1 - τ)⁻¹ • (indicatorIntegralCLM P
      (nullMeasurableSet_le (aemeasurable_const (b := θ)) (aemeasurable_coeFn_lp Q))).comp
        (ContinuousLinearMap.snd ℝ ℝ (Lp ℝ p P))
@[simp, grind =] lemma parametricRiskFDeriv_apply (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (θ : ℝ) (Q : Lp ℝ p P) (x : ℝ × Lp ℝ p P) :
    parametricRiskFDeriv P τ θ Q x = (1 - (1 - τ)⁻¹ * P.real {ω | θ ≤ Q ω}) * x.1 +
      (1 - τ)⁻¹ * ∫ ω, Set.indicator {ω | θ ≤ Q ω} (x.2 : Ω → ℝ) ω ∂P := by
  simp [parametricRiskFDeriv, indicatorIntegralCLM_apply, smul_eq_mul]

/-- Joint Fréchet differentiability of `parametricRisk P τ` on `ℝ × Lp ℝ p P` for `1 < p < ∞`,
`τ ≠ 1`, and atom-free `Q`. -/
theorem thm_q_t_diff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ} (hτ : τ ≠ 1) (θ : ℝ) (Q : Lp ℝ p P)
    (hQ : IsAtomFreeRV P (Q : Ω → ℝ)) :
    HasFDerivAt (parametricRisk P τ) (parametricRiskFDeriv P τ θ Q) (θ, Q) := by
  have h1τ : 1 - τ ≠ 0 := sub_ne_zero.mpr hτ.symm
  have hscaled_eq : (fun x : ℝ × Lp ℝ p P ↦ (1 - τ) * (parametricRisk P τ x - x.1)) =
      excessLossExpectation P ∘ excessLossShift P p := by
    ext x; rw [Function.comp_apply, parametricRisk_eq_comp_excessLoss P τ x, add_sub_cancel_left,
      mul_inv_cancel_left₀ h1τ]
  have hcomp := (hasFDerivAt_excessLossExpectation hp1 hp_top (excessLossShift P p (θ, Q))
    (isAtomFreeRV_excessLossShift θ hQ)).comp (θ, Q) (hasFDerivAt_excessLossShift P p (θ, Q))
  rw [← hscaled_eq] at hcomp
  have hfull := ((ContinuousLinearMap.fst ℝ ℝ (Lp ℝ p P)).hasFDerivAt.add
    (hcomp.const_mul (1 - τ)⁻¹)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      change parametricRisk P τ x = (ContinuousLinearMap.fst ℝ ℝ (Lp ℝ p P)) x +
        (1 - τ)⁻¹ * ((1 - τ) * (parametricRisk P τ x - x.1))
      rw [ContinuousLinearMap.coe_fst', inv_mul_cancel_left₀ h1τ, add_sub_cancel])
  refine hfull.congr_fderiv (ContinuousLinearMap.ext fun ⟨δθ, δQ⟩ ↦ ?_)
  rw [parametricRiskFDeriv_apply, add_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.comp_apply, excessLossShiftFDeriv_apply, smul_eq_mul, map_sub,
    excessLossExpectationFDeriv_apply, excessLossExpectationFDeriv_apply]
  have hind_δQ : ∫ ω, Set.indicator {ω | 0 ≤ (excessLossShift P p (θ, Q)) ω} (δQ : Ω → ℝ) ω ∂P =
      ∫ ω, Set.indicator {ω | θ ≤ Q ω} (δQ : Ω → ℝ) ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [excessLossShift_coeFn_ae (θ, Q)] with ω hω
    rw [Set.indicator_apply, Set.indicator_apply]; simp only [Set.mem_ofPred_eq, hω, sub_nonneg]
  have hind_const : ∫ ω, Set.indicator {ω | 0 ≤ (excessLossShift P p (θ, Q)) ω}
      (Lp.const p P δθ : Ω → ℝ) ω ∂P = P.real {ω | θ ≤ Q ω} * δθ := by
    have hae : Set.indicator {ω | 0 ≤ (excessLossShift P p (θ, Q)) ω}
        (Lp.const p P δθ : Ω → ℝ) =ᵐ[P] Set.indicator {ω | θ ≤ Q ω} (fun _ ↦ δθ) := by
      filter_upwards [excessLossShift_coeFn_ae (θ, Q), Lp.coeFn_const p P δθ] with ω hω hc
      rw [Set.indicator_apply, Set.indicator_apply]
      simp only [Set.mem_ofPred_eq, hω, hc, Function.const_apply, sub_nonneg]
    rw [integral_congr_ae hae, integral_indicator₀
      (nullMeasurableSet_le (aemeasurable_const (b := θ)) (aemeasurable_coeFn_lp Q)),
      setIntegral_const, smul_eq_mul]
  rw [hind_δQ, hind_const]; ring

/-! ### 4. Sharpness counterexamples at the endpoint $p = 1$ -/

private lemma memLp_id_unitInterval :
    MemLp (id : ℝ → ℝ) 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2

/-- Endpoint $p = 1$ counterexample for `excessLossExpectation` on `[0, 1]`. -/
theorem not_hasFDerivAt_excessLossExpectation_one :
    ∃ Y : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (Y : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] id ∧
        IsAtomFreeRV (volume.restrict (Set.Icc (0 : ℝ) 1)) (Y : ℝ → ℝ) ∧
        ∀ L : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ] ℝ,
          ¬ HasFDerivAt (excessLossExpectation (volume.restrict (Set.Icc (0 : ℝ) 1))) L Y := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  let Y : Lp ℝ 1 P := memLp_id_unitInterval.toLp id
  have hY_ae : (Y : ℝ → ℝ) =ᵐ[P] id := memLp_id_unitInterval.coeFn_toLp
  refine ⟨Y, hY_ae, isAtomFreeRV_id_unitInterval.congr_ae hY_ae.symm, fun L hL ↦ ?_⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hL).bound (c := 1 / 4) (by norm_num))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr_pos
  let ε : ℝ := 1 / ((n : ℝ) + 4)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε_lt_r : ε < r := (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
  let s : Set ℝ := Set.Icc 0 ε
  let δ : Lp ℝ 1 P := indicatorConstLp 1 measurableSet_Icc (measure_ne_top P s) (-1 : ℝ)
  have hPs_real : P.real s = ε := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (hε_le.trans (by norm_num))),
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hε_pos.le]
  have hδ_norm : ‖δ‖ = ε := by
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    change ‖(-1 : ℝ)‖ * P.real s ^ (1 / (1 : ℝ≥0∞).toReal) = ε; rw [hPs_real]; simp
  have hpos_b := hr (y := δ) (by simpa [dist_zero_right, hδ_norm] using hε_lt_r)
  have hneg_b := hr (y := -δ) (by simpa [dist_zero_right, norm_neg, hδ_norm] using hε_lt_r)
  simp only [Real.norm_eq_abs, norm_neg, hδ_norm] at hpos_b hneg_b
  have hsum_ub : |excessLossExpectation P (Y + δ) + excessLossExpectation P (Y + -δ) -
      2 * excessLossExpectation P Y| ≤ (1 / 2 : ℝ) * ε := by
    rw [show excessLossExpectation P (Y + δ) + excessLossExpectation P (Y + -δ) -
        2 * excessLossExpectation P Y =
        (excessLossExpectation P (Y + δ) - excessLossExpectation P Y - L δ) +
          (excessLossExpectation P (Y + -δ) - excessLossExpectation P Y - L (-δ)) by
      rw [map_neg]; ring]
    exact (abs_add_le _ _).trans ((add_le_add hpos_b hneg_b).trans_eq (by ring))
  have hint_pos := integrable_max_zero_lp (Y + δ); have hint_neg := integrable_max_zero_lp (Y + -δ)
  have hint_Y := integrable_max_zero_lp Y
  have hpt_ae : s.indicator (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[P]
      fun ω ↦ max ((Y + δ) ω) 0 + max ((Y + -δ) ω) 0 - 2 * max (Y ω) 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hY_ae, Lp.coeFn_add Y δ,
      Lp.coeFn_add Y (-δ), Lp.coeFn_neg δ, indicatorConstLp_coeFn (p := 1)
        (hs := measurableSet_Icc) (hμs := measure_ne_top P s) (c := (-1 : ℝ))]
      with ω _ hωY hωadd hωsub hωneg hωind
    change s.indicator (fun _ ↦ (3 / 4 : ℝ)) ω ≤
      max ((Y + δ) ω) 0 + max ((Y + -δ) ω) 0 - 2 * max (Y ω) 0
    rw [hωadd, hωsub, Pi.add_apply, Pi.add_apply, hωneg, Pi.neg_apply, hωY, id_eq, hωind]
    by_cases hωs : ω ∈ s
    · rw [Set.indicator_of_mem hωs, Set.indicator_of_mem hωs,
        max_eq_right (by linarith [hωs.2, hε_le]), max_eq_left (by linarith [hωs.1]),
        max_eq_left hωs.1]; linarith [hωs.2, hε_le]
    · rw [Set.indicator_of_notMem hωs, Set.indicator_of_notMem hωs]
      simp only [neg_zero, add_zero]; linarith
  have hsum_lb : (3 / 4 : ℝ) * ε ≤ excessLossExpectation P (Y + δ) +
      excessLossExpectation P (Y + -δ) - 2 * excessLossExpectation P Y := by
    simp only [excessLossExpectation_apply]
    rw [← integral_const_mul 2 (fun ω ↦ max (Y ω) 0),
      integral_add_sub hint_pos hint_neg (hint_Y.const_mul 2)]
    have hlow := integral_mono_ae ((integrable_const (3 / 4 : ℝ)).indicator measurableSet_Icc)
      ((hint_pos.add hint_neg).sub (hint_Y.const_mul 2)) hpt_ae
    rwa [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, hPs_real,
      mul_comm] at hlow
  linarith [hsum_lb.trans (le_abs_self _), hsum_ub]

/-- Endpoint $p = 1$ counterexample showing joint Fréchet differentiability of `parametricRisk P τ`
fails on `ℝ × Lp ℝ 1 P` for every `τ ≠ 1`, even for the atom-free uniform loss on `[0, 1]`. -/
theorem not_thm_q_t_diff_at_p_one {τ : ℝ} (hτ : τ ≠ 1) :
    ∃ Y : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (Y : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] id ∧
        IsAtomFreeRV (volume.restrict (Set.Icc (0 : ℝ) 1)) (Y : ℝ → ℝ) ∧
        ∀ L : ℝ × Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ] ℝ,
          ¬ HasFDerivAt (parametricRisk (volume.restrict (Set.Icc (0 : ℝ) 1)) τ) L (0, Y) := by
  obtain ⟨Y, hY_ae, hY_atom, hnot⟩ := not_hasFDerivAt_excessLossExpectation_one
  refine ⟨Y, hY_ae, hY_atom, fun L hL ↦ ?_⟩
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hcomp := (hL.comp Y (ContinuousLinearMap.inr ℝ ℝ (Lp ℝ 1 P)).hasFDerivAt).const_mul (1 - τ)
  have heq : (fun Z : Lp ℝ 1 P ↦ (1 - τ) * (parametricRisk P τ ∘ Prod.mk 0) Z) =
      excessLossExpectation P := by
    ext Z; simp only [Function.comp_apply, parametricRisk_apply, zero_add, sub_zero,
      excessLossExpectation_apply, mul_inv_cancel_left₀ (sub_ne_zero.mpr hτ.symm)]
  rw [heq] at hcomp; exact hnot _ hcomp

end Papers.arxiv_2210_03485
