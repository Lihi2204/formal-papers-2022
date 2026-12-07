module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v2),
   https://arxiv.org/abs/2203.09871v2, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.FeedbackOutputDerived

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Output-Injection $L^2$ Regularity and Input-to-State Map on `FeedbackStabilizable`

Derives the remaining output-injection regularity properties and the output-injection
input-to-state map $\Phi_t^L$ directly from the bare `FeedbackStabilizable` hypotheses
(`Assumption 2.1` and `Remark 2.2`) via small-time $L^2(0, \delta)$ Banach contraction and
global interval splicing:
- `FeedbackStabilizable.outputInjection_unforced_obs_l2`: unit-interval $L^2$ admissibility of
  $C_\Lambda T_L(t) x_0$.
- `FeedbackStabilizable.outputInjection_stateInput_obs_l2`: unit-interval $L^2$ admissibility of
  $C_\Lambda \int_0^t T_L(t - s) f(s)\,ds$.
- `FeedbackStabilizable.outputInjectionInputMap` ($\Phi_t^L$): nonpositivity, causality, linearity,
  cocycle identity, unit-interval $L^2$-to-state bound, and $L^2_{\mathrm{loc}}$ observation /
  weak PDE characterization.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

namespace FeedbackStabilizable

variable {X U Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  {sys : RegularLinearSystem X U Y} (stab : FeedbackStabilizable sys)

/-! ### 1. $L^2$ Norm, Indicator, and Shifted-Integral Helpers -/

private theorem eLpNorm_two_rpow_two {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {g : ℝ → E} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ) ^ (2 : ℝ) = ENNReal.ofReal (∫ s, ‖g s‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun s ↦ ‖g s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have h_eq_lint : ENNReal.ofReal (∫ s, ‖g s‖ ^ 2 ∂μ) =
      ∫⁻ s, ‖g s‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun s ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  have hel : eLpNorm g 2 μ = (∫⁻ s, ‖g s‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable
  rw [hel, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one, ← h_eq_lint]

private theorem lp_two_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ s, ‖(f : ℝ → E) s‖ ^ 2 ∂μ := by
  have hmem : MemLp (f : ℝ → E) 2 μ := Lp.memLp f
  have hnorm : eLpNorm (f : ℝ → E) 2 μ = ENNReal.ofReal ‖f‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  have h1 : ENNReal.ofReal (‖f‖ ^ 2) = ENNReal.ofReal (∫ s, ‖(f : ℝ → E) s‖ ^ 2 ∂μ) := by
    rw [ENNReal.ofReal_pow (norm_nonneg f), ← ENNReal.rpow_two, ← hnorm]
    exact eLpNorm_two_rpow_two hmem
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1

private theorem memLp_toLp_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {g : ℝ → E} (hg : MemLp g 2 μ) {R : ℝ}
    (hint : ∫ s, ‖g s‖ ^ 2 ∂μ ≤ R) :
    ‖hg.toLp g‖ ^ 2 ≤ R := by
  rw [lp_two_norm_sq_eq_integral]
  have hae : (hg.toLp g : ℝ → E) =ᵐ[μ] g := hg.coeFn_toLp
  have hcongr : (∫ s, ‖(hg.toLp g : ℝ → E) s‖ ^ 2 ∂μ) = ∫ s, ‖g s‖ ^ 2 ∂μ :=
    integral_congr_ae (by filter_upwards [hae] with s hs; rw [hs])
  rwa [hcongr]

private theorem memL2Loc_memLp_Ioc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : MemL2Loc g) {a b : ℝ} (ha : 0 ≤ a) :
    MemLp g 2 (volume.restrict (Ioc a b)) := by
  refine (memLp_two_iff_integrable_sq_norm
    (hg.1.mono_set (fun _ (hs : _ ∈ Ioc a b) ↦ lt_of_le_of_lt ha hs.1))).mpr ?_
  rcases le_or_gt b 0 with hb | hb
  · rw [Ioc_eq_empty (by linarith)]
    exact integrableOn_empty
  · exact (hg.integrableOn_norm_sq hb.le).mono_set (Ioc_subset_Ioc_left ha)

theorem memL2Loc_indicator_Ioc {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : MemL2Loc g) (a b : ℝ) :
    MemL2Loc ((Ioc a b).indicator g) := by
  refine ⟨hg.1.indicator measurableSet_Ioc, fun T hT ↦ ?_⟩
  refine (hg.integrableOn_norm_sq hT.le).mono'
    (((hg.1.indicator measurableSet_Ioc).norm.pow 2).mono_set Ioc_subset_Ioi_self) ?_
  filter_upwards with s
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hs : s ∈ Ioc a b <;> simp [hs]

private theorem memLp_Ioc_to_memL2Loc_indicator {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} (_hab : 0 ≤ a)
    (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    MemL2Loc ((Ioc a b).indicator g) := by
  let g0 : ℝ → E := hg.aestronglyMeasurable.mk g
  have hsm : StronglyMeasurable ((Ioc a b).indicator g0) :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_Ioc
  have hae_eq : (Ioc a b).indicator g0 =ᵐ[volume.restrict (Ioi 0)] (Ioc a b).indicator g := by
    have h_ae : g0 =ᵐ[volume.restrict (Ioc a b)] g := hg.aestronglyMeasurable.ae_eq_mk.symm
    refine ae_restrict_of_ae (ae_iff.mpr ?_)
    have hsub : {s | (Ioc a b).indicator g0 s ≠ (Ioc a b).indicator g s} ⊆
        Ioc a b ∩ {s | g0 s ≠ g s} := by
      intro s hs
      by_cases hmem : s ∈ Ioc a b
      · simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hmem] at hs
        exact ⟨hmem, hs⟩
      · simp only [Set.mem_ofPred_eq, Set.indicator_of_notMem hmem, ne_eq,
          not_true_eq_false] at hs
    refine measure_mono_null hsub ?_
    rw [Set.inter_comm, ← Measure.restrict_apply₀' measurableSet_Ioc.nullMeasurableSet]
    exact h_ae
  have haesm : AEStronglyMeasurable ((Ioc a b).indicator g) (volume.restrict (Ioi 0)) :=
    hsm.aestronglyMeasurable.congr hae_eq
  refine ⟨haesm, fun _ _ ↦ ?_⟩
  have hint_g : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Ioc a b) volume :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hfun : (fun s ↦ ‖(Ioc a b).indicator g s‖ ^ 2) =
      (Ioc a b).indicator (fun s ↦ ‖g s‖ ^ 2) := by
    ext s
    by_cases hs : s ∈ Ioc a b <;> simp [hs]
  rw [hfun]
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hint_g).integrableOn

private theorem ae_restrict_Ioc_sub_shift {P : ℝ → Prop} {a b : ℝ}
    (hP : ∀ᵐ τ ∂(volume.restrict (Ioc 0 (b - a))), P τ) :
    ∀ᵐ t ∂(volume.restrict (Ioc a b)), P (t - a) := by
  have h0 : volume {τ : ℝ | ¬ (τ ∈ Ioc 0 (b - a) → P τ)} = 0 :=
    ae_iff.mp (ae_imp_of_ae_restrict hP)
  obtain ⟨E, hsub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null h0
  have hpre_null : volume ((fun t : ℝ ↦ t + (-a)) ⁻¹' E) = 0 := by
    have hp := (measurePreserving_add_right (volume : Measure ℝ) (-a)).measure_preimage
      hE_meas.nullMeasurableSet
    exact hp.trans hE_null
  have hae_E : ∀ᵐ t ∂volume, t - a ∉ E := by
    rw [ae_iff]
    simpa only [Set.preimage, sub_eq_add_neg, not_not] using hpre_null
  filter_upwards [ae_restrict_of_ae hae_E, ae_restrict_mem measurableSet_Ioc] with t htE ht_mem
  have hnot : ¬ ¬ (t - a ∈ Ioc 0 (b - a) → P (t - a)) := fun hc ↦ htE (hsub hc)
  exact (not_not.mp hnot) ⟨sub_pos.mpr ht_mem.1, sub_le_sub_right ht_mem.2 a⟩

theorem ae_restrict_Ioi_add_shift {P : ℝ → Prop} {s : ℝ} (hs : 0 ≤ s)
    (hP : ∀ᵐ t ∂(volume.restrict (Ioi 0)), P t) :
    ∀ᵐ τ ∂(volume.restrict (Ioi 0)), P (τ + s) := by
  have h0 : volume {t : ℝ | ¬ (t ∈ Ioi 0 → P t)} = 0 := ae_iff.mp (ae_imp_of_ae_restrict hP)
  obtain ⟨E, hsub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null h0
  have hpre_null : volume ((fun τ : ℝ ↦ τ + s) ⁻¹' E) = 0 := by
    have hp := (measurePreserving_add_right (volume : Measure ℝ) s).measure_preimage
      hE_meas.nullMeasurableSet
    exact hp.trans hE_null
  have hae_E : ∀ᵐ τ ∂volume, τ + s ∉ E := by
    rw [ae_iff]
    simpa only [Set.preimage, not_not] using hpre_null
  filter_upwards [ae_restrict_of_ae hae_E, ae_restrict_mem measurableSet_Ioi] with τ hτE hτ_mem
  have hnot : ¬ ¬ (τ + s ∈ Ioi 0 → P (τ + s)) := fun hc ↦ hτE (hsub hc)
  exact (not_not.mp hnot) (add_pos_of_pos_of_nonneg hτ_mem hs)

private theorem integral_Ioc_shift_right_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {a b : ℝ} (hb : a ≤ b) :
    ∫ t in Ioc a b, g t = ∫ τ in Ioc 0 (b - a), g (τ + a) := by
  have h := intervalIntegral.integral_comp_add_right g a (a := (0 : ℝ)) (b := b - a)
  rw [zero_add, sub_add_cancel, intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hb)] at h
  exact h.symm

private theorem setIntegral_Ioc_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hf : IntegrableOn f (Ioc a c) volume) :
    (∫ t in Ioc a b, f t) + (∫ t in Ioc b c, f t) = ∫ t in Ioc a c, f t := by
  have hi := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hf.mono_set (Ioc_subset_Ioc_right hbc)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbc).mpr
      (hf.mono_set (Ioc_subset_Ioc_left hab)))
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hbc,
    intervalIntegral.integral_of_le (hab.trans hbc)] at hi
  exact hi

private theorem duhamelIntegral_zero_fun_local {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℂ Z] (S : TauCeti.Semigroups.StronglyContinuousSemigroup Z)
    (hS : S.IsComplexLinear) (t : ℝ) :
    duhamelIntegral S (fun _ ↦ (0 : Z)) t = 0 := by
  simpa only [zero_smul] using duhamelIntegral_smul S hS t 0 (fun _ ↦ (0 : Z))

private theorem integrableOn_sq_sub_const_Ioc {E : Type*} [NormedAddCommGroup E]
    {z : ℝ → E} {δ a : ℝ} (hδ : 0 ≤ δ)
    (hz : IntegrableOn (fun τ ↦ ‖z τ‖ ^ 2) (Ioc 0 δ) volume) :
    IntegrableOn (fun t ↦ ‖z (t - a)‖ ^ 2) (Ioc a (a + δ)) volume := by
  have hi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).mpr hz).comp_sub_right a
  have hle : a ≤ a + δ := by linarith
  have heq_a : 0 + a = a := zero_add a
  have heq_b : δ + a = a + δ := add_comm δ a
  rw [heq_a, heq_b] at hi
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hi

/-! ### 2. Small-Time Contraction Solver and Global Splicing for $y = y_0 + K(L y)$ -/

private noncomputable def deltaStep : ℝ :=
  min 1 (1 / (4 * ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖ + 1) ^ 2))

private theorem deltaStep_pos : 0 < deltaStep stab := by
  have hC := (sys.stateInput_obs_l2_small).choose_spec.1
  dsimp only [deltaStep]
  exact lt_min zero_lt_one (by positivity)

private theorem deltaStep_le_one : deltaStep stab ≤ 1 :=
  min_le_left _ _

private theorem deltaStep_mul_const_le :
    deltaStep stab * (sys.stateInput_obs_l2_small).choose ^ 2 * ‖stab.L‖ ^ 2 ≤ 1 / 4 := by
  have hC := (sys.stateInput_obs_l2_small).choose_spec.1
  have hle : deltaStep stab ≤
      1 / (4 * ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖ + 1) ^ 2) := min_le_right _ _
  have hsq : ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖) ^ 2 ≤
      ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖ + 1) ^ 2 := by
    nlinarith [mul_nonneg hC (norm_nonneg stab.L)]
  have hden1 : (sys.stateInput_obs_l2_small).choose * ‖stab.L‖ + 1 ≠ 0 := by positivity
  calc deltaStep stab * (sys.stateInput_obs_l2_small).choose ^ 2 * ‖stab.L‖ ^ 2
      = deltaStep stab * ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖) ^ 2 := by ring
    _ ≤ (1 / (4 * ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖ + 1) ^ 2)) *
          ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖) ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ ≤ (1 / (4 * ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖ + 1) ^ 2)) *
          ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖ + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (1 / 4) * ((((sys.stateInput_obs_l2_small).choose * ‖stab.L‖ + 1) ^ 2)⁻¹ *
          ((sys.stateInput_obs_l2_small).choose * ‖stab.L‖ + 1) ^ 2) := by
        rw [one_div, mul_inv, mul_assoc, ← one_div]
    _ = 1 / 4 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hden1), mul_one]

private theorem solveLocalStep (y0 : ℝ → Y) (hy0 : MemL2Loc y0) :
    let δ := deltaStep stab
    ∃ y : ℝ → Y, StronglyMeasurable y ∧ MemL2Loc y ∧
      (∀ s : ℝ, s ∉ Ioc 0 δ → y s = 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 δ)),
        ∃ hx : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t ∈ sys.obsLambda.domain,
          y t = y0 t + sys.obsLambda
            ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hx⟩) ∧
      ∫ t in Ioc 0 δ, ‖y t‖ ^ 2 ≤ 4 * ∫ t in Ioc 0 δ, ‖y0 t‖ ^ 2 := by
  let δ := deltaStep stab
  have hδ_pos : 0 < δ := deltaStep_pos stab
  have hδ1 : δ ≤ 1 := deltaStep_le_one stab
  let μδ : Measure ℝ := volume.restrict (Ioc 0 δ)
  have hy0_memLp : MemLp y0 2 μδ := memL2Loc_memLp_Ioc hy0 le_rfl
  let y0_Lp : Lp Y 2 μδ := hy0_memLp.toLp y0
  let C_obs := (sys.stateInput_obs_l2_small).choose
  have hC_obs := (sys.stateInput_obs_l2_small).choose_spec
  let obsFun : Lp Y 2 μδ → ℝ → Y := fun g ↦
    let g_ind : ℝ → Y := (Ioc 0 δ).indicator (g : ℝ → Y)
    (hC_obs.2 hδ_pos.le hδ1 ((memLp_Ioc_to_memL2Loc_indicator le_rfl (Lp.memLp g)).comp_clm
      stab.L)).choose
  have hobs_spec : ∀ g : Lp Y 2 μδ,
      MemL2Loc (obsFun g) ∧
      (∀ᵐ t ∂μδ, ∃ hx : duhamelIntegral sys.semigroup
          (fun s ↦ stab.L ((Ioc 0 δ).indicator (g : ℝ → Y) s)) t ∈ sys.obsLambda.domain,
        obsFun g t = sys.obsLambda ⟨duhamelIntegral sys.semigroup
          (fun s ↦ stab.L ((Ioc 0 δ).indicator (g : ℝ → Y) s)) t, hx⟩) ∧
      ∫ t in Ioc 0 δ, ‖obsFun g t‖ ^ 2 ≤ (1 / 4) * ‖g‖ ^ 2 := by
    intro g
    have hg_ind := memLp_Ioc_to_memL2Loc_indicator le_rfl (Lp.memLp g)
    have hsp := (hC_obs.2 hδ_pos.le hδ1 (hg_ind.comp_clm stab.L)).choose_spec
    refine ⟨hsp.1, hsp.2.1, ?_⟩
    have hL_bd : (∫ s in Ioc 0 δ, ‖stab.L ((Ioc 0 δ).indicator (g : ℝ → Y) s)‖ ^ 2) ≤
        ‖stab.L‖ ^ 2 * ‖g‖ ^ 2 := by
      have hint_g : IntegrableOn (fun s ↦ ‖(g : ℝ → Y) s‖ ^ 2) (Ioc 0 δ) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
      have h1 : (∫ s in Ioc 0 δ, ‖stab.L ((Ioc 0 δ).indicator (g : ℝ → Y) s)‖ ^ 2) ≤
          ∫ s in Ioc 0 δ, ‖stab.L‖ ^ 2 * ‖(g : ℝ → Y) s‖ ^ 2 := by
        refine integral_mono_ae ((hg_ind.comp_clm stab.L).integrableOn_norm_sq hδ_pos.le)
          (hint_g.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Set.indicator_of_mem hs]
        have hop := stab.L.le_opNorm ((g : ℝ → Y) s)
        exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (mul_pow _ _ _)
      rw [integral_const_mul, ← lp_two_norm_sq_eq_integral g] at h1
      exact h1
    calc ∫ t in Ioc 0 δ, ‖obsFun g t‖ ^ 2
        ≤ δ * C_obs ^ 2 * ∫ s in Ioc 0 δ, ‖stab.L ((Ioc 0 δ).indicator (g : ℝ → Y) s)‖ ^ 2 :=
            hsp.2.2
      _ ≤ δ * C_obs ^ 2 * (‖stab.L‖ ^ 2 * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hL_bd (by positivity)
      _ = (δ * C_obs ^ 2 * ‖stab.L‖ ^ 2) * ‖g‖ ^ 2 := by ring
      _ ≤ (1 / 4) * ‖g‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (deltaStep_mul_const_le stab) (sq_nonneg _)
  let opLp : Lp Y 2 μδ → Lp Y 2 μδ := fun g ↦
    (memL2Loc_memLp_Ioc (hobs_spec g).1 le_rfl).toLp (obsFun g)
  have hopLp_sub : ∀ g1 g2 : Lp Y 2 μδ, opLp g1 - opLp g2 = opLp (g1 - g2) := by
    intro g1 g2
    refine Lp.ext ?_
    have h1 := (memL2Loc_memLp_Ioc (hobs_spec g1).1 (b := δ) le_rfl).coeFn_toLp
    have h2 := (memL2Loc_memLp_Ioc (hobs_spec g2).1 (b := δ) le_rfl).coeFn_toLp
    have h12 := (memL2Loc_memLp_Ioc (hobs_spec (g1 - g2)).1 (b := δ) le_rfl).coeFn_toLp
    have hsub_lp := Lp.coeFn_sub (opLp g1) (opLp g2)
    have hg_sub := Lp.coeFn_sub g1 g2
    have hind_ae : ∀ t : ℝ, t ∈ Ioc 0 δ →
        duhamelIntegral sys.semigroup
          (fun s ↦ stab.L ((Ioc 0 δ).indicator ((g1 - g2 : Lp Y 2 μδ) : ℝ → Y) s)) t =
          duhamelIntegral sys.semigroup
            (fun s ↦ stab.L ((Ioc 0 δ).indicator (g1 : ℝ → Y) s)) t -
          duhamelIntegral sys.semigroup
            (fun s ↦ stab.L ((Ioc 0 δ).indicator (g2 : ℝ → Y) s)) t := by
      intro t ht
      have hcon : duhamelIntegral sys.semigroup
            (fun s ↦ stab.L ((Ioc 0 δ).indicator ((g1 - g2 : Lp Y 2 μδ) : ℝ → Y) s)) t =
          duhamelIntegral sys.semigroup (fun s ↦
            stab.L ((Ioc 0 δ).indicator (g1 : ℝ → Y) s) -
            stab.L ((Ioc 0 δ).indicator (g2 : ℝ → Y) s)) t := by
        refine duhamelIntegral_congr sys.semigroup ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hg_sub] with s hs hgs
        have hsδ : s ∈ Ioc 0 δ := Ioc_subset_Ioc_right ht.2 hs
        simp only [Set.indicator_of_mem hsδ, hgs, Pi.sub_apply, map_sub]
      rw [hcon]
      exact duhamelIntegral_sub sys.semigroup sys.isComplexLinear t
        ((memLp_Ioc_to_memL2Loc_indicator le_rfl (Lp.memLp g1)).comp_clm stab.L)
        ((memLp_Ioc_to_memL2Loc_indicator le_rfl (Lp.memLp g2)).comp_clm stab.L)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, h1, h2, h12, hsub_lp,
      (hobs_spec g1).2.1, (hobs_spec g2).2.1, (hobs_spec (g1 - g2)).2.1]
      with t ht ht1 ht2 ht12 hts ⟨hx1, ho1⟩ ⟨hx2, ho2⟩ ⟨hx12, ho12⟩
    have hsub_dom : (⟨duhamelIntegral sys.semigroup
          (fun s ↦ stab.L ((Ioc 0 δ).indicator ((g1 - g2 : Lp Y 2 μδ) : ℝ → Y) s)) t, hx12⟩ :
        sys.obsLambda.domain) =
        ⟨duhamelIntegral sys.semigroup
          (fun s ↦ stab.L ((Ioc 0 δ).indicator (g1 : ℝ → Y) s)) t, hx1⟩ -
        ⟨duhamelIntegral sys.semigroup
          (fun s ↦ stab.L ((Ioc 0 δ).indicator (g2 : ℝ → Y) s)) t, hx2⟩ :=
      Subtype.ext (hind_ae t ht)
    rw [hts, Pi.sub_apply, ht1, ht2, ht12, ho1, ho2, ho12, hsub_dom, sys.obsLambda.map_sub]
  let Φ : Lp Y 2 μδ → Lp Y 2 μδ := fun g ↦ y0_Lp + opLp g
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g1 g2 ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : Φ g1 - Φ g2 = opLp (g1 - g2) := by
      dsimp only [Φ]
      rw [add_sub_add_left_eq_sub, hopLp_sub]
    rw [hdiff]
    have hsq : ‖opLp (g1 - g2)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖g1 - g2‖) ^ 2 := by
      have hm := memLp_toLp_norm_sq_le (memL2Loc_memLp_Ioc (hobs_spec (g1 - g2)).1 le_rfl)
        (hobs_spec (g1 - g2)).2.2
      calc ‖opLp (g1 - g2)‖ ^ 2
          ≤ (1 / 4) * ‖g1 - g2‖ ^ 2 := hm
        _ = ((1 / 2 : ℝ) * ‖g1 - g2‖) ^ 2 := by ring
    change ‖opLp (g1 - g2)‖ ≤ (1 / 2 : ℝ) * ‖g1 - g2‖
    nlinarith [norm_nonneg (opLp (g1 - g2)), norm_nonneg (g1 - g2)]
  obtain ⟨y_star, hy_fix, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
  let y_mk : ℝ → Y := (Lp.aestronglyMeasurable y_star).mk (y_star : ℝ → Y)
  have hy_mk_ae : y_mk =ᵐ[μδ] (y_star : ℝ → Y) := (Lp.aestronglyMeasurable y_star).ae_eq_mk.symm
  let y : ℝ → Y := (Ioc 0 δ).indicator y_mk
  have hy_sm : StronglyMeasurable y :=
    (Lp.aestronglyMeasurable y_star).stronglyMeasurable_mk.indicator measurableSet_Ioc
  have hy_memLp : MemLp y_mk 2 μδ := (Lp.memLp y_star).ae_eq hy_mk_ae.symm
  have hy_l2 : MemL2Loc y := memLp_Ioc_to_memL2Loc_indicator le_rfl hy_memLp
  refine ⟨y, hy_sm, hy_l2, fun s hs ↦ Set.indicator_of_notMem hs _, ?_, ?_⟩
  · have hae_fix : (y_star : ℝ → Y) =ᵐ[μδ] y0 + obsFun y_star := by
      have hyf : y_star = y0_Lp + opLp y_star := hy_fix.eq.symm
      have h_eq_fn := Lp.coeFn_add y0_Lp (opLp y_star)
      have h0 := hy0_memLp.coeFn_toLp
      have ho := (memL2Loc_memLp_Ioc (hobs_spec y_star).1 (b := δ) le_rfl).coeFn_toLp
      filter_upwards [h_eq_fn, h0, ho] with t ht ht0 hto
      dsimp only [y0_Lp, opLp, Pi.add_apply] at ht
      rw [← hyf, ht0, hto] at ht
      exact ht
    have hduh_eq : ∀ t : ℝ, t ∈ Ioc 0 δ →
        duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t =
          duhamelIntegral sys.semigroup (fun s ↦ stab.L ((Ioc 0 δ).indicator (y_star : ℝ → Y) s))
            t := by
      intro t ht
      refine duhamelIntegral_congr sys.semigroup ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hy_mk_ae] with s hs hsm
      have hsδ : s ∈ Ioc 0 δ := Ioc_subset_Ioc_right ht.2 hs
      simp only [y, Set.indicator_of_mem hsδ, hsm]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hy_mk_ae, hae_fix, (hobs_spec y_star).2.1]
      with t ht ht_mk hfix ⟨hx, ho⟩
    have hx' : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t ∈ sys.obsLambda.domain := by
      rwa [hduh_eq t ht]
    refine ⟨hx', ?_⟩
    have hy_eq : y t = y0 t + obsFun y_star t := by
      have h1 : y t = y_mk t := Set.indicator_of_mem ht _
      rw [h1, ht_mk, hfix, Pi.add_apply]
    have hsub : (⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hx'⟩ :
        sys.obsLambda.domain) =
        ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L ((Ioc 0 δ).indicator (y_star : ℝ → Y) s))
          t, hx⟩ := Subtype.ext (hduh_eq t ht)
    rw [hy_eq, ho, hsub]
  · have hnorm_le : ‖y_star‖ ≤ 2 * ‖y0_Lp‖ := by
      have hyf : y_star = y0_Lp + opLp y_star := hy_fix.eq.symm
      have htri : ‖y_star‖ ≤ ‖y0_Lp‖ + ‖opLp y_star‖ := by
        calc ‖y_star‖ = ‖y0_Lp + opLp y_star‖ := congrArg norm hyf
          _ ≤ ‖y0_Lp‖ + ‖opLp y_star‖ := norm_add_le _ _
      have hop_sq : ‖opLp y_star‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖y_star‖) ^ 2 := by
        have hm := memLp_toLp_norm_sq_le (memL2Loc_memLp_Ioc (hobs_spec y_star).1 (b := δ) le_rfl)
          (hobs_spec y_star).2.2
        linarith
      have hop_le : ‖opLp y_star‖ ≤ (1 / 2 : ℝ) * ‖y_star‖ := by
        nlinarith [norm_nonneg (opLp y_star), norm_nonneg y_star]
      linarith
    have hsq : ‖y_star‖ ^ 2 ≤ 4 * ‖y0_Lp‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg y_star) hnorm_le 2
      linarith
    have hy_int : (∫ t in Ioc 0 δ, ‖y t‖ ^ 2) = ‖y_star‖ ^ 2 := by
      rw [lp_two_norm_sq_eq_integral y_star]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_imp_of_ae_restrict hy_mk_ae] with t ht htm
      rw [show y t = y_mk t from Set.indicator_of_mem htm _, ht htm]
    have hy0_int : ‖y0_Lp‖ ^ 2 = ∫ t in Ioc 0 δ, ‖y0 t‖ ^ 2 := by
      rw [lp_two_norm_sq_eq_integral y0_Lp]
      refine integral_congr_ae ?_
      filter_upwards [hy0_memLp.coeFn_toLp] with t ht
      rw [ht]
    rw [hy_int]
    exact hsq.trans_eq (by rw [hy0_int])

theorem l2_duhamel_feedback_unique_Ioc {T : ℝ} (hT : 0 ≤ T)
    {y1 y2 y0_1 y0_2 : ℝ → Y}
    (hy1 : MemL2Loc y1) (hy2 : MemL2Loc y2)
    (hy0_eq : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), y0_1 t = y0_2 t)
    (h1 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ∃ hx : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y1 s)) t ∈ sys.obsLambda.domain,
        y1 t = y0_1 t + sys.obsLambda
          ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y1 s)) t, hx⟩)
    (h2 : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      ∃ hx : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y2 s)) t ∈ sys.obsLambda.domain,
        y2 t = y0_2 t + sys.obsLambda
          ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y2 s)) t, hx⟩) :
    ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), y1 t = y2 t := by
  let δ := deltaStep stab
  have hδ_pos : 0 < δ := deltaStep_pos stab
  have hδ1 : δ ≤ 1 := deltaStep_le_one stab
  let C_obs := (sys.stateInput_obs_l2_small).choose
  have hC_obs := (sys.stateInput_obs_l2_small).choose_spec
  let d : ℝ → Y := fun s ↦ y1 s - y2 s
  have hd : MemL2Loc d := hy1.sub hy2
  have hstep : ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Ioc 0 (min T ((k : ℝ) * δ)))), d t = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      let a : ℝ := min T ((k : ℝ) * δ)
      let b : ℝ := min T (((k + 1 : ℕ) : ℝ) * δ)
      have ha_nn : 0 ≤ a := le_min hT (mul_nonneg (Nat.cast_nonneg k) hδ_pos.le)
      have hab : a ≤ b := min_le_min le_rfl (by push_cast; nlinarith [hδ_pos])
      have hba_le : b - a ≤ δ := by
        rcases le_total T ((k : ℝ) * δ) with hTk | hTk
        · have hTk1 : T ≤ ((k + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
          simp only [a, b, min_eq_left hTk, min_eq_left hTk1, sub_self]
          exact hδ_pos.le
        · have ha_eq : a = (k : ℝ) * δ := min_eq_right hTk
          have hb_le : b ≤ ((k + 1 : ℕ) : ℝ) * δ := min_le_right _ _
          have hk_eq : ((k + 1 : ℕ) : ℝ) * δ - (k : ℝ) * δ = δ := by push_cast; ring
          linarith
      let d_step : ℝ → Y := (Ioc a b).indicator d
      have hd_step : MemL2Loc d_step := memL2Loc_indicator_Ioc hd a b
      let d_sh : ℝ → Y := fun τ ↦ d_step (τ + a)
      have hd_sh : MemL2Loc d_sh := hd_step.shift ha_nn
      obtain ⟨yf, hyf_l2, hyf_ae, hyf_bd⟩ := hC_obs.2 hδ_pos.le hδ1 (hd_sh.comp_clm stab.L)
      have hyf_ae_ab : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
          ∃ hx : duhamelIntegral sys.semigroup (fun r ↦ stab.L (d_sh r)) (t - a) ∈
            sys.obsLambda.domain,
            yf (t - a) = sys.obsLambda ⟨duhamelIntegral sys.semigroup
              (fun r ↦ stab.L (d_sh r)) (t - a), hx⟩ :=
        ae_restrict_Ioc_sub_shift
          (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hba_le) hyf_ae)
      have hduh_sh : ∀ t : ℝ, t ∈ Ioc a b →
          duhamelIntegral sys.semigroup (fun s ↦ stab.L (y1 s)) t -
            duhamelIntegral sys.semigroup (fun s ↦ stab.L (y2 s)) t =
            duhamelIntegral sys.semigroup (fun r ↦ stab.L (d_sh r)) (t - a) := by
        intro t ht
        rw [← duhamelIntegral_sub sys.semigroup sys.isComplexLinear t
          (hy1.comp_clm stab.L) (hy2.comp_clm stab.L)]
        have heq_f : (fun s ↦ stab.L (y1 s) - stab.L (y2 s)) = fun s ↦ stab.L (d s) :=
          funext fun s ↦ (map_sub stab.L (y1 s) (y2 s)).symm
        rw [heq_f]
        have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1.le
        have htsplit : t = (t - a) + a := (sub_add_cancel t a).symm
        conv_lhs => rw [htsplit]
        rw [duhamelIntegral_cocycle sys.semigroup hta ha_nn (hd.comp_clm stab.L)]
        have ha_zero : duhamelIntegral sys.semigroup (fun s ↦ stab.L (d s)) a = 0 := by
          have hc : duhamelIntegral sys.semigroup (fun s ↦ stab.L (d s)) a =
              duhamelIntegral sys.semigroup (fun _ ↦ (0 : X)) a := by
            refine duhamelIntegral_congr sys.semigroup ?_
            filter_upwards [ih] with s hs
            rw [hs, map_zero]
          rw [hc, duhamelIntegral_zero_fun_local sys.semigroup sys.isComplexLinear]
        rw [ha_zero, map_zero, zero_add]
        refine duhamelIntegral_congr sys.semigroup ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hmem : τ + a ∈ Ioc a b := ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
        simp only [d_sh, d_step, Set.indicator_of_mem hmem]
      have hd_eq_yf : ∀ᵐ t ∂(volume.restrict (Ioc a b)), d t = yf (t - a) := by
        have hIoc_sub : Ioc a b ⊆ Ioc 0 T := Ioc_subset_Ioc ha_nn (min_le_left _ _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae_restrict_of_subset hIoc_sub hy0_eq,
          ae_restrict_of_ae_restrict_of_subset hIoc_sub h1,
          ae_restrict_of_ae_restrict_of_subset hIoc_sub h2, hyf_ae_ab]
          with t ht hy0t ⟨hx1, ho1⟩ ⟨hx2, ho2⟩ ⟨hxf, hof⟩
        have hsub_dom : (⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y1 s)) t, hx1⟩ :
            sys.obsLambda.domain) -
            ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y2 s)) t, hx2⟩ =
            ⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (d_sh r)) (t - a), hxf⟩ :=
          Subtype.ext (hduh_sh t ht)
        calc d t = (y0_1 t - y0_2 t) +
              (sys.obsLambda ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y1 s)) t, hx1⟩ -
                sys.obsLambda ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y2 s)) t, hx2⟩) := by
                dsimp only [d]; rw [ho1, ho2]; abel
          _ = 0 + sys.obsLambda ⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (d_sh r)) (t - a),
                hxf⟩ := by rw [hy0t, sub_self, ← sys.obsLambda.map_sub, hsub_dom]
          _ = yf (t - a) := by rw [zero_add, hof]
      have hint_d_ab : (∫ t in Ioc a b, ‖d t‖ ^ 2) ≤ (1 / 4) * ∫ t in Ioc a b, ‖d t‖ ^ 2 := by
        have hd_ab : IntegrableOn (fun t ↦ ‖d t‖ ^ 2) (Ioc a b) volume :=
          (hd.integrableOn_norm_sq (ha_nn.trans hab)).mono_set (Ioc_subset_Ioc_left ha_nn)
        have hcongr_d : (∫ t in Ioc a b, ‖d t‖ ^ 2) = ∫ t in Ioc a b, ‖yf (t - a)‖ ^ 2 := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          filter_upwards [ae_imp_of_ae_restrict hd_eq_yf] with t ht htm
          rw [ht htm]
        have hshift_yf : (∫ t in Ioc a b, ‖yf (t - a)‖ ^ 2) =
            ∫ τ in Ioc 0 (b - a), ‖yf τ‖ ^ 2 := by
          have h := integral_Ioc_shift_right_eq (fun t ↦ ‖yf (t - a)‖ ^ 2) hab
          simpa only [add_sub_cancel_right] using h
        have hmono_yf : (∫ τ in Ioc 0 (b - a), ‖yf τ‖ ^ 2) ≤ ∫ τ in Ioc 0 δ, ‖yf τ‖ ^ 2 :=
          setIntegral_mono_set (hyf_l2.integrableOn_norm_sq hδ_pos.le)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun τ hτ ↦ ⟨hτ.1, hτ.2.trans hba_le⟩)
        have hsh_bound : (∫ s in Ioc 0 δ, ‖stab.L (d_sh s)‖ ^ 2) ≤
            ‖stab.L‖ ^ 2 * ∫ t in Ioc a b, ‖d t‖ ^ 2 := by
          have hsplit_d : (∫ s in Ioc 0 δ, ‖stab.L (d_sh s)‖ ^ 2) =
              (∫ s in Ioc 0 (b - a), ‖stab.L (d_sh s)‖ ^ 2) +
                ∫ s in Ioc (b - a) δ, ‖stab.L (d_sh s)‖ ^ 2 :=
            (setIntegral_Ioc_split (fun s ↦ ‖stab.L (d_sh s)‖ ^ 2) (sub_nonneg.mpr hab) hba_le
              ((hd_sh.comp_clm stab.L).integrableOn_norm_sq hδ_pos.le)).symm
          have htail0 : (∫ s in Ioc (b - a) δ, ‖stab.L (d_sh s)‖ ^ 2) = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
            have hnot : s + a ∉ Ioc a b := fun hm ↦ by linarith [hs.1, hm.2]
            simp [d_sh, d_step, hnot]
          have hhead : (∫ s in Ioc 0 (b - a), ‖stab.L (d_sh s)‖ ^ 2) =
              ∫ t in Ioc a b, ‖stab.L (d t)‖ ^ 2 := by
            have heq : (∫ t in Ioc a b, ‖stab.L (d t)‖ ^ 2) =
                ∫ τ in Ioc 0 (b - a), ‖stab.L (d (τ + a))‖ ^ 2 :=
              integral_Ioc_shift_right_eq (fun t ↦ ‖stab.L (d t)‖ ^ 2) hab
            rw [heq]
            refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
            have hm : τ + a ∈ Ioc a b := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
            simp [d_sh, d_step, hm]
          rw [hsplit_d, htail0, add_zero, hhead]
          have hL_pt : (∫ t in Ioc a b, ‖stab.L (d t)‖ ^ 2) ≤
              ∫ t in Ioc a b, ‖stab.L‖ ^ 2 * ‖d t‖ ^ 2 := by
            refine integral_mono ((hd.comp_clm stab.L).integrableOn_norm_sq (ha_nn.trans hab)
                |>.mono_set (Ioc_subset_Ioc_left ha_nn))
              (hd_ab.const_mul _) fun t ↦ ?_
            exact (pow_le_pow_left₀ (norm_nonneg _) (stab.L.le_opNorm _) 2).trans_eq (mul_pow _ _ _)
          rwa [integral_const_mul] at hL_pt
        calc ∫ t in Ioc a b, ‖d t‖ ^ 2
            = ∫ t in Ioc a b, ‖yf (t - a)‖ ^ 2 := hcongr_d
          _ = ∫ τ in Ioc 0 (b - a), ‖yf τ‖ ^ 2 := hshift_yf
          _ ≤ ∫ τ in Ioc 0 δ, ‖yf τ‖ ^ 2 := hmono_yf
          _ ≤ δ * C_obs ^ 2 * ∫ s in Ioc 0 δ, ‖stab.L (d_sh s)‖ ^ 2 := hyf_bd
          _ ≤ δ * C_obs ^ 2 * (‖stab.L‖ ^ 2 * ∫ t in Ioc a b, ‖d t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsh_bound (by positivity)
          _ = (δ * C_obs ^ 2 * ‖stab.L‖ ^ 2) * ∫ t in Ioc a b, ‖d t‖ ^ 2 := by ring
          _ ≤ (1 / 4) * ∫ t in Ioc a b, ‖d t‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (deltaStep_mul_const_le stab)
                (integral_nonneg fun _ ↦ sq_nonneg _)
      have hint_zero : (∫ t in Ioc a b, ‖d t‖ ^ 2) = 0 := by
        have hnn : 0 ≤ ∫ t in Ioc a b, ‖d t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        linarith
      have hd_ab_ae : ∀ᵐ t ∂(volume.restrict (Ioc a b)), d t = 0 := by
        have hsq0 : ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖d t‖ ^ 2 = 0 := by
          have hd_int : Integrable (fun t ↦ ‖d t‖ ^ 2) (volume.restrict (Ioc a b)) :=
            (hd.integrableOn_norm_sq (ha_nn.trans hab)).mono_set (Ioc_subset_Ioc_left ha_nn)
          exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hd_int).mp hint_zero
        filter_upwards [hsq0] with t ht
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
      have hunion : Ioc 0 b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha_nn hab).symm
      rw [show (volume.restrict (Ioc 0 b)) = volume.restrict (Ioc 0 a ∪ Ioc a b) by rw [hunion]]
      rw [ae_restrict_union_iff]
      exact ⟨ih, hd_ab_ae⟩
  let N : ℕ := Nat.ceil (T / δ)
  have hTN : T ≤ (N : ℝ) * δ := by
    have h := Nat.le_ceil (T / δ)
    exact (div_le_iff₀ hδ_pos).mp h
  have hres := hstep N
  rw [min_eq_left hTN] at hres
  filter_upwards [hres] with t ht
  exact sub_eq_zero.mp ht

private structure StepData (sys : RegularLinearSystem X U Y) (stab : FeedbackStabilizable sys)
    (y0 : ℝ → Y) (M_step : ℕ → ℝ) (n : ℕ) where
  y : ℝ → Y
  hy_l2 : MemL2Loc y
  hsupp : ∀ t : ℝ, (n : ℝ) * deltaStep stab < t → y t = 0
  heq : ∀ᵐ t ∂(volume.restrict (Ioc 0 ((n : ℝ) * deltaStep stab))),
    ∃ hx : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t ∈ sys.obsLambda.domain,
      y t = y0 t + sys.obsLambda ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hx⟩
  hbd : ∫ t in Ioc 0 ((n : ℝ) * deltaStep stab), ‖y t‖ ^ 2 ≤
    M_step n ^ 2 * ∫ t in Ioc 0 ((n : ℝ) * deltaStep stab), ‖y0 t‖ ^ 2

private noncomputable def stepBoundSeq (sys : RegularLinearSystem X U Y)
    (stab : FeedbackStabilizable sys) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let C_unf := (sys.unforced_obs_l2).choose
    let C_du := (duhamelIntegral_bound_of_le sys.semigroup
      (mul_nonneg (Nat.cast_nonneg n) (deltaStep_pos stab).le)).choose
    Real.sqrt (8 + (1 + 8 * C_unf ^ 2 * C_du ^ 2 * ‖stab.L‖ ^ 2) * stepBoundSeq sys stab n ^ 2)

private theorem stepBoundSeq_nonneg (n : ℕ) : 0 ≤ stepBoundSeq sys stab n := by
  cases n with
  | zero => exact le_rfl
  | succ _ => exact Real.sqrt_nonneg _

theorem exists_l2_duhamel_feedback_sol :
    ∃ C_fb : ℝ, 0 ≤ C_fb ∧ ∀ (y0 : ℝ → Y), MemL2Loc y0 →
      ∃ y : ℝ → Y, MemL2Loc y ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t ∈ sys.obsLambda.domain,
            y t = y0 t + sys.obsLambda
              ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hx⟩) ∧
        ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_fb ^ 2 * ∫ t in Ioc 0 1, ‖y0 t‖ ^ 2 := by
  let δ := deltaStep stab
  have hδ_pos : 0 < δ := deltaStep_pos stab
  have hδ1 : δ ≤ 1 := deltaStep_le_one stab
  let M_step := stepBoundSeq sys stab
  have hstep_seq_ex : ∀ (y0 : ℝ → Y), MemL2Loc y0 →
      ∃ seq : ∀ n : ℕ, StepData sys stab y0 M_step n,
        ∀ (m n : ℕ), m ≤ n → ∀ t : ℝ, t ≤ (m : ℝ) * δ → (seq n).y t = (seq m).y t := by
    intro y0 hy0
    let stepZero : StepData sys stab y0 M_step 0 :=
      { y := fun _ ↦ 0
        hy_l2 := MemL2Loc.zero
        hsupp := fun _ _ ↦ rfl
        heq := by simp
        hbd := by simp }
    have stepSucc : ∀ (n : ℕ) (s : StepData sys stab y0 M_step n),
        ∃ s' : StepData sys stab y0 M_step (n + 1),
          ∀ t : ℝ, t ≤ (n : ℝ) * δ → s'.y t = s.y t := by
      intro n s
      let a : ℝ := (n : ℝ) * δ
      let b : ℝ := ((n + 1 : ℕ) : ℝ) * δ
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hδ_pos.le
      have hb_nn : 0 ≤ b := mul_nonneg (Nat.cast_nonneg (n + 1)) hδ_pos.le
      have hab : a ≤ b := by dsimp [a, b]; push_cast; nlinarith [hδ_pos]
      have hba_eq : b - a = δ := by dsimp [a, b]; push_cast; ring
      have ha_add : a + δ = b := by linarith
      let w_n : X := duhamelIntegral sys.semigroup (fun r ↦ stab.L (s.y r)) a
      let C_unf := (sys.unforced_obs_l2).choose
      have hC_unf := (sys.unforced_obs_l2).choose_spec
      obtain ⟨y_w, hyw_l2, hyw_ae, hyw_bd⟩ := hC_unf.2 w_n
      let f_step : ℝ → Y := fun τ ↦ y0 (τ + a) + y_w τ
      have hf_step : MemL2Loc f_step := (hy0.shift ha_nn).add hyw_l2
      obtain ⟨z, hz_sm, hz_l2, hz_supp, hz_ae, hz_bd⟩ := solveLocalStep stab f_step hf_step
      let z_ind : ℝ → Y := (Ioc a b).indicator (fun t ↦ z (t - a))
      have hz_ind_l2 : MemL2Loc z_ind := by
        have hz_sh_meas : AEStronglyMeasurable (fun t ↦ z (t - a))
            (volume.restrict (Ioi 0)) :=
          (hz_sm.comp_measurable (measurable_id.sub_const a)).aestronglyMeasurable
        have hz_ab_sq : IntegrableOn (fun t ↦ ‖z (t - a)‖ ^ 2) (Ioc a b) volume := by
          rw [← ha_add]
          exact integrableOn_sq_sub_const_Ioc hδ_pos.le (hz_l2.integrableOn_norm_sq hδ_pos.le)
        refine ⟨hz_sh_meas.indicator measurableSet_Ioc, fun T _ ↦ ?_⟩
        have hfun : (fun t ↦ ‖z_ind t‖ ^ 2) =
            (Ioc a b).indicator (fun t ↦ ‖z (t - a)‖ ^ 2) := by
          ext t; by_cases ht : t ∈ Ioc a b <;> simp [z_ind, ht]
        rw [hfun]
        exact ((integrable_indicator_iff measurableSet_Ioc).mpr hz_ab_sq).integrableOn
      let y_next : ℝ → Y := fun t ↦ s.y t + z_ind t
      have hy_next_l2 : MemL2Loc y_next := s.hy_l2.add hz_ind_l2
      have hy_next_le : ∀ t : ℝ, t ≤ a → y_next t = s.y t := fun t ht ↦ by
        have hnot : t ∉ Ioc a b := fun h ↦ by linarith [h.1]
        simp [y_next, z_ind, hnot]
      have hy_next_supp : ∀ t : ℝ, b < t → y_next t = 0 := fun t ht ↦ by
        have hs0 : s.y t = 0 := s.hsupp t (lt_of_le_of_lt hab ht)
        have hnot : t ∉ Ioc a b := fun h ↦ by linarith [h.2]
        simp [y_next, z_ind, hs0, hnot]
      have hy_next_eq : ∀ᵐ t ∂(volume.restrict (Ioc 0 b)),
          ∃ hx : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) t ∈
            sys.obsLambda.domain,
            y_next t = y0 t + sys.obsLambda ⟨duhamelIntegral sys.semigroup
              (fun r ↦ stab.L (y_next r)) t, hx⟩ := by
        have heq_0a : ∀ᵐ t ∂(volume.restrict (Ioc 0 a)),
            ∃ hx : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) t ∈
              sys.obsLambda.domain,
              y_next t = y0 t + sys.obsLambda ⟨duhamelIntegral sys.semigroup
                (fun r ↦ stab.L (y_next r)) t, hx⟩ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc, s.heq] with t ht ⟨hx, hst⟩
          have hdu_eq : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) t =
              duhamelIntegral sys.semigroup (fun r ↦ stab.L (s.y r)) t := by
            refine duhamelIntegral_congr sys.semigroup ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            rw [hy_next_le r (hr.2.trans ht.2)]
          have hx' : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) t ∈
              sys.obsLambda.domain := hdu_eq ▸ hx
          refine ⟨hx', ?_⟩
          have hsub : (⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) t, hx'⟩ :
              sys.obsLambda.domain) =
              ⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (s.y r)) t, hx⟩ :=
            Subtype.ext hdu_eq
          rw [hy_next_le t ht.2, hst, hsub]
        have heq_ab : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
            ∃ hx : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) t ∈
              sys.obsLambda.domain,
              y_next t = y0 t + sys.obsLambda ⟨duhamelIntegral sys.semigroup
                (fun r ↦ stab.L (y_next r)) t, hx⟩ := by
          have hyw_sh : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
              ∃ hx : sys.semigroup.realOperator (t - a) w_n ∈ sys.obsLambda.domain,
                y_w (t - a) = sys.obsLambda ⟨sys.semigroup.realOperator (t - a) w_n, hx⟩ := by
            refine ae_restrict_Ioc_sub_shift (P := fun r ↦
              ∃ hx : sys.semigroup.realOperator r w_n ∈ sys.obsLambda.domain,
                y_w r = sys.obsLambda ⟨sys.semigroup.realOperator r w_n, hx⟩) ?_
            rw [hba_eq]
            exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hyw_ae
          have hz_sh : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
              ∃ hx : duhamelIntegral sys.semigroup (fun r ↦ stab.L (z r)) (t - a) ∈
                sys.obsLambda.domain,
                z (t - a) = f_step (t - a) + sys.obsLambda ⟨duhamelIntegral sys.semigroup
                  (fun r ↦ stab.L (z r)) (t - a), hx⟩ := by
            refine ae_restrict_Ioc_sub_shift (P := fun r ↦
              ∃ hx : duhamelIntegral sys.semigroup (fun s ↦ stab.L (z s)) r ∈ sys.obsLambda.domain,
                z r = f_step r + sys.obsLambda ⟨duhamelIntegral sys.semigroup
                  (fun s ↦ stab.L (z s)) r, hx⟩) ?_
            rwa [hba_eq]
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hyw_sh, hz_sh]
            with t ht ⟨hxw, hywt⟩ ⟨hxz, hzt⟩
          have hdu_split : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) t =
              sys.semigroup.realOperator (t - a) w_n +
                duhamelIntegral sys.semigroup (fun r ↦ stab.L (z r)) (t - a) := by
            have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1.le
            have hts : t = (t - a) + a := (sub_add_cancel t a).symm
            conv_lhs => rw [hts]
            rw [duhamelIntegral_cocycle sys.semigroup hta ha_nn (hy_next_l2.comp_clm stab.L)]
            have ha_du : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) a = w_n := by
              refine duhamelIntegral_congr sys.semigroup ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              rw [hy_next_le r hr.2]
            have hsh_du : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next (r + a))) (t - a) =
                duhamelIntegral sys.semigroup (fun r ↦ stab.L (z r)) (t - a) := by
              refine duhamelIntegral_congr sys.semigroup ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              have hgt : a < r + a := by linarith [hr.1]
              have hle : r + a ≤ b := by linarith [hr.2, ht.2]
              have hs0 : s.y (r + a) = 0 := s.hsupp (r + a) hgt
              have hmem : r + a ∈ Ioc a b := ⟨hgt, hle⟩
              simp only [y_next, z_ind, hs0, zero_add, Set.indicator_of_mem hmem]
              rw [add_sub_cancel_right]
            rw [ha_du, hsh_du]
          have hx_tot : duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) t ∈
              sys.obsLambda.domain :=
            hdu_split ▸ sys.obsLambda.domain.add_mem hxw hxz
          refine ⟨hx_tot, ?_⟩
          have hsub_dom : (⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (y_next r)) t, hx_tot⟩ :
              sys.obsLambda.domain) =
              ⟨sys.semigroup.realOperator (t - a) w_n, hxw⟩ +
                ⟨duhamelIntegral sys.semigroup (fun r ↦ stab.L (z r)) (t - a), hxz⟩ :=
            Subtype.ext hdu_split
          have hyn_val : y_next t = z (t - a) := by
            have hs0 : s.y t = 0 := s.hsupp t ht.1
            simp only [y_next, z_ind, hs0, zero_add, Set.indicator_of_mem ht]
          have hf_val : f_step (t - a) = y0 t + y_w (t - a) := by
            simp only [f_step, sub_add_cancel]
          rw [hyn_val, hzt, hf_val, hsub_dom, sys.obsLambda.map_add, ← hywt]
          abel
        have hunion : Ioc 0 b = Ioc 0 a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha_nn hab).symm
        rw [show (volume.restrict (Ioc 0 b)) = volume.restrict (Ioc 0 a ∪ Ioc a b) by rw [hunion]]
        rw [ae_restrict_union_iff]
        exact ⟨heq_0a, heq_ab⟩
      have hy_next_bd : ∫ t in Ioc 0 b, ‖y_next t‖ ^ 2 ≤
          M_step (n + 1) ^ 2 * ∫ t in Ioc 0 b, ‖y0 t‖ ^ 2 := by
        let C_du := (duhamelIntegral_bound_of_le sys.semigroup ha_nn).choose
        have hC_du := (duhamelIntegral_bound_of_le sys.semigroup ha_nn).choose_spec
        have hM_sq : M_step (n + 1) ^ 2 =
            8 + (1 + 8 * C_unf ^ 2 * C_du ^ 2 * ‖stab.L‖ ^ 2) * M_step n ^ 2 := by
          dsimp [M_step, stepBoundSeq]
          exact Real.sq_sqrt (by positivity)
        have hsplit_yn : (∫ t in Ioc 0 b, ‖y_next t‖ ^ 2) =
            (∫ t in Ioc 0 a, ‖y_next t‖ ^ 2) + ∫ t in Ioc a b, ‖y_next t‖ ^ 2 :=
          (setIntegral_Ioc_split (fun t ↦ ‖y_next t‖ ^ 2) ha_nn hab
            (hy_next_l2.integrableOn_norm_sq hb_nn)).symm
        have hhead_yn : (∫ t in Ioc 0 a, ‖y_next t‖ ^ 2) = ∫ t in Ioc 0 a, ‖s.y t‖ ^ 2 :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hy_next_le t ht.2]
        have htail_yn : (∫ t in Ioc a b, ‖y_next t‖ ^ 2) = ∫ τ in Ioc 0 δ, ‖z τ‖ ^ 2 := by
          have h1 : (∫ t in Ioc a b, ‖y_next t‖ ^ 2) = ∫ t in Ioc a b, ‖z (t - a)‖ ^ 2 :=
            setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
              simp [y_next, z_ind, s.hsupp t ht.1, ht]
          rw [h1, integral_Ioc_shift_right_eq (fun t ↦ ‖z (t - a)‖ ^ 2) hab, hba_eq]
          simp only [add_sub_cancel_right]
        have hf_bd : (∫ τ in Ioc 0 δ, ‖f_step τ‖ ^ 2) ≤
            2 * (∫ τ in Ioc 0 δ, ‖y0 (τ + a)‖ ^ 2) + 2 * ∫ τ in Ioc 0 δ, ‖y_w τ‖ ^ 2 := by
          have hpt : (∫ τ in Ioc 0 δ, ‖f_step τ‖ ^ 2) ≤
              ∫ τ in Ioc 0 δ, (2 * ‖y0 (τ + a)‖ ^ 2 + 2 * ‖y_w τ‖ ^ 2) := by
            refine integral_mono (hf_step.integrableOn_norm_sq hδ_pos.le)
              ((((hy0.shift ha_nn).integrableOn_norm_sq hδ_pos.le).const_mul 2).add
                ((hyw_l2.integrableOn_norm_sq hδ_pos.le).const_mul 2)) fun τ ↦ ?_
            have htri := norm_add_le (y0 (τ + a)) (y_w τ)
            nlinarith [norm_nonneg (f_step τ), norm_nonneg (y0 (τ + a)), norm_nonneg (y_w τ),
              sq_nonneg (‖y0 (τ + a)‖ - ‖y_w τ‖)]
          rwa [integral_add (((hy0.shift ha_nn).integrableOn_norm_sq hδ_pos.le).const_mul 2)
            ((hyw_l2.integrableOn_norm_sq hδ_pos.le).const_mul 2),
            integral_const_mul, integral_const_mul] at hpt
        have hy0_tail_le : (∫ τ in Ioc 0 δ, ‖y0 (τ + a)‖ ^ 2) ≤ ∫ t in Ioc 0 b, ‖y0 t‖ ^ 2 := by
          have h1 : (∫ τ in Ioc 0 δ, ‖y0 (τ + a)‖ ^ 2) = ∫ t in Ioc a b, ‖y0 t‖ ^ 2 := by
            rw [integral_Ioc_shift_right_eq (fun t ↦ ‖y0 t‖ ^ 2) hab, hba_eq]
          rw [h1]
          exact setIntegral_mono_set (hy0.integrableOn_norm_sq hb_nn)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun t ht ↦ ⟨lt_of_le_of_lt ha_nn ht.1, ht.2⟩)
        have hyw_δ_le : (∫ τ in Ioc 0 δ, ‖y_w τ‖ ^ 2) ≤ C_unf ^ 2 * ‖w_n‖ ^ 2 :=
          (setIntegral_mono_set (hyw_l2.integrableOn_norm_sq zero_le_one)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun τ (hτ : τ ∈ Ioc 0 δ) ↦ ⟨hτ.1, hτ.2.trans hδ1⟩)).trans
            hyw_bd
        have hwn_sq : ‖w_n‖ ^ 2 ≤ C_du ^ 2 * (‖stab.L‖ ^ 2 * ∫ t in Ioc 0 a, ‖s.y t‖ ^ 2) := by
          have h1 := hC_du.2 ha_nn le_rfl (s.hy_l2.comp_clm stab.L)
          have hL : (∫ t in Ioc 0 a, ‖stab.L (s.y t)‖ ^ 2) ≤
              ‖stab.L‖ ^ 2 * ∫ t in Ioc 0 a, ‖s.y t‖ ^ 2 := by
            have hpt : (∫ t in Ioc 0 a, ‖stab.L (s.y t)‖ ^ 2) ≤
                ∫ t in Ioc 0 a, ‖stab.L‖ ^ 2 * ‖s.y t‖ ^ 2 := by
              refine integral_mono ((s.hy_l2.comp_clm stab.L).integrableOn_norm_sq ha_nn)
                ((s.hy_l2.integrableOn_norm_sq ha_nn).const_mul _) fun t ↦ ?_
              exact (pow_le_pow_left₀ (norm_nonneg _) (stab.L.le_opNorm _) 2).trans_eq
                (mul_pow _ _ _)
            rwa [integral_const_mul] at hpt
          exact h1.trans (mul_le_mul_of_nonneg_left hL (sq_nonneg C_du))
        have hy0_a_le : (∫ t in Ioc 0 a, ‖y0 t‖ ^ 2) ≤ ∫ t in Ioc 0 b, ‖y0 t‖ ^ 2 :=
          setIntegral_mono_set (hy0.integrableOn_norm_sq hb_nn)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans hab⟩)
        have hsy_bd : (∫ t in Ioc 0 a, ‖s.y t‖ ^ 2) ≤
            M_step n ^ 2 * ∫ t in Ioc 0 b, ‖y0 t‖ ^ 2 :=
          s.hbd.trans (mul_le_mul_of_nonneg_left hy0_a_le (sq_nonneg _))
        rw [hsplit_yn, hhead_yn, htail_yn, hM_sq]
        have hz_le : ∫ τ in Ioc 0 δ, ‖z τ‖ ^ 2 ≤
            8 * (∫ t in Ioc 0 b, ‖y0 t‖ ^ 2) +
              (8 * C_unf ^ 2 * C_du ^ 2 * ‖stab.L‖ ^ 2) * (∫ t in Ioc 0 a, ‖s.y t‖ ^ 2) := by
          calc ∫ τ in Ioc 0 δ, ‖z τ‖ ^ 2
              ≤ 4 * ∫ τ in Ioc 0 δ, ‖f_step τ‖ ^ 2 := hz_bd
            _ ≤ 4 * (2 * (∫ τ in Ioc 0 δ, ‖y0 (τ + a)‖ ^ 2) +
                  2 * ∫ τ in Ioc 0 δ, ‖y_w τ‖ ^ 2) := by linarith
            _ = 8 * (∫ τ in Ioc 0 δ, ‖y0 (τ + a)‖ ^ 2) + 8 * ∫ τ in Ioc 0 δ, ‖y_w τ‖ ^ 2 := by
                ring
            _ ≤ 8 * (∫ t in Ioc 0 b, ‖y0 t‖ ^ 2) +
                  8 * (C_unf ^ 2 * (C_du ^ 2 * (‖stab.L‖ ^ 2 * ∫ t in Ioc 0 a, ‖s.y t‖ ^ 2))) := by
                gcongr; exact hyw_δ_le.trans (mul_le_mul_of_nonneg_left hwn_sq (sq_nonneg C_unf))
            _ = 8 * (∫ t in Ioc 0 b, ‖y0 t‖ ^ 2) +
                  (8 * C_unf ^ 2 * C_du ^ 2 * ‖stab.L‖ ^ 2) * ∫ t in Ioc 0 a, ‖s.y t‖ ^ 2 := by
                ring
        calc (∫ t in Ioc 0 a, ‖s.y t‖ ^ 2) + ∫ τ in Ioc 0 δ, ‖z τ‖ ^ 2
            ≤ 8 * (∫ t in Ioc 0 b, ‖y0 t‖ ^ 2) +
                (1 + 8 * C_unf ^ 2 * C_du ^ 2 * ‖stab.L‖ ^ 2) * ∫ t in Ioc 0 a, ‖s.y t‖ ^ 2 := by
              linarith
          _ ≤ 8 * (∫ t in Ioc 0 b, ‖y0 t‖ ^ 2) +
                (1 + 8 * C_unf ^ 2 * C_du ^ 2 * ‖stab.L‖ ^ 2) *
                  (M_step n ^ 2 * ∫ t in Ioc 0 b, ‖y0 t‖ ^ 2) := by
              gcongr
          _ = (8 + (1 + 8 * C_unf ^ 2 * C_du ^ 2 * ‖stab.L‖ ^ 2) * M_step n ^ 2) *
                ∫ t in Ioc 0 b, ‖y0 t‖ ^ 2 := by ring
      exact ⟨⟨y_next, hy_next_l2, hy_next_supp, hy_next_eq, hy_next_bd⟩, hy_next_le⟩
    let seq : ∀ n : ℕ, StepData sys stab y0 M_step n :=
      Nat.rec stepZero (fun n s ↦ (stepSucc n s).choose)
    have hagree : ∀ (m n : ℕ), m ≤ n → ∀ t : ℝ, t ≤ (m : ℝ) * δ → (seq n).y t = (seq m).y t := by
      intro m n hmn t ht
      induction hmn with
      | refl => rfl
      | @step k hmk ih =>
        have ht_k : t ≤ (k : ℝ) * δ := ht.trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr hmk) hδ_pos.le)
        exact ((stepSucc k (seq k)).choose_spec t ht_k).trans ih
    exact ⟨seq, hagree⟩
  let N1 : ℕ := Nat.ceil (1 / δ)
  have h1N : 1 ≤ (N1 : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil (1 / δ))
  refine ⟨M_step N1, stepBoundSeq_nonneg stab N1, fun y0 hy0 ↦ ?_⟩
  obtain ⟨seq, hagree⟩ := hstep_seq_ex y0 hy0
  let y : ℝ → Y := fun t ↦ if 0 < t then (seq (Nat.ceil (t / δ))).y t else 0
  have hy_eq_seq : ∀ (m : ℕ) {t : ℝ}, t ∈ Ioc 0 ((m : ℝ) * δ) → y t = (seq m).y t := by
    intro m t ht
    have hm_ge : Nat.ceil (t / δ) ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ hδ_pos).mpr ht.2)
    have hceil_ge : t ≤ (Nat.ceil (t / δ) : ℝ) * δ :=
      (div_le_iff₀ hδ_pos).mp (Nat.le_ceil (t / δ))
    simp only [y, ht.1, ↓reduceIte]
    exact (hagree (Nat.ceil (t / δ)) m hm_ge t hceil_ge).symm
  have hy_l2 : MemL2Loc y := by
    have haesm : AEStronglyMeasurable y (volume.restrict (Ioi 0)) := by
      have hu : Ioi (0 : ℝ) = ⋃ m : ℕ, Ioc (0 : ℝ) ((m : ℝ) * δ) := by
        ext t
        simp only [mem_Ioi, mem_iUnion, mem_Ioc]
        refine ⟨fun ht ↦ ⟨Nat.ceil (t / δ), ht, (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)⟩,
          fun ⟨_, ht, _⟩ ↦ ht⟩
      rw [hu, aestronglyMeasurable_iUnion_iff]
      intro m
      have heq_m : y =ᵐ[volume.restrict (Ioc 0 ((m : ℝ) * δ))] (seq m).y := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hy_eq_seq m ht
      exact ((seq m).hy_l2.1.mono_set Ioc_subset_Ioi_self).congr heq_m.symm
    refine ⟨haesm, fun T hT ↦ ?_⟩
    let m : ℕ := Nat.ceil (T / δ)
    have hTm : T ≤ (m : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil (T / δ))
    have h_int_m : IntegrableOn (fun t ↦ ‖y t‖ ^ 2) (Ioc 0 ((m : ℝ) * δ)) volume := by
      refine ((seq m).hy_l2.integrableOn_norm_sq
        (mul_nonneg (Nat.cast_nonneg m) hδ_pos.le)).congr_fun ?_ measurableSet_Ioc
      intro t ht
      dsimp only
      rw [hy_eq_seq m ht]
    exact h_int_m.mono_set (Ioc_subset_Ioc_right hTm)
  have hy_ae_Ioi : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∃ hx : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t ∈ sys.obsLambda.domain,
        y t = y0 t + sys.obsLambda
          ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hx⟩ := by
    have hu : Ioi (0 : ℝ) = ⋃ m : ℕ, Ioc (0 : ℝ) ((m : ℝ) * δ) := by
      ext t
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      refine ⟨fun ht ↦ ⟨Nat.ceil (t / δ), ht, (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)⟩,
        fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hu, ae_restrict_iUnion_iff]
    intro m
    filter_upwards [ae_restrict_mem measurableSet_Ioc, (seq m).heq] with t ht ⟨hx, hmt⟩
    have hdu : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t =
        duhamelIntegral sys.semigroup (fun s ↦ stab.L ((seq m).y s)) t := by
      refine duhamelIntegral_congr sys.semigroup ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [hy_eq_seq m ⟨hs.1, hs.2.trans ht.2⟩]
    have hx' : duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t ∈ sys.obsLambda.domain :=
      hdu ▸ hx
    refine ⟨hx', ?_⟩
    have hsub : (⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hx'⟩ :
        sys.obsLambda.domain) =
        ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L ((seq m).y s)) t, hx⟩ := Subtype.ext hdu
    rw [hy_eq_seq m ht, hmt, hsub]
  let y0_1 : ℝ → Y := (Ioc 0 1).indicator y0
  have hy0_1_l2 : MemL2Loc y0_1 := memL2Loc_indicator_Ioc hy0 0 1
  obtain ⟨seq1, hagree1⟩ := hstep_seq_ex y0_1 hy0_1_l2
  let y1_N : ℝ → Y := (seq1 N1).y
  have huniq_1 : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), y t = y1_N t := by
    refine l2_duhamel_feedback_unique_Ioc stab zero_le_one hy_l2 (seq1 N1).hy_l2 ?_
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hy_ae_Ioi)
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right h1N) (seq1 N1).heq)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp [y0_1, Set.indicator_of_mem ht]
  have hy_bd_1 : ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ M_step N1 ^ 2 * ∫ t in Ioc 0 1, ‖y0 t‖ ^ 2 := by
    have hcongr_y : (∫ t in Ioc 0 1, ‖y t‖ ^ 2) = ∫ t in Ioc 0 1, ‖y1_N t‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_imp_of_ae_restrict huniq_1] with t ht htm
      rw [ht htm]
    have hmono_y1 : (∫ t in Ioc 0 1, ‖y1_N t‖ ^ 2) ≤
        ∫ t in Ioc 0 ((N1 : ℝ) * δ), ‖y1_N t‖ ^ 2 :=
      setIntegral_mono_set ((seq1 N1).hy_l2.integrableOn_norm_sq
          (mul_nonneg (Nat.cast_nonneg N1) hδ_pos.le))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun t ht ↦ ⟨ht.1, ht.2.trans h1N⟩)
    have hy0_1_int : (∫ t in Ioc 0 ((N1 : ℝ) * δ), ‖y0_1 t‖ ^ 2) =
        ∫ t in Ioc 0 1, ‖y0 t‖ ^ 2 := by
      have hsplit : (∫ t in Ioc 0 ((N1 : ℝ) * δ), ‖y0_1 t‖ ^ 2) =
          (∫ t in Ioc 0 1, ‖y0_1 t‖ ^ 2) + ∫ t in Ioc 1 ((N1 : ℝ) * δ), ‖y0_1 t‖ ^ 2 :=
        (setIntegral_Ioc_split (fun t ↦ ‖y0_1 t‖ ^ 2) zero_le_one h1N
          (hy0_1_l2.integrableOn_norm_sq (mul_nonneg (Nat.cast_nonneg N1) hδ_pos.le))).symm
      have htail0 : (∫ t in Ioc 1 ((N1 : ℝ) * δ), ‖y0_1 t‖ ^ 2) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have hnot : t ∉ Ioc 0 1 := fun hm ↦ by linarith [ht.1, hm.2]
        simp [y0_1, hnot]
      have hhead : (∫ t in Ioc 0 1, ‖y0_1 t‖ ^ 2) = ∫ t in Ioc 0 1, ‖y0 t‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [y0_1, ht]
      rw [hsplit, htail0, add_zero, hhead]
    rw [hcongr_y]
    calc ∫ t in Ioc 0 1, ‖y1_N t‖ ^ 2
        ≤ ∫ t in Ioc 0 ((N1 : ℝ) * δ), ‖y1_N t‖ ^ 2 := hmono_y1
      _ ≤ M_step N1 ^ 2 * ∫ t in Ioc 0 ((N1 : ℝ) * δ), ‖y0_1 t‖ ^ 2 := (seq1 N1).hbd
      _ = M_step N1 ^ 2 * ∫ t in Ioc 0 1, ‖y0 t‖ ^ 2 := by rw [hy0_1_int]
  exact ⟨y, hy_l2, hy_ae_Ioi, hy_bd_1⟩

/-! ### 3. Unforced and State-Input Observation Regularity for $T_L$ -/

private theorem outputInjection_unforced_obs_l2_with_weak :
    ∃ C_Lobs : ℝ, 0 ≤ C_Lobs ∧ ∀ x0 : X,
      ∃ y : ℝ → Y, MemL2Loc y ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : stab.outputInjectionSemigroup.realOperator t x0 ∈ sys.obsLambda.domain,
            y t = sys.obsLambda ⟨stab.outputInjectionSemigroup.realOperator t x0, hx⟩) ∧
        (∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_Lobs ^ 2 * ‖x0‖ ^ 2) ∧
        ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
          ⟪stab.outputInjectionSemigroup.realOperator t x0 - x0, (phi : X)⟫_ℂ =
            ∫ s in Ioc 0 t,
              (⟪stab.outputInjectionSemigroup.realOperator s x0, sys.generator.adjoint phi⟫_ℂ +
                ⟪stab.L (y s), (phi : X)⟫_ℂ) := by
  obtain ⟨C_obs, hCobs_nn, hunf⟩ := sys.unforced_obs_l2
  obtain ⟨C_fb, hCfb_nn, hfb⟩ := exists_l2_duhamel_feedback_sol stab
  refine ⟨C_fb * C_obs, mul_nonneg hCfb_nn hCobs_nn, fun x0 ↦ ?_⟩
  obtain ⟨y0, hy0_l2, hy0_ae, hy0_bd⟩ := hunf x0
  obtain ⟨y, hy_l2, hy_ae, hy_bd⟩ := hfb y0 hy0_l2
  let d : ℝ → X := fun t ↦
    sys.semigroup.realOperator t x0 + duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t
  have hd_cont : ContinuousOn d (Ici 0) :=
    (sys.semigroup.realOperator_continuousOn_Ici x0).add
      (duhamelIntegral_continuousOn sys.semigroup (hy_l2.comp_clm stab.L))
  have hd0 : d 0 = x0 := by
    simp [d, sys.semigroup.realOperator_zero, duhamelIntegral_zero_time]
  have hd_ae : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∃ hx : d t ∈ sys.obsLambda.domain, y t = sys.obsLambda ⟨d t, hx⟩ := by
    filter_upwards [hy0_ae, hy_ae] with t ⟨hx0, hy0t⟩ ⟨hxd, hyd⟩
    have hx : d t ∈ sys.obsLambda.domain := sys.obsLambda.domain.add_mem hx0 hxd
    refine ⟨hx, ?_⟩
    have hsub : (⟨d t, hx⟩ : sys.obsLambda.domain) =
        ⟨sys.semigroup.realOperator t x0, hx0⟩ +
          ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hxd⟩ := rfl
    rw [hyd, hsub, sys.obsLambda.map_add, hy0t]
  have hd_weak : ∀ (t : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ t →
      ⟪d t - x0, (phi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, (⟪d s, sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (y s), (phi : X)⟫_ℂ) := by
    intro t phi ht
    have h1 := realOperator_weak sys.semigroup sys.isComplexLinear x0 t phi ht
    change ⟪sys.semigroup.realOperator t x0 - x0, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t, ⟪sys.semigroup.realOperator s x0, sys.generator.adjoint phi⟫_ℂ at h1
    have h2 := duhamelIntegral_weak sys.semigroup sys.isComplexLinear (hy_l2.comp_clm stab.L)
      t phi ht
    change ⟪duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, (phi : X)⟫_ℂ =
      ∫ s in Ioc 0 t, (⟪duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) s,
        sys.generator.adjoint phi⟫_ℂ + ⟪stab.L (y s), (phi : X)⟫_ℂ) at h2
    have hsub : d t - x0 = (sys.semigroup.realOperator t x0 - x0) +
        duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t := by dsimp [d]; abel
    rw [hsub, inner_add_left, h1, h2]
    have hiT : IntegrableOn (fun s ↦ sys.semigroup.realOperator s x0) (Ioc 0 t) volume :=
      ((sys.semigroup.realOperator_continuousOn_Ici x0 |>.mono
        Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hiD : IntegrableOn (duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)))
        (Ioc 0 t) volume :=
      ((duhamelIntegral_continuousOn sys.semigroup (hy_l2.comp_clm stab.L) |>.mono
        Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hiL : IntegrableOn (fun s ↦ stab.L (y s)) (Ioc 0 t) volume :=
      (hy_l2.comp_clm stab.L).integrableOn ht
    have hadd := (integral_add (integrable_inner_left hiT (sys.generator.adjoint phi))
      ((integrable_inner_left hiD (sys.generator.adjoint phi)).add
        (integrable_inner_left hiL (phi : X)))).symm
    dsimp only [Pi.add_apply] at hadd
    rw [hadd]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [d, inner_add_left]
    ring
  have hd_eq_TL : ∀ {t : ℝ}, 0 ≤ t → d t = stab.outputInjectionSemigroup.realOperator t x0 :=
    stab.outputInjection_weak_unique hd_cont hd0 hy_l2 hd_ae hd_weak
  refine ⟨y, hy_l2, ?_, ?_, fun t phi ht ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hd_ae] with t ht ⟨hx, hyt⟩
    have hdt := hd_eq_TL ht.le
    have hx' : stab.outputInjectionSemigroup.realOperator t x0 ∈ sys.obsLambda.domain := hdt ▸ hx
    refine ⟨hx', ?_⟩
    exact hyt.trans (congrArg sys.obsLambda (Subtype.ext hdt))
  · calc ∫ t in Ioc 0 1, ‖y t‖ ^ 2
        ≤ C_fb ^ 2 * ∫ t in Ioc 0 1, ‖y0 t‖ ^ 2 := hy_bd
      _ ≤ C_fb ^ 2 * (C_obs ^ 2 * ‖x0‖ ^ 2) := mul_le_mul_of_nonneg_left hy0_bd (sq_nonneg _)
      _ = (C_fb * C_obs) ^ 2 * ‖x0‖ ^ 2 := by ring
  · have hdt := hd_eq_TL ht
    rw [← hdt, hd_weak t phi ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [hd_eq_TL hs.1.le]

/-- Unforced observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$ admissibility
for the output-injection semigroup $T_L(t) x_0$. -/
theorem outputInjection_unforced_obs_l2 :
    ∃ C_Lobs : ℝ, 0 ≤ C_Lobs ∧ ∀ x0 : X,
      ∃ y : ℝ → Y, MemL2Loc y ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : stab.outputInjectionSemigroup.realOperator t x0 ∈ sys.obsLambda.domain,
            y t = sys.obsLambda ⟨stab.outputInjectionSemigroup.realOperator t x0, hx⟩) ∧
        ∫ t in Ioc 0 1, ‖y t‖ ^ 2 ≤ C_Lobs ^ 2 * ‖x0‖ ^ 2 := by
  obtain ⟨C_Lobs, hC_nn, h⟩ := outputInjection_unforced_obs_l2_with_weak stab
  exact ⟨C_Lobs, hC_nn, fun x0 ↦ let ⟨y, hl2, hae, hbd, _⟩ := h x0; ⟨y, hl2, hae, hbd⟩⟩

/-- Bounded-state-input observation $L^2_{\mathrm{loc}}$ regularity and unit-interval $L^2$
admissibility for $\int_0^t T_L(t - s) f(s)\,ds$. -/
theorem outputInjection_stateInput_obs_l2 :
    ∃ C_Lsio : ℝ, 0 ≤ C_Lsio ∧ ∀ {f : ℝ → X}, MemL2Loc f →
      ∃ yf : ℝ → Y, MemL2Loc yf ∧
        (∀ᵐ t ∂(volume.restrict (Ioi 0)),
          ∃ hx : (∫ s in Ioc 0 t, stab.outputInjectionSemigroup.realOperator (t - s) (f s)) ∈
            sys.obsLambda.domain,
            yf t = sys.obsLambda
              ⟨∫ s in Ioc 0 t, stab.outputInjectionSemigroup.realOperator (t - s) (f s), hx⟩) ∧
        ∫ t in Ioc 0 1, ‖yf t‖ ^ 2 ≤ C_Lsio ^ 2 * ∫ t in Ioc 0 1, ‖f t‖ ^ 2 := by
  obtain ⟨C_sio, hCsio_nn, hsio⟩ := sys.stateInput_obs_l2
  obtain ⟨C_fb, hCfb_nn, hfb⟩ := exists_l2_duhamel_feedback_sol stab
  refine ⟨C_fb * C_sio, mul_nonneg hCfb_nn hCsio_nn, fun {f} hf ↦ ?_⟩
  obtain ⟨yf, hyf_l2, hyf_ae, hyf_bd⟩ := hsio hf
  obtain ⟨y, hy_l2, hy_ae, hy_bd⟩ := hfb yf hyf_l2
  let g : ℝ → X := fun s ↦ f s + stab.L (y s)
  have hg_l2 : MemL2Loc g := hf.add (hy_l2.comp_clm stab.L)
  let d : ℝ → X := duhamelIntegral sys.semigroup g
  let w : ℝ → X := duhamelIntegral stab.outputInjectionSemigroup f
  have hd_cont : ContinuousOn d (Ici 0) := duhamelIntegral_continuousOn sys.semigroup hg_l2
  have hw_cont : ContinuousOn w (Ici 0) :=
    duhamelIntegral_continuousOn stab.outputInjectionSemigroup hf
  have hd_split : ∀ t : ℝ, d t = duhamelIntegral sys.semigroup f t +
      duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t := fun t ↦
    duhamelIntegral_add sys.semigroup t hf (hy_l2.comp_clm stab.L)
  have hd_ae : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ∃ hx : d t ∈ sys.obsLambda.domain, y t = sys.obsLambda ⟨d t, hx⟩ := by
    filter_upwards [hyf_ae, hy_ae] with t ⟨hxf, hyft⟩ ⟨hxy, hyt⟩
    have hdu_def : duhamelIntegral sys.semigroup f t =
        ∫ s in Ioc 0 t, sys.semigroup.realOperator (t - s) (f s) := rfl
    have hxf' : duhamelIntegral sys.semigroup f t ∈ sys.obsLambda.domain := hdu_def ▸ hxf
    have hyft' : yf t = sys.obsLambda ⟨duhamelIntegral sys.semigroup f t, hxf'⟩ :=
      hyft.trans (congrArg sys.obsLambda (Subtype.ext hdu_def.symm))
    have hx : d t ∈ sys.obsLambda.domain :=
      (hd_split t) ▸ sys.obsLambda.domain.add_mem hxf' hxy
    refine ⟨hx, ?_⟩
    have hsub : (⟨d t, hx⟩ : sys.obsLambda.domain) =
        ⟨duhamelIntegral sys.semigroup f t, hxf'⟩ +
          ⟨duhamelIntegral sys.semigroup (fun s ↦ stab.L (y s)) t, hxy⟩ :=
      Subtype.ext (hd_split t)
    rw [hyt, hsub, sys.obsLambda.map_add, hyft']
  have hd_eq_w : ∀ {t : ℝ}, 0 ≤ t → d t = w t := by
    have hd_weakL : ∀ (t : ℝ) (psi : stab.outputInjectionGenerator.adjoint.domain), 0 ≤ t →
        ⟪d t - 0, (psi : X)⟫_ℂ =
          ∫ s in Ioc 0 t, (⟪d s, stab.outputInjectionGenerator.adjoint psi⟫_ℂ +
            ⟪f s, (psi : X)⟫_ℂ) := by
      intro t psi ht
      have hdw0 : ∀ (r : ℝ) (phi : sys.generator.adjoint.domain), 0 ≤ r →
          ⟪d r - 0, (phi : X)⟫_ℂ =
            ∫ s in Ioc 0 r, (⟪d s, sys.generator.adjoint phi⟫_ℂ + ⟪g s, (phi : X)⟫_ℂ) := by
        intro r phi hr
        have h1 := duhamelIntegral_weak sys.semigroup sys.isComplexLinear hg_l2 r phi hr
        change ⟪d r, (phi : X)⟫_ℂ =
          ∫ s in Ioc 0 r, (⟪d s, sys.generator.adjoint phi⟫_ℂ + ⟪g s, (phi : X)⟫_ℂ) at h1
        simpa only [sub_zero] using h1
      obtain ⟨hDA, hgenA⟩ := integral_mem_domain_of_weak (z0 := 0) sys.semigroup sys.isComplexLinear
        hd_cont hg_l2 hdw0 ht
      have hDA' : (∫ s in Ioc 0 t, d s) ∈ sys.generator.domain := hDA
      have hgenA' : sys.generator ⟨∫ s in Ioc 0 t, d s, hDA'⟩ =
          d t - 0 - ∫ s in Ioc 0 t, g s := hgenA
      have hDC : (∫ s in Ioc 0 t, d s) ∈ sys.obsLambda.domain := sys.domain_le_obsLambda hDA'
      have hd_mild : ∀ s : ℝ,
          sys.semigroup.realOperator s 0 + sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r) = d s := fun s ↦ by
        have hdu : duhamelIntegral sys.semigroup g s =
            ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r) := rfl
        rw [map_zero, sys.controlChannel.inputMap_zero_fun, zero_add, zero_add, ← hdu]
      have hcongr_int : (∫ s in Ioc 0 t,
            (sys.semigroup.realOperator s 0 + sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r))) =
            ∫ s in Ioc 0 t, d s :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hd_mild s
      have hDC' : (∫ s in Ioc 0 t,
            (sys.semigroup.realOperator s 0 + sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r))) ∈
            sys.obsLambda.domain := by
        rwa [hcongr_int]
      have hobs_int := sys.traj_obs_integral ht MemL2Loc.zero hg_l2 hy_l2
        (by
          filter_upwards [hd_ae] with s ⟨hx, hys⟩
          have hms := hd_mild s
          have hx' : (sys.semigroup.realOperator s 0 +
              sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r)) ∈
              sys.obsLambda.domain := hms ▸ hx
          refine ⟨hx', ?_⟩
          have hys' : y s = sys.obsLambda ⟨sys.semigroup.realOperator s 0 +
              sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r), hx'⟩ :=
            hys.trans (congrArg sys.obsLambda (Subtype.ext hms.symm))
          have h00 : sys.semigroup.realOperator s 0 = 0 := map_zero _
          have h01 : sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) = 0 :=
            sys.controlChannel.inputMap_zero_fun s
          have hsub0 : (⟨sys.semigroup.realOperator s 0 +
                sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
                ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r), hx'⟩ :
                sys.obsLambda.domain) =
              ⟨0 + 0 + ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r),
                by simpa only [h00, h01] using hx'⟩ :=
            Subtype.ext (congrArg (· + ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r))
              (congrArg₂ (· + ·) h00 h01))
          rw [hys', hsub0]; simp only [zero_add, map_zero, add_zero])
        hDC'
      have hCD_eq : sys.obsLambda ⟨∫ s in Ioc 0 t, d s, hDC⟩ = ∫ s in Ioc 0 t, y s := by
        have hsub : (⟨∫ s in Ioc 0 t, d s, hDC⟩ : sys.obsLambda.domain) =
            ⟨∫ s in Ioc 0 t, (sys.semigroup.realOperator s 0 +
              sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r)), hDC'⟩ :=
          Subtype.ext hcongr_int.symm
        have hcon_rhs : (∫ s in Ioc 0 t, (sys.semigroup.realOperator s 0 +
              sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r))) =
            ∫ s in Ioc 0 t, (0 + sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r)) :=
          setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [map_zero]
        have hsub2 : (⟨∫ s in Ioc 0 t, (sys.semigroup.realOperator s 0 +
              sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r)), hDC'⟩ :
              sys.obsLambda.domain) =
            ⟨∫ s in Ioc 0 t, (0 + sys.controlChannel.inputMap s (fun _ ↦ (0 : U)) +
              ∫ r in Ioc 0 s, sys.semigroup.realOperator (s - r) (g r)),
              by rwa [← hcon_rhs]⟩ := Subtype.ext hcon_rhs
        rw [hsub, hsub2]
        simp only [integral_zero, map_zero, add_zero] at hobs_int
        exact hobs_int
      obtain ⟨hDAL, hgenAL⟩ := stab.outputInjection_generator_apply ⟨∫ s in Ioc 0 t, d s, hDA'⟩
      have hg_int : (∫ s in Ioc 0 t, g s) = (∫ s in Ioc 0 t, f s) + ∫ s in Ioc 0 t, stab.L (y s) :=
        integral_add (hf.integrableOn ht) ((hy_l2.comp_clm stab.L).integrableOn ht)
      have hAL_val : stab.outputInjectionGenerator ⟨∫ s in Ioc 0 t, d s, hDAL⟩ =
          d t - ∫ s in Ioc 0 t, f s := by
        change stab.outputInjectionSemigroup.complexGenerator stab.outputInjection_isComplexLinear
            ⟨∫ s in Ioc 0 t, d s, hDAL⟩ = d t - ∫ s in Ioc 0 t, f s
        rw [hgenAL]
        change sys.generator ⟨∫ s in Ioc 0 t, d s, hDA'⟩ +
            stab.L (sys.obsLambda ⟨∫ s in Ioc 0 t, d s, hDC⟩) = d t - ∫ s in Ioc 0 t, f s
        rw [hgenA', hCD_eq, ← stab.L.integral_comp_comm (hy_l2.integrableOn ht), sub_zero, hg_int]
        abel
      have hdense_AL : Dense (stab.outputInjectionGenerator.domain : Set X) := by
        rw [stab.outputInjectionGenerator_def,
          stab.outputInjectionSemigroup.complexGenerator_domain]
        exact stab.outputInjectionSemigroup.dense_complexDomain stab.outputInjection_isComplexLinear
      have hadj := congrArg (starRingEnd ℂ)
        (LinearPMap.adjoint_isFormalAdjoint hdense_AL psi ⟨∫ s in Ioc 0 t, d s, hDAL⟩)
      simp only [inner_conj_symm] at hadj
      have hint_d : IntegrableOn d (Ioc 0 t) volume :=
        ((hd_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint_f : IntegrableOn f (Ioc 0 t) volume := hf.integrableOn ht
      have hdt_sub : d t = (∫ s in Ioc 0 t, f s) +
          stab.outputInjectionGenerator ⟨∫ s in Ioc 0 t, d s, hDAL⟩ := by
        rw [hAL_val]; abel
      rw [sub_zero, hdt_sub, inner_add_left, ← hadj, inner_integral_left hint_d,
        inner_integral_left hint_f]
      have hadd := (integral_add (integrable_inner_left hint_f (psi : X))
        (integrable_inner_left hint_d (stab.outputInjectionGenerator.adjoint psi))).symm
      rw [hadd]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      ring
    have hz_weak : ∀ (t : ℝ) (psi : stab.outputInjectionGenerator.adjoint.domain), 0 ≤ t →
        ⟪(d t - w t) - 0, (psi : X)⟫_ℂ =
          ∫ s in Ioc 0 t, (⟪d s - w s, stab.outputInjectionGenerator.adjoint psi⟫_ℂ +
            ⟪(0 : X), (psi : X)⟫_ℂ) := by
      intro t psi ht
      have hw_weak := duhamelIntegral_weak stab.outputInjectionSemigroup
        stab.outputInjection_isComplexLinear hf t psi ht
      change ⟪w t, (psi : X)⟫_ℂ =
        ∫ s in Ioc 0 t, (⟪w s, stab.outputInjectionGenerator.adjoint psi⟫_ℂ +
          ⟪f s, (psi : X)⟫_ℂ) at hw_weak
      have hd_w := hd_weakL t psi ht
      simp only [sub_zero, inner_zero_left, add_zero] at hd_w ⊢
      rw [inner_sub_left, hd_w, hw_weak]
      have hint_d : IntegrableOn d (Ioc 0 t) volume :=
        ((hd_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint_w : IntegrableOn w (Ioc 0 t) volume :=
        ((hw_cont.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)).integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hi1 := (integrable_inner_left hint_d (stab.outputInjectionGenerator.adjoint psi)).add
        (integrable_inner_left (hf.integrableOn ht) (psi : X))
      have hi2 := (integrable_inner_left hint_w (stab.outputInjectionGenerator.adjoint psi)).add
        (integrable_inner_left (hf.integrableOn ht) (psi : X))
      have hsub := (integral_sub hi1 hi2).symm
      dsimp only [Pi.add_apply, Pi.sub_apply] at hsub
      rw [hsub]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [inner_sub_left]
      ring
    intro t ht
    have hz_duh := weak_solution_eq_duhamel stab.outputInjectionSemigroup
      stab.outputInjection_isComplexLinear (hd_cont.sub hw_cont)
      (by simp [d, w, duhamelIntegral_zero_time]) MemL2Loc.zero hz_weak ht
    dsimp only [Pi.sub_apply] at hz_duh
    rw [map_zero, duhamelIntegral_zero_fun_local _ stab.outputInjection_isComplexLinear, add_zero]
      at hz_duh
    exact sub_eq_zero.mp hz_duh
  refine ⟨y, hy_l2, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hd_ae] with t ht ⟨hx, hyt⟩
    have hdw := hd_eq_w ht.le
    change duhamelIntegral sys.semigroup g t =
      ∫ s in Ioc 0 t, stab.outputInjectionSemigroup.realOperator (t - s) (f s) at hdw
    have hx' : (∫ s in Ioc 0 t, stab.outputInjectionSemigroup.realOperator (t - s) (f s)) ∈
        sys.obsLambda.domain := hdw ▸ hx
    refine ⟨hx', hyt.trans (congrArg sys.obsLambda (Subtype.ext hdw))⟩
  · calc ∫ t in Ioc 0 1, ‖y t‖ ^ 2
        ≤ C_fb ^ 2 * ∫ t in Ioc 0 1, ‖yf t‖ ^ 2 := hy_bd
      _ ≤ C_fb ^ 2 * (C_sio ^ 2 * ∫ t in Ioc 0 1, ‖f t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hyf_bd (sq_nonneg _)
      _ = (C_fb * C_sio) ^ 2 * ∫ t in Ioc 0 1, ‖f t‖ ^ 2 := by ring

end FeedbackStabilizable

end Papers.arxiv_2203_09871
