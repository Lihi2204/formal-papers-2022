module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thavamani Govindaraj, Jukka-Pekka Humaloja,
   Lassi Paunonen, "Robust Controllers for a Flexible Satellite Model", arXiv:2204.03292,
   https://arxiv.org/abs/2204.03292, DOI: https://doi.org/10.3934/mcrf.2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSemigroup.BoundaryControl
public import Papers.arxiv_2204_03292.BeamObservability
public import Papers.arxiv_2204_03292.FrequencyAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

/-!
# Beam Transfer Function and Linear High-Frequency Growth Bound

Formalizes the BVP-to-boundary-control transfer identification (`P_r`, `P_l`, `P_b`), graph
boundedness of `𝒞_b`, and Lemma 3.5 (`P_b(0)` nonsingularity and linear growth of `‖P_b(iω)‖`) of
Govindaraj, Humaloja, and Paunonen (`arXiv:2204.03292`) under standard Lean axioms.

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 3, Lemma 3.5 (, , lines 807–994).

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory OperatorSemigroup Set TauCeti TauCeti.Semigroups WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2204_03292

local notation "ℂ₂[" E "]" => WithLp 2 (Complexification E)

theorem imag_mem_rightBeamBCS (p : SatelliteConstants) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ (rightBeamBCS p).clampedOp.complexifyL2.resolventSet := by
  rw [rightBeamBCS_clampedOp]; exact imag_mem_resolventSet_rightClampedOp p ω

theorem imag_mem_leftBeamBCS (p : SatelliteConstants) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ (leftBeamBCS p).clampedOp.complexifyL2.resolventSet := by
  rw [leftBeamBCS_clampedOp]; exact imag_mem_resolventSet_leftClampedOp p ω

theorem imag_mem_beamBCS (p : SatelliteConstants) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ (beamBCS p).clampedOp.complexifyL2.resolventSet := by
  rw [beamBCS_clampedOp]; exact imag_mem_resolventSet_beamClampedOp p ω

/-! ### 1. Graph-Bounded Boundary Observations and BVP-to-BCS Transfer Bridge -/

private lemma rightMom_norm_le (p : SatelliteConstants) (y : RightBeamSpace p) :
    ‖y.mom‖ ≤ Real.sqrt p.ρa * ‖y‖ := by
  have hsq : ‖y.mom‖ ^ 2 ≤ p.ρa * ‖y‖ ^ 2 := by
    have h1 : (p.ρa)⁻¹ * ‖y.mom‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [BeamStateSpace.norm_sq_eq]; linarith [mul_nonneg p.EI_pos.le (sq_nonneg ‖y.curv‖)]
    calc ‖y.mom‖ ^ 2 = p.ρa * ((p.ρa)⁻¹ * ‖y.mom‖ ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ p.ρa_ne_zero, one_mul]
      _ ≤ p.ρa * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left h1 p.ρa_pos.le
  rw [← Real.sqrt_sq (norm_nonneg y.mom), ← Real.sqrt_sq (norm_nonneg y)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul p.ρa_pos.le _)

private lemma intervalIntegral_norm_le {h : RightIntervalLp} (g : ℝ → ℝ)
    (hg_cd : ContDiff ℝ 2 g) (hg_bd : ∀ t ∈ Ioo (0 : ℝ) 1, |g t| ≤ 1) :
    |∫ t in (0 : ℝ)..1, g t * h t| ≤ ‖h‖ := by
  let w := rightH2OfContDiffOn hg_cd.contDiffOn
  have heq : ∫ t in (0 : ℝ)..1, g t * h t = ⟪Wkp.value 2 w, h⟫_ℝ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [value_rightH2OfContDiffOn_ae hg_cd.contDiffOn] with t ht
    rw [RCLike.inner_apply, conj_trivial, ht, mul_comm]
  have hw_le : ‖(Wkp.value 2 w : RightIntervalLp)‖ ≤ 1 := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hμ : measureUnivNNReal (volume.restrict (Ioo (0 : ℝ) 1)) = 1 := by
      simp [measureUnivNNReal, Real.volume_Ioo]
    have hb := Lp.norm_le_of_ae_bound (f := (Wkp.value 2 w : RightIntervalLp))
      (C := 1) zero_le_one <| by
        filter_upwards [value_rightH2OfContDiffOn_ae hg_cd.contDiffOn,
          ae_restrict_mem measurableSet_Ioo] with t ht htI
        rw [ht, Real.norm_eq_abs]; exact hg_bd t htI
    simpa [hμ] using hb
  rw [heq]; exact (abs_real_inner_le_norm _ h).trans
    ((mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)).trans_eq (one_mul _))

private lemma abs_valAt0_derivAt0_le_of_at1_zero {w : RightH2}
    (h1 : valAt1 w = 0) (hd1 : derivAt1 w = 0) :
    |valAt0 w| ≤ ‖secondDerivLp w‖ ∧ |derivAt0 w| ≤ ‖secondDerivLp w‖ := by
  have hval := derivAt1_sub_derivAt0 w
  rw [hd1, zero_sub] at hval
  have h0 : derivAt0 w = -(∫ t in (0 : ℝ)..1, secondDerivLp w t) := by linarith
  have hgreen := rightH2_green_secondDeriv w
    (rightH2OfContDiffOn (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn)
  have hd2_id : secondDerivLp (rightH2OfContDiffOn
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn) = 0 := by
    apply Lp.ext
    filter_upwards [secondDerivLp_rightH2OfContDiffOn_ae
        (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with t ht h0'
    rw [ht, h0', iteratedDeriv_succ, iteratedDeriv_one, deriv_id', deriv_const]; rfl
  have hint : ⟪secondDerivLp w, Wkp.value 2 (rightH2OfContDiffOn
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn)⟫_ℝ =
      ∫ t in (0 : ℝ)..1, t * secondDerivLp w t := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [value_rightH2OfContDiffOn_ae
      (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)).contDiffOn] with t ht
    rw [RCLike.inner_apply, conj_trivial, ht, id_eq, mul_comm]
  rw [h1, hd1, valAt0_rightH2OfContDiffOn, valAt1_rightH2OfContDiffOn,
    derivAt0_rightH2OfContDiffOn (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)),
    derivAt1_rightH2OfContDiffOn (contDiff_id : ContDiff ℝ 2 (fun t : ℝ ↦ t)),
    hd2_id, inner_zero_right, sub_zero, hint] at hgreen
  have hv0 : valAt0 w = ∫ t in (0 : ℝ)..1, t * secondDerivLp w t := by
    rw [deriv_id'] at hgreen
    simp only [id_eq] at hgreen
    linarith
  refine ⟨?_, ?_⟩
  · rw [hv0]
    exact intervalIntegral_norm_le (fun t ↦ t) contDiff_id fun t ht ↦
      by rw [abs_of_pos ht.1]; exact ht.2.le
  · rw [h0, abs_neg]
    simpa only [one_mul] using intervalIntegral_norm_le (fun _ ↦ (1 : ℝ)) contDiff_const
      fun _ _ ↦ by norm_num

private lemma rightObsOp_graph_bound (p : SatelliteConstants) (x : (rightSysOp p).domain) :
    ‖rightObsOp p x‖ ≤
      2 * max (p.γ * (p.ρa)⁻¹ * Real.sqrt p.ρa) (Real.sqrt p.ρa) *
        (‖(x : RightBeamSpace p)‖ + ‖rightSysOp p x‖) := by
  let x' : rightSysDomain p := ⟨x.1, (mem_rightSysOp_domain_iff x.1).mp x.2⟩
  let w₂ := rightCurvH2 x'
  have h2 : secondDerivLp w₂ =
      (-p.γ) • ((p.ρa)⁻¹ • x.1.mom) - (rightSysOp p x).mom := by
    rw [rightSysOp_apply_mom]; change _ = (-p.γ) • ((p.ρa)⁻¹ • x.1.mom) -
      ((-p.γ) • ((p.ρa)⁻¹ • x.1.mom) - secondDerivLp w₂)
    abel
  have h2_norm : ‖secondDerivLp w₂‖ ≤
      p.γ * (p.ρa)⁻¹ * Real.sqrt p.ρa * ‖x.1‖ + Real.sqrt p.ρa * ‖rightSysOp p x‖ := by
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (rightMom_norm_le p _))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos p.γ_pos,
      Real.norm_of_nonneg (inv_pos.mpr p.ρa_pos).le]
    calc p.γ * ((p.ρa)⁻¹ * ‖x.1.mom‖)
        ≤ p.γ * ((p.ρa)⁻¹ * (Real.sqrt p.ρa * ‖x.1‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (rightMom_norm_le p x.1) (inv_pos.mpr p.ρa_pos).le)
            p.γ_pos.le
      _ = p.γ * (p.ρa)⁻¹ * Real.sqrt p.ρa * ‖x.1‖ := by ring
  obtain ⟨hv, hdv⟩ := abs_valAt0_derivAt0_le_of_at1_zero
    (valAt1_rightCurvH2 x') (derivAt1_rightCurvH2 x')
  have hobs_le : ‖rightObsOp p x‖ ≤ 2 * ‖secondDerivLp w₂‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [rightObsOp_apply, controlSpace_norm_sq, mkControl_zero, mkControl_one, neg_sq]
    change derivAt0 w₂ ^ 2 + valAt0 w₂ ^ 2 ≤ (2 * ‖secondDerivLp w₂‖) ^ 2
    have h1 : derivAt0 w₂ ^ 2 ≤ ‖secondDerivLp w₂‖ ^ 2 := by
      rw [← sq_abs (derivAt0 w₂)]; exact pow_le_pow_left₀ (abs_nonneg _) hdv 2
    have h2' : valAt0 w₂ ^ 2 ≤ ‖secondDerivLp w₂‖ ^ 2 := by
      rw [← sq_abs (valAt0 w₂)]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    nlinarith [sq_nonneg ‖secondDerivLp w₂‖]
  set M := max (p.γ * (p.ρa)⁻¹ * Real.sqrt p.ρa) (Real.sqrt p.ρa)
  have hM0 : 0 ≤ M := le_max_of_le_right (Real.sqrt_nonneg _)
  have h2M : ‖secondDerivLp w₂‖ ≤ M * (‖x.1‖ + ‖rightSysOp p x‖) := by
    calc ‖secondDerivLp w₂‖
        ≤ p.γ * (p.ρa)⁻¹ * Real.sqrt p.ρa * ‖x.1‖ + Real.sqrt p.ρa * ‖rightSysOp p x‖ := h2_norm
      _ ≤ M * ‖x.1‖ + M * ‖rightSysOp p x‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = M * (‖x.1‖ + ‖rightSysOp p x‖) := by ring
  exact hobs_le.trans ((mul_le_mul_of_nonneg_left h2M (by norm_num)).trans_eq (by ring))

/-- Graph-boundedness of the combined beam observation operator `𝒞_b` (`beamObsOp p`). -/
theorem beamBCS_isGraphBoundedObs (p : SatelliteConstants) :
    (beamBCS p).IsGraphBoundedObs := by
  rw [BoundaryControlNode.isGraphBoundedObs_iff]
  let C₀ := 2 * max (p.γ * (p.ρa)⁻¹ * Real.sqrt p.ρa) (Real.sqrt p.ρa)
  refine ⟨Real.sqrt 2 * C₀, fun x ↦ ?_⟩
  have hC₀ : 0 ≤ C₀ := by positivity
  rw [beamBCS_obsOp_apply, beamBCS_sysOp_apply, beamObsOp_apply]
  let xb : (beamSysOp p).domain := ⟨x.1, (beamBCS_mem_sysOp_domain_iff _).mp x.2⟩
  let xl : (leftSysOp p).domain :=
    ⟨x.1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff x.1).mp xb.2)⟩
  let xr : (rightSysOp p).domain :=
    ⟨x.1.snd, beamSysDomain_right_mem ((mem_beamSysOp_domain_iff x.1).mp xb.2)⟩
  have hl_norm : ‖leftObsOp p xl‖ ≤ C₀ * (‖x.1.fst‖ + ‖(beamSysOp p xb).fst‖) := by
    have hxl_refl : (beamReflectionEquiv p).symm x.1.fst ∈ (rightSysOp p).domain :=
      (mem_rightSysOp_domain_iff _).mpr
        ((mem_leftSysDomain_iff_refl _).mp ((mem_leftSysOp_domain_iff _).mp xl.2))
    have hrefl := leftObsOp_apply_refl ⟨(beamReflectionEquiv p).symm x.1.fst, hxl_refl⟩
    have hsub : (⟨beamReflectionEquiv p ((beamReflectionEquiv p).symm x.1.fst),
        (mem_leftSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
          ((mem_rightSysOp_domain_iff _).mp hxl_refl))⟩ : (leftSysOp p).domain) = xl :=
      Subtype.ext ((beamReflectionEquiv p).apply_symm_apply _)
    rw [hsub] at hrefl
    have hbd := rightObsOp_graph_bound p ⟨(beamReflectionEquiv p).symm x.1.fst, hxl_refl⟩
    have hnorm_obs : ‖leftObsOp p xl‖ =
        ‖rightObsOp p ⟨(beamReflectionEquiv p).symm x.1.fst, hxl_refl⟩‖ := by
      rw [hrefl, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), controlSpace_norm_sq,
        controlSpace_norm_sq, paritySignCLM_zero, paritySignCLM_one, neg_sq]
    have hnorm_x : ‖(beamReflectionEquiv p).symm x.1.fst‖ = ‖x.1.fst‖ :=
      (beamReflectionEquiv p).symm.norm_map _
    have hnorm_op : ‖rightSysOp p ⟨(beamReflectionEquiv p).symm x.1.fst, hxl_refl⟩‖ =
        ‖(beamSysOp p xb).fst‖ := by
      have hs := leftSysOp_apply_refl ⟨(beamReflectionEquiv p).symm x.1.fst, hxl_refl⟩
      rw [hsub] at hs; change _ = ‖(beamSysOp p xb).fst‖
      rw [beamSysOp_apply_fst]; change _ = ‖leftSysOp p xl‖
      rw [hs, (beamReflectionEquiv p).norm_map]
    rw [← hnorm_obs, hnorm_x, hnorm_op] at hbd; exact hbd
  have hr_norm : ‖rightObsOp p xr‖ ≤ C₀ * (‖x.1.snd‖ + ‖(beamSysOp p xb).snd‖) := by
    have hbd := rightObsOp_graph_bound p xr
    rwa [← beamSysOp_apply_snd p xb] at hbd
  have hsum_x : ‖x.1.fst‖ + ‖x.1.snd‖ ≤ Real.sqrt 2 * ‖(x : BeamSpace p)‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), WithLp.prod_norm_sq_eq_of_L2]
    have hsq := sq_nonneg (‖x.1.fst‖ - ‖x.1.snd‖)
    linarith only [hsq]
  have hsum_Ax : ‖(beamSysOp p xb).fst‖ + ‖(beamSysOp p xb).snd‖ ≤
      Real.sqrt 2 * ‖beamSysOp p xb‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), WithLp.prod_norm_sq_eq_of_L2]
    have hsq := sq_nonneg (‖(beamSysOp p xb).fst‖ - ‖(beamSysOp p xb).snd‖)
    linarith only [hsq]
  calc ‖leftObsOp p xl + rightObsOp p xr‖
      ≤ ‖leftObsOp p xl‖ + ‖rightObsOp p xr‖ := norm_add_le _ _
    _ ≤ C₀ * (‖x.1.fst‖ + ‖x.1.snd‖ + (‖(beamSysOp p xb).fst‖ + ‖(beamSysOp p xb).snd‖)) := by
        linarith only [hl_norm, hr_norm]
    _ ≤ C₀ * (Real.sqrt 2 * ‖(x : BeamSpace p)‖ + Real.sqrt 2 * ‖beamSysOp p xb‖) := by
        gcongr
    _ = Real.sqrt 2 * C₀ * (‖(x : BeamSpace p)‖ + ‖beamSysOp p xb‖) := by ring

private lemma deriv_const_mul_re {c : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (ξ : ℝ) :
    deriv (fun t ↦ c * (φ t).re) ξ = c * (deriv φ ξ).re :=
  ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ
    (hφ.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul c).deriv

private lemma deriv_const_mul_im {c : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (ξ : ℝ) :
    deriv (fun t ↦ c * (φ t).im) ξ = c * (deriv φ ξ).im :=
  ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt ξ
    (hφ.differentiable (by norm_num)).differentiableAt.hasDerivAt).const_mul c).deriv

private lemma iteratedDeriv_two_const_mul_re {c : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (ξ : ℝ) : iteratedDeriv 2 (fun t ↦ c * (φ t).re) ξ = c * (deriv (deriv φ) ξ).re := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfn : deriv (fun t ↦ c * (φ t).re) = fun t ↦ c * (deriv φ t).re :=
    funext (deriv_const_mul_re h2)
  rw [hfn]
  have h3 : ContDiff ℝ ((2 : ℕ) + (1 : ℕ) : ℕ∞) φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdφ : ContDiff ℝ 2 (deriv φ) := by simpa [iteratedDeriv_one] using h3.iterate_deriv' 2 1
  exact deriv_const_mul_re hdφ ξ

private lemma iteratedDeriv_two_const_mul_im {c : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (ξ : ℝ) : iteratedDeriv 2 (fun t ↦ c * (φ t).im) ξ = c * (deriv (deriv φ) ξ).im := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfn : deriv (fun t ↦ c * (φ t).im) = fun t ↦ c * (deriv φ t).im :=
    funext (deriv_const_mul_im h2)
  rw [hfn]
  have h3 : ContDiff ℝ ((2 : ℕ) + (1 : ℕ) : ℕ∞) φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdφ : ContDiff ℝ 2 (deriv φ) := by simpa [iteratedDeriv_one] using h3.iterate_deriv' 2 1
  exact deriv_const_mul_im hdφ ξ

private lemma contDiff_const_mul_re {c : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ 2 (fun t ↦ c * (φ t).re) :=
  contDiff_const.mul (Complex.reCLM.contDiff.comp (hφ.of_le (WithTop.coe_le_coe.mpr le_top)))

private lemma contDiff_const_mul_im {c : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ 2 (fun t ↦ c * (φ t).im) :=
  contDiff_const.mul (Complex.imCLM.contDiff.comp (hφ.of_le (WithTop.coe_le_coe.mpr le_top)))

private def bvpRightBeam (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) :
    ℂ₂[RightBeamSpace p] :=
  let w1re := rightH2OfContDiffOn (contDiff_const_mul_re (c := (p.ρa)⁻¹)
    (contDiff_rightBvpF p ω u)).contDiffOn
  let w1im := rightH2OfContDiffOn (contDiff_const_mul_im (c := (p.ρa)⁻¹)
    (contDiff_rightBvpF p ω u)).contDiffOn
  let w2re := rightH2OfContDiffOn (contDiff_const_mul_re (c := p.EI)
    (contDiff_rightBvpG p ω u)).contDiffOn
  let w2im := rightH2OfContDiffOn (contDiff_const_mul_im (c := p.EI)
    (contDiff_rightBvpG p ω u)).contDiffOn
  toLp 2 ⟨⟨p.ρa • Wkp.value 2 w1re, (p.EI)⁻¹ • Wkp.value 2 w2re⟩,
    ⟨p.ρa • Wkp.value 2 w1im, (p.EI)⁻¹ • Wkp.value 2 w2im⟩⟩

private lemma bvpRightBeam_mem_domain (p : SatelliteConstants) (ω : ℝ)
    (u : ComplexControlSpace) :
    bvpRightBeam p ω u ∈ (rightBeamBCS p).sysOp.complexifyL2.domain := by
  have hg_cd := contDiff_rightBvpG p ω u
  have hg_2 : ContDiff ℝ 2 (rightBvpG p ω u) := hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [LinearPMap.mem_complexifyL2_domain, rightBeamBCS_mem_sysOp_domain_iff,
    rightBeamBCS_mem_sysOp_domain_iff]
  refine ⟨?_, ?_⟩ <;> rw [mem_rightSysOp_domain_iff]
  · refine mkRightDom_mem _ _ ?_ ?_
    · rw [valAt1_rightH2OfContDiffOn, rightBvpG_eval_one, zero_re, mul_zero]
    · rw [derivAt1_rightH2OfContDiffOn (contDiff_const_mul_re hg_cd),
        deriv_const_mul_re hg_2, deriv_rightBvpG_eval_one, zero_re, mul_zero]
  · refine mkRightDom_mem _ _ ?_ ?_
    · rw [valAt1_rightH2OfContDiffOn, rightBvpG_eval_one, zero_im, mul_zero]
    · rw [derivAt1_rightH2OfContDiffOn (contDiff_const_mul_im hg_cd),
        deriv_const_mul_im hg_2, deriv_rightBvpG_eval_one, zero_im, mul_zero]

private lemma bvpRightBeam_eq_boundarySolutionCLM (p : SatelliteConstants) (ω : ℝ)
    (u : ComplexControlSpace) :
    bvpRightBeam p ω u =
      (rightBeamBCS p).boundarySolutionCLM (imag_mem_rightBeamBCS p ω)
        (complexControlEquiv.symm u) := by
  have hmem := bvpRightBeam_mem_domain p ω u
  have hlam := imag_mem_rightBeamBCS p ω
  have hres := ((rightBeamBCS p).eq_resolvent_add_boundarySolutionCLM_iff hlam
    ⟨bvpRightBeam p ω u, hmem⟩ 0 (complexControlEquiv.symm u)).mp ?_
  · rw [map_zero, zero_add] at hres; exact hres
  have hf_cd := contDiff_rightBvpF p ω u; have hg_cd := contDiff_rightBvpG p ω u
  have hf_2 : ContDiff ℝ 2 (rightBvpF p ω u) := hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_2 : ContDiff ℝ 2 (rightBvpG p ω u) := hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdom_re : (bvpRightBeam p ω u).ofLp.re ∈ (rightSysOp p).domain :=
    (rightBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hmem).1
  have hdom_im : (bvpRightBeam p ω u).ofLp.im ∈ (rightSysOp p).domain :=
    (rightBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hmem).2
  have hw1re : rightMomH2 ⟨(bvpRightBeam p ω u).ofLp.re, (mem_rightSysOp_domain_iff _).mp hdom_re⟩ =
      rightH2OfContDiffOn (contDiff_const_mul_re (c := (p.ρa)⁻¹) hf_cd).contDiffOn :=
    rightMomH2_eq_of_value (by
      change (p.ρa)⁻¹ • (p.ρa • _) = _; rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul])
  have hw1im : rightMomH2 ⟨(bvpRightBeam p ω u).ofLp.im, (mem_rightSysOp_domain_iff _).mp hdom_im⟩ =
      rightH2OfContDiffOn (contDiff_const_mul_im (c := (p.ρa)⁻¹) hf_cd).contDiffOn :=
    rightMomH2_eq_of_value (by
      change (p.ρa)⁻¹ • (p.ρa • _) = _; rw [smul_smul, inv_mul_cancel₀ p.ρa_ne_zero, one_smul])
  have hw2re : rightCurvH2 ⟨(bvpRightBeam p ω u).ofLp.re,
      (mem_rightSysOp_domain_iff _).mp hdom_re⟩ =
      rightH2OfContDiffOn (contDiff_const_mul_re (c := p.EI) hg_cd).contDiffOn :=
    rightCurvH2_eq_of_value (by
      change p.EI • ((p.EI)⁻¹ • _) = _; rw [smul_smul, mul_inv_cancel₀ p.EI_ne_zero, one_smul])
  have hw2im : rightCurvH2 ⟨(bvpRightBeam p ω u).ofLp.im,
      (mem_rightSysOp_domain_iff _).mp hdom_im⟩ =
      rightH2OfContDiffOn (contDiff_const_mul_im (c := p.EI) hg_cd).contDiffOn :=
    rightCurvH2_eq_of_value (by
      change p.EI • ((p.EI)⁻¹ • _) = _; rw [smul_smul, mul_inv_cancel₀ p.EI_ne_zero, one_smul])
  have hw_re : ((ω : ℂ) * Complex.I).re = 0 := by simp
  have hw_im : ((ω : ℂ) * Complex.I).im = ω := by simp
  refine ⟨?_, ?_⟩
  · apply ofLp_injective 2; apply Complexification.ext
    · rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Complexification.sub_re, Complexification.smul_re,
        LinearPMap.complexifyL2_apply_re, rightBeamBCS_sysOp_apply, WithLp.ofLp_zero,
        Complexification.zero_re, hw_re, hw_im, zero_smul, zero_sub]
      apply BeamStateSpace.ext
      · rw [BeamStateSpace.sub_mom, BeamStateSpace.neg_mom, BeamStateSpace.smul_mom,
          rightSysOp_apply_mom, hw2re]
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (-(ω • (bvpRightBeam p ω u).ofLp.im.mom)) _,
          Lp.coeFn_neg (ω • (bvpRightBeam p ω u).ofLp.im.mom),
          Lp.coeFn_smul ω (bvpRightBeam p ω u).ofLp.im.mom,
          Lp.coeFn_smul p.ρa (Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_im (c := (p.ρa)⁻¹) hf_cd).contDiffOn)),
          Lp.coeFn_smul p.ρa (Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_re (c := (p.ρa)⁻¹) hf_cd).contDiffOn)),
          Lp.coeFn_sub ((-p.γ) • ((p.ρa)⁻¹ • (bvpRightBeam p ω u).ofLp.re.mom)) _,
          Lp.coeFn_smul (-p.γ) ((p.ρa)⁻¹ • (bvpRightBeam p ω u).ofLp.re.mom),
          Lp.coeFn_smul (p.ρa)⁻¹ (bvpRightBeam p ω u).ofLp.re.mom,
          value_rightH2OfContDiffOn_ae (contDiff_const_mul_im (c := (p.ρa)⁻¹) hf_cd).contDiffOn,
          value_rightH2OfContDiffOn_ae (contDiff_const_mul_re (c := (p.ρa)⁻¹) hf_cd).contDiffOn,
          secondDerivLp_rightH2OfContDiffOn_ae (contDiff_const_mul_re (c := p.EI) hg_cd).contDiffOn,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with ξ hs hn hs1 hs2 hs3 hsb hg1 hg2
            hvim hvre h2g hz
        have hode := congrArg Complex.re (rightBvp_ode_one p ω u ξ)
        simp only [ofReal_mul, ofReal_inv, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, inv_re, normSq_ofReal, div_self_mul_self', inv_im, neg_zero,
          zero_div, sub_zero, zero_add, add_im, mul_im, add_zero, zero_mul, zero_re] at hode
        change ((-(ω • (bvpRightBeam p ω u).ofLp.im.mom) - ((-p.γ) • ((p.ρa)⁻¹ •
          (bvpRightBeam p ω u).ofLp.re.mom) - secondDerivLp _)) : RightIntervalLp) ξ =
          (0 : RightIntervalLp) ξ
        rw [hs, Pi.sub_apply, hn, Pi.neg_apply, hs1, Pi.smul_apply, smul_eq_mul,
          show (bvpRightBeam p ω u).ofLp.im.mom = p.ρa • Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_im (c := (p.ρa)⁻¹) hf_cd).contDiffOn) from rfl,
          hs2, Pi.smul_apply, smul_eq_mul, hvim, hsb, Pi.sub_apply, hg1, Pi.smul_apply,
          smul_eq_mul, hg2, Pi.smul_apply, smul_eq_mul,
          show (bvpRightBeam p ω u).ofLp.re.mom = p.ρa • Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_re (c := (p.ρa)⁻¹) hf_cd).contDiffOn) from rfl,
          hs3, Pi.smul_apply, smul_eq_mul, hvre, h2g, iteratedDeriv_two_const_mul_re hg_cd, hz,
          Pi.zero_apply]
        have hρ := p.ρa_ne_zero
        calc -(ω * (p.ρa * ((p.ρa)⁻¹ * (rightBvpF p ω u ξ).im))) -
              (-p.γ * ((p.ρa)⁻¹ * (p.ρa * ((p.ρa)⁻¹ * (rightBvpF p ω u ξ).re))) -
                p.EI * (deriv (deriv (rightBvpG p ω u)) ξ).re)
            = -ω * (rightBvpF p ω u ξ).im + p.γ * (p.ρa)⁻¹ * (rightBvpF p ω u ξ).re +
                p.EI * (deriv (deriv (rightBvpG p ω u)) ξ).re := by field_simp [hρ]; ring
          _ = 0 := by linarith [hode]
      · rw [BeamStateSpace.sub_curv, BeamStateSpace.neg_curv, BeamStateSpace.smul_curv,
          rightSysOp_apply_curv, hw1re]
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (-(ω • (bvpRightBeam p ω u).ofLp.im.curv)) _,
          Lp.coeFn_neg (ω • (bvpRightBeam p ω u).ofLp.im.curv),
          Lp.coeFn_smul ω (bvpRightBeam p ω u).ofLp.im.curv,
          Lp.coeFn_smul (p.EI)⁻¹ (Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_im (c := p.EI) hg_cd).contDiffOn)),
          value_rightH2OfContDiffOn_ae (contDiff_const_mul_im (c := p.EI) hg_cd).contDiffOn,
          secondDerivLp_rightH2OfContDiffOn_ae
            (contDiff_const_mul_re (c := (p.ρa)⁻¹) hf_cd).contDiffOn,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with ξ hs hn hs1 hs2 hvg h2f hz
        have hode := congrArg Complex.re (rightBvp_ode_two p ω u ξ)
        simp only [ofReal_inv, neg_mul, add_re, neg_re, mul_re, inv_re, ofReal_re, normSq_ofReal,
          div_self_mul_self', inv_im, ofReal_im, neg_zero, zero_div, zero_mul, sub_zero, I_re,
          mul_zero, I_im, mul_one, sub_self, mul_im, add_zero, zero_sub, zero_re] at hode
        change ((-(ω • (bvpRightBeam p ω u).ofLp.im.curv) - secondDerivLp _) : RightIntervalLp) ξ =
          (0 : RightIntervalLp) ξ
        rw [hs, Pi.sub_apply, hn, Pi.neg_apply, hs1, Pi.smul_apply, smul_eq_mul,
          show (bvpRightBeam p ω u).ofLp.im.curv = (p.EI)⁻¹ • Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_im (c := p.EI) hg_cd).contDiffOn) from rfl,
          hs2, Pi.smul_apply, smul_eq_mul, hvg, h2f, iteratedDeriv_two_const_mul_re hf_cd, hz,
          Pi.zero_apply]
        have hEI := p.EI_ne_zero
        calc -(ω * ((p.EI)⁻¹ * (p.EI * (rightBvpG p ω u ξ).im))) -
              (p.ρa)⁻¹ * (deriv (deriv (rightBvpF p ω u)) ξ).re
            = -(p.ρa)⁻¹ * (deriv (deriv (rightBvpF p ω u)) ξ).re +
                -(ω * (rightBvpG p ω u ξ).im) := by field_simp [hEI]; ring
          _ = 0 := by linarith [hode]
    · rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Complexification.sub_im, Complexification.smul_im,
        LinearPMap.complexifyL2_apply_im, rightBeamBCS_sysOp_apply, WithLp.ofLp_zero,
        Complexification.zero_im, hw_re, hw_im, zero_smul, add_zero]
      apply BeamStateSpace.ext
      · rw [BeamStateSpace.sub_mom, BeamStateSpace.smul_mom, rightSysOp_apply_mom, hw2im]
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (ω • (bvpRightBeam p ω u).ofLp.re.mom) _,
          Lp.coeFn_smul ω (bvpRightBeam p ω u).ofLp.re.mom,
          Lp.coeFn_smul p.ρa (Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_re (c := (p.ρa)⁻¹) hf_cd).contDiffOn)),
          Lp.coeFn_smul p.ρa (Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_im (c := (p.ρa)⁻¹) hf_cd).contDiffOn)),
          Lp.coeFn_sub ((-p.γ) • ((p.ρa)⁻¹ • (bvpRightBeam p ω u).ofLp.im.mom)) _,
          Lp.coeFn_smul (-p.γ) ((p.ρa)⁻¹ • (bvpRightBeam p ω u).ofLp.im.mom),
          Lp.coeFn_smul (p.ρa)⁻¹ (bvpRightBeam p ω u).ofLp.im.mom,
          value_rightH2OfContDiffOn_ae (contDiff_const_mul_re (c := (p.ρa)⁻¹) hf_cd).contDiffOn,
          value_rightH2OfContDiffOn_ae (contDiff_const_mul_im (c := (p.ρa)⁻¹) hf_cd).contDiffOn,
          secondDerivLp_rightH2OfContDiffOn_ae (contDiff_const_mul_im (c := p.EI) hg_cd).contDiffOn,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with ξ hs hs1 hs2 hs3 hsb hg1 hg2
            hvre hvim h2g hz
        have hode := congrArg Complex.im (rightBvp_ode_one p ω u ξ)
        simp only [ofReal_mul, ofReal_inv, add_im, mul_im, add_re, mul_re, ofReal_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_self, inv_re, normSq_ofReal, div_self_mul_self',
          inv_im, neg_zero, zero_div, sub_zero, zero_add, add_zero, zero_mul, zero_im] at hode
        change (((ω • (bvpRightBeam p ω u).ofLp.re.mom) - ((-p.γ) • ((p.ρa)⁻¹ •
          (bvpRightBeam p ω u).ofLp.im.mom) - secondDerivLp _)) : RightIntervalLp) ξ =
          (0 : RightIntervalLp) ξ
        rw [hs, Pi.sub_apply, hs1, Pi.smul_apply, smul_eq_mul,
          show (bvpRightBeam p ω u).ofLp.re.mom = p.ρa • Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_re (c := (p.ρa)⁻¹) hf_cd).contDiffOn) from rfl,
          hs2, Pi.smul_apply, smul_eq_mul, hvre, hsb, Pi.sub_apply, hg1, Pi.smul_apply,
          smul_eq_mul, hg2, Pi.smul_apply, smul_eq_mul,
          show (bvpRightBeam p ω u).ofLp.im.mom = p.ρa • Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_im (c := (p.ρa)⁻¹) hf_cd).contDiffOn) from rfl,
          hs3, Pi.smul_apply, smul_eq_mul, hvim, h2g, iteratedDeriv_two_const_mul_im hg_cd, hz,
          Pi.zero_apply]
        have hρ := p.ρa_ne_zero
        calc ω * (p.ρa * ((p.ρa)⁻¹ * (rightBvpF p ω u ξ).re)) -
              (-p.γ * ((p.ρa)⁻¹ * (p.ρa * ((p.ρa)⁻¹ * (rightBvpF p ω u ξ).im))) -
                p.EI * (deriv (deriv (rightBvpG p ω u)) ξ).im)
            = ω * (rightBvpF p ω u ξ).re + p.γ * (p.ρa)⁻¹ * (rightBvpF p ω u ξ).im +
                p.EI * (deriv (deriv (rightBvpG p ω u)) ξ).im := by field_simp [hρ]; ring
          _ = 0 := by linarith [hode]
      · rw [BeamStateSpace.sub_curv, BeamStateSpace.smul_curv, rightSysOp_apply_curv, hw1im]
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub (ω • (bvpRightBeam p ω u).ofLp.re.curv) _,
          Lp.coeFn_smul ω (bvpRightBeam p ω u).ofLp.re.curv,
          Lp.coeFn_smul (p.EI)⁻¹ (Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_re (c := p.EI) hg_cd).contDiffOn)),
          value_rightH2OfContDiffOn_ae (contDiff_const_mul_re (c := p.EI) hg_cd).contDiffOn,
          secondDerivLp_rightH2OfContDiffOn_ae
            (contDiff_const_mul_im (c := (p.ρa)⁻¹) hf_cd).contDiffOn,
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with ξ hs hs1 hs2 hvg h2f hz
        have hode := congrArg Complex.im (rightBvp_ode_two p ω u ξ)
        simp only [ofReal_inv, neg_mul, add_im, neg_im, mul_im, inv_re, ofReal_re, normSq_ofReal,
          div_self_mul_self', inv_im, ofReal_im, neg_zero, zero_div, zero_mul, add_zero, mul_re,
          I_re, mul_zero, I_im, mul_one, sub_self, zero_add, zero_im] at hode
        change ((ω • (bvpRightBeam p ω u).ofLp.re.curv - secondDerivLp _) : RightIntervalLp) ξ =
          (0 : RightIntervalLp) ξ
        rw [hs, Pi.sub_apply, hs1, Pi.smul_apply, smul_eq_mul,
          show (bvpRightBeam p ω u).ofLp.re.curv = (p.EI)⁻¹ • Wkp.value 2 (rightH2OfContDiffOn
            (contDiff_const_mul_re (c := p.EI) hg_cd).contDiffOn) from rfl,
          hs2, Pi.smul_apply, smul_eq_mul, hvg, h2f, iteratedDeriv_two_const_mul_im hf_cd, hz,
          Pi.zero_apply]
        have hEI := p.EI_ne_zero
        calc ω * ((p.EI)⁻¹ * (p.EI * (rightBvpG p ω u ξ).re)) -
              (p.ρa)⁻¹ * (deriv (deriv (rightBvpF p ω u)) ξ).im
            = -(p.ρa)⁻¹ * (deriv (deriv (rightBvpF p ω u)) ξ).im +
                ω * (rightBvpG p ω u ξ).re := by field_simp [hEI]; ring
          _ = 0 := by linarith [hode]
  · apply ofLp_injective 2; apply Complexification.ext
    · rw [LinearPMap.complexifyL2_apply_re, rightBeamBCS_bdryOp_apply, complexControlEquiv_symm_re,
        rightBdryOp_apply, hw1re, valAt0_rightH2OfContDiffOn,
        derivAt0_rightH2OfContDiffOn (contDiff_const_mul_re hf_cd), deriv_const_mul_re hf_2,
        rightBvpF_eval_zero, deriv_rightBvpF_eval_zero, mul_re, ofReal_re, ofReal_im, zero_mul,
        sub_zero, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        ← mul_assoc, inv_mul_cancel₀ p.ρa_ne_zero, one_mul,
        ← mul_assoc, inv_mul_cancel₀ p.ρa_ne_zero, one_mul]
    · rw [LinearPMap.complexifyL2_apply_im, rightBeamBCS_bdryOp_apply, complexControlEquiv_symm_im,
        rightBdryOp_apply, hw1im, valAt0_rightH2OfContDiffOn,
        derivAt0_rightH2OfContDiffOn (contDiff_const_mul_im hf_cd), deriv_const_mul_im hf_2,
        rightBvpF_eval_zero, deriv_rightBvpF_eval_zero, mul_im, ofReal_re, ofReal_im, zero_mul,
        add_zero, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        ← mul_assoc, inv_mul_cancel₀ p.ρa_ne_zero, one_mul,
        ← mul_assoc, inv_mul_cancel₀ p.ρa_ne_zero, one_mul]

/-- Exact BVP identification of the right-panel BCS transfer operator `P_r(iω)`. -/
theorem rightBeamBCS_transferCLM_eq (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) :
    complexControlEquiv ((rightBeamBCS p).transferCLM (imag_mem_rightBeamBCS p ω)
      (complexControlEquiv.symm u)) = rightBeamTransferCLM p ω u := by
  have hg_cd := contDiff_rightBvpG p ω u
  have hg_2 : ContDiff ℝ 2 (rightBvpG p ω u) := hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hbvp := bvpRightBeam_eq_boundarySolutionCLM p ω u
  have hre : (bvpRightBeam p ω u).ofLp.re ∈ (rightSysOp p).domain :=
    (rightBeamBCS_mem_sysOp_domain_iff _).mp
      ((LinearPMap.mem_complexifyL2_domain _ _).mp (bvpRightBeam_mem_domain p ω u)).1
  have him : (bvpRightBeam p ω u).ofLp.im ∈ (rightSysOp p).domain :=
    (rightBeamBCS_mem_sysOp_domain_iff _).mp
      ((LinearPMap.mem_complexifyL2_domain _ _).mp (bvpRightBeam_mem_domain p ω u)).2
  have hw2re : rightCurvH2 ⟨(bvpRightBeam p ω u).ofLp.re, (mem_rightSysOp_domain_iff _).mp hre⟩ =
      rightH2OfContDiffOn (contDiff_const_mul_re (c := p.EI) hg_cd).contDiffOn :=
    rightCurvH2_eq_of_value (by
      change p.EI • ((p.EI)⁻¹ • _) = _; rw [smul_smul, mul_inv_cancel₀ p.EI_ne_zero, one_smul])
  have hw2im : rightCurvH2 ⟨(bvpRightBeam p ω u).ofLp.im, (mem_rightSysOp_domain_iff _).mp him⟩ =
      rightH2OfContDiffOn (contDiff_const_mul_im (c := p.EI) hg_cd).contDiffOn :=
    rightCurvH2_eq_of_value (by
      change p.EI • ((p.EI)⁻¹ • _) = _; rw [smul_smul, mul_inv_cancel₀ p.EI_ne_zero, one_smul])
  have hsub_re : (⟨((rightBeamBCS p).boundarySolutionCLM (imag_mem_rightBeamBCS p ω)
      (complexControlEquiv.symm u)).ofLp.re, (rightBeamBCS_mem_sysOp_domain_iff _).mp
      ((LinearPMap.mem_complexifyL2_domain _ _).mp
        ((rightBeamBCS p).boundarySolutionCLM_mem_domain (imag_mem_rightBeamBCS p ω)
          (complexControlEquiv.symm u))).1⟩ : (rightSysOp p).domain) =
      ⟨(bvpRightBeam p ω u).ofLp.re, hre⟩ :=
    Subtype.ext (congrArg (fun w ↦ w.ofLp.re) hbvp.symm)
  have hsub_im : (⟨((rightBeamBCS p).boundarySolutionCLM (imag_mem_rightBeamBCS p ω)
      (complexControlEquiv.symm u)).ofLp.im, (rightBeamBCS_mem_sysOp_domain_iff _).mp
      ((LinearPMap.mem_complexifyL2_domain _ _).mp
        ((rightBeamBCS p).boundarySolutionCLM_mem_domain (imag_mem_rightBeamBCS p ω)
          (complexControlEquiv.symm u))).2⟩ : (rightSysOp p).domain) =
      ⟨(bvpRightBeam p ω u).ofLp.im, him⟩ :=
    Subtype.ext (congrArg (fun w ↦ w.ofLp.im) hbvp.symm)
  rw [rightBeamTransferCLM_eq_bvp]
  apply ofLp_injective 2; ext i; fin_cases i
  · simp only [Fin.zero_eta, complexControlEquiv_apply_zero, BoundaryControlNode.transferCLM_apply,
      BoundaryControlNode.transferLinearMap_apply_re,
      BoundaryControlNode.transferLinearMap_apply_im, mkComplexControl_zero]
    rw [rightBeamBCS_obsOp_apply, rightBeamBCS_obsOp_apply, hsub_re, hsub_im]
    apply Complex.ext <;> dsimp only
    · simp only [rightObsOp_apply, hw2re, mkControl_zero,
        derivAt0_rightH2OfContDiffOn (contDiff_const_mul_re hg_cd), deriv_const_mul_re hg_2,
        mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    · simp only [rightObsOp_apply, hw2im, mkControl_zero,
        derivAt0_rightH2OfContDiffOn (contDiff_const_mul_im hg_cd), deriv_const_mul_im hg_2,
        mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
  · simp only [Fin.mk_one, complexControlEquiv_apply_one, BoundaryControlNode.transferCLM_apply,
      BoundaryControlNode.transferLinearMap_apply_re,
      BoundaryControlNode.transferLinearMap_apply_im, mkComplexControl_one]
    rw [rightBeamBCS_obsOp_apply, rightBeamBCS_obsOp_apply, hsub_re, hsub_im]
    apply Complex.ext <;> dsimp only
    · rw [rightObsOp_apply, hw2re, mkControl_one,
        valAt0_rightH2OfContDiffOn (contDiff_const_mul_re (c := p.EI) hg_cd).contDiffOn]
      simp [neg_re, mul_re]
    · rw [rightObsOp_apply, hw2im, mkControl_one,
        valAt0_rightH2OfContDiffOn (contDiff_const_mul_im (c := p.EI) hg_cd).contDiffOn]
      simp [neg_im, mul_im]


private lemma leftBeamBCS_boundarySolutionCLM_eq (p : SatelliteConstants) (ω : ℝ)
    (u : ℂ₂[ControlSpace]) :
    let zr := (rightBeamBCS p).boundarySolutionCLM (imag_mem_rightBeamBCS p ω)
      (paritySignCLM.complexifyL2 u)
    (leftBeamBCS p).boundarySolutionCLM (imag_mem_leftBeamBCS p ω) u =
      (beamReflectionEquiv p).toContinuousLinearEquiv.toContinuousLinearMap.complexifyL2 zr := by
  intro zr
  let zl := (beamReflectionEquiv p).toContinuousLinearEquiv.toContinuousLinearMap.complexifyL2 zr
  have hzr_dom := (rightBeamBCS p).boundarySolutionCLM_mem_domain
    (imag_mem_rightBeamBCS p ω) (paritySignCLM.complexifyL2 u)
  have hzr_re_dom : zr.ofLp.re ∈ (rightSysOp p).domain :=
    (rightBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hzr_dom).1
  have hzr_im_dom : zr.ofLp.im ∈ (rightSysOp p).domain :=
    (rightBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hzr_dom).2
  have hzl_re_eq : zl.ofLp.re = beamReflectionEquiv p zr.ofLp.re := by
    simp [zl, ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]
  have hzl_im_eq : zl.ofLp.im = beamReflectionEquiv p zr.ofLp.im := by
    simp [zl, ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]
  have hzl_re_dom : zl.ofLp.re ∈ (leftSysOp p).domain := by
    rw [hzl_re_eq, mem_leftSysOp_domain_iff, beamReflectionEquiv_mem_leftSysDomain_iff,
      ← mem_rightSysOp_domain_iff]
    exact hzr_re_dom
  have hzl_im_dom : zl.ofLp.im ∈ (leftSysOp p).domain := by
    rw [hzl_im_eq, mem_leftSysOp_domain_iff, beamReflectionEquiv_mem_leftSysDomain_iff,
      ← mem_rightSysOp_domain_iff]
    exact hzr_im_dom
  have hzl_dom : zl ∈ (leftBeamBCS p).sysOp.complexifyL2.domain := by
    rw [LinearPMap.mem_complexifyL2_domain, leftBeamBCS_mem_sysOp_domain_iff,
      leftBeamBCS_mem_sysOp_domain_iff]
    exact ⟨hzl_re_dom, hzl_im_dom⟩
  have hlam_l := imag_mem_leftBeamBCS p ω
  have hsys_r := (rightBeamBCS p).sysOp_boundarySolutionCLM
    (imag_mem_rightBeamBCS p ω) (paritySignCLM.complexifyL2 u)
  have hbdry_r := (rightBeamBCS p).bdryOp_boundarySolutionCLM
    (imag_mem_rightBeamBCS p ω) (paritySignCLM.complexifyL2 u)
  have hsys_l : ((ω : ℂ) * Complex.I) • zl -
      (leftBeamBCS p).sysOp.complexifyL2 ⟨zl, hzl_dom⟩ = 0 := by
    have hre : leftSysOp p ⟨zl.ofLp.re, (leftBeamBCS_mem_sysOp_domain_iff _).mp
          ((LinearPMap.mem_complexifyL2_domain _ _).mp hzl_dom).1⟩ =
        beamReflectionEquiv p (rightSysOp p ⟨zr.ofLp.re, hzr_re_dom⟩) := by
      have hsub : (⟨zl.ofLp.re, (leftBeamBCS_mem_sysOp_domain_iff _).mp
            ((LinearPMap.mem_complexifyL2_domain _ _).mp hzl_dom).1⟩ :
            (leftSysOp p).domain) =
          ⟨beamReflectionEquiv p zr.ofLp.re, (mem_leftSysOp_domain_iff _).mpr
            ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
              ((mem_rightSysOp_domain_iff _).mp hzr_re_dom))⟩ :=
        Subtype.ext hzl_re_eq
      rw [hsub]; exact leftSysOp_apply_refl ⟨zr.ofLp.re, hzr_re_dom⟩
    have him : leftSysOp p ⟨zl.ofLp.im, (leftBeamBCS_mem_sysOp_domain_iff _).mp
          ((LinearPMap.mem_complexifyL2_domain _ _).mp hzl_dom).2⟩ =
        beamReflectionEquiv p (rightSysOp p ⟨zr.ofLp.im, hzr_im_dom⟩) := by
      have hsub : (⟨zl.ofLp.im, (leftBeamBCS_mem_sysOp_domain_iff _).mp
            ((LinearPMap.mem_complexifyL2_domain _ _).mp hzl_dom).2⟩ :
            (leftSysOp p).domain) =
          ⟨beamReflectionEquiv p zr.ofLp.im, (mem_leftSysOp_domain_iff _).mpr
            ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
              ((mem_rightSysOp_domain_iff _).mp hzr_im_dom))⟩ :=
        Subtype.ext hzl_im_eq
      rw [hsub]; exact leftSysOp_apply_refl ⟨zr.ofLp.im, hzr_im_dom⟩
    have hsys_eq : (leftBeamBCS p).sysOp.complexifyL2 ⟨zl, hzl_dom⟩ =
        (beamReflectionEquiv p).toContinuousLinearEquiv.toContinuousLinearMap.complexifyL2
          ((rightBeamBCS p).sysOp.complexifyL2 ⟨zr, hzr_dom⟩) := by
      apply ofLp_injective 2; apply Complexification.ext
      · rw [LinearPMap.complexifyL2_apply_re, leftBeamBCS_sysOp_apply]
        conv_rhs =>
          rw [ContinuousLinearMap.ofLp_complexifyL2_apply,
            ContinuousLinearMap.complexify_apply_re, LinearPMap.complexifyL2_apply_re,
            rightBeamBCS_sysOp_apply]
        exact hre
      · rw [LinearPMap.complexifyL2_apply_im, leftBeamBCS_sysOp_apply]
        conv_rhs =>
          rw [ContinuousLinearMap.ofLp_complexifyL2_apply,
            ContinuousLinearMap.complexify_apply_im, LinearPMap.complexifyL2_apply_im,
            rightBeamBCS_sysOp_apply]
        exact him
    rw [hsys_eq, hsys_r, map_smul, sub_self]
  have hbdry_l : (leftBeamBCS p).bdryOp.complexifyL2
      ⟨zl, (leftBeamBCS p).domain_le_complexifyL2 hzl_dom⟩ = u := by
    have hre : leftBdryOp p ⟨zl.ofLp.re, (leftBeamBCS_mem_bdryOp_domain_iff _).mp
          ((LinearPMap.mem_complexifyL2_domain _ _).mp
            ((leftBeamBCS p).domain_le_complexifyL2 hzl_dom)).1⟩ =
        paritySignCLM (rightBdryOp p
          ⟨zr.ofLp.re, rightSysOp_domain_le_rightBdryOp p hzr_re_dom⟩) := by
      have hsub : (⟨zl.ofLp.re, (leftBeamBCS_mem_bdryOp_domain_iff _).mp
            ((LinearPMap.mem_complexifyL2_domain _ _).mp
              ((leftBeamBCS p).domain_le_complexifyL2 hzl_dom)).1⟩ : (leftBdryOp p).domain) =
          ⟨beamReflectionEquiv p zr.ofLp.re,
            leftSysOp_domain_le_leftBdryOp p ((mem_leftSysOp_domain_iff _).mpr
              ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
                ((mem_rightSysOp_domain_iff _).mp hzr_re_dom)))⟩ :=
        Subtype.ext hzl_re_eq
      rw [hsub]; exact leftBdryOp_apply_refl ⟨zr.ofLp.re, hzr_re_dom⟩
    have him : leftBdryOp p ⟨zl.ofLp.im, (leftBeamBCS_mem_bdryOp_domain_iff _).mp
          ((LinearPMap.mem_complexifyL2_domain _ _).mp
            ((leftBeamBCS p).domain_le_complexifyL2 hzl_dom)).2⟩ =
        paritySignCLM (rightBdryOp p
          ⟨zr.ofLp.im, rightSysOp_domain_le_rightBdryOp p hzr_im_dom⟩) := by
      have hsub : (⟨zl.ofLp.im, (leftBeamBCS_mem_bdryOp_domain_iff _).mp
            ((LinearPMap.mem_complexifyL2_domain _ _).mp
              ((leftBeamBCS p).domain_le_complexifyL2 hzl_dom)).2⟩ : (leftBdryOp p).domain) =
          ⟨beamReflectionEquiv p zr.ofLp.im,
            leftSysOp_domain_le_leftBdryOp p ((mem_leftSysOp_domain_iff _).mpr
              ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
                ((mem_rightSysOp_domain_iff _).mp hzr_im_dom)))⟩ :=
        Subtype.ext hzl_im_eq
      rw [hsub]; exact leftBdryOp_apply_refl ⟨zr.ofLp.im, hzr_im_dom⟩
    have hbdry_eq : (leftBeamBCS p).bdryOp.complexifyL2
        ⟨zl, (leftBeamBCS p).domain_le_complexifyL2 hzl_dom⟩ =
        paritySignCLM.complexifyL2 ((rightBeamBCS p).bdryOp.complexifyL2
          ⟨zr, (rightBeamBCS p).domain_le_complexifyL2 hzr_dom⟩) := by
      apply ofLp_injective 2; apply Complexification.ext
      · rw [LinearPMap.complexifyL2_apply_re, leftBeamBCS_bdryOp_apply]
        conv_rhs =>
          rw [ContinuousLinearMap.ofLp_complexifyL2_apply,
            ContinuousLinearMap.complexify_apply_re, LinearPMap.complexifyL2_apply_re,
            rightBeamBCS_bdryOp_apply]
        exact hre
      · rw [LinearPMap.complexifyL2_apply_im, leftBeamBCS_bdryOp_apply]
        conv_rhs =>
          rw [ContinuousLinearMap.ofLp_complexifyL2_apply,
            ContinuousLinearMap.complexify_apply_im, LinearPMap.complexifyL2_apply_im,
            rightBeamBCS_bdryOp_apply]
        exact him
    rw [hbdry_eq, hbdry_r]
    apply ofLp_injective 2; apply Complexification.ext <;>
      simp [ContinuousLinearMap.ofLp_complexifyL2_apply, paritySignCLM_idem]
  have huniq := ((leftBeamBCS p).eq_resolvent_add_boundarySolutionCLM_iff
    hlam_l ⟨zl, hzl_dom⟩ 0 u).mp ⟨hsys_l, hbdry_l⟩
  rw [map_zero, zero_add] at huniq
  exact huniq.symm

private lemma leftBeamBCS_transferCLM_eq (p : SatelliteConstants) (ω : ℝ)
    (u : ℂ₂[ControlSpace]) :
    (leftBeamBCS p).transferCLM (imag_mem_leftBeamBCS p ω) u =
      paritySignCLM.complexifyL2 ((rightBeamBCS p).transferCLM
        (imag_mem_rightBeamBCS p ω) (paritySignCLM.complexifyL2 u)) := by
  let zr := (rightBeamBCS p).boundarySolutionCLM (imag_mem_rightBeamBCS p ω)
    (paritySignCLM.complexifyL2 u)
  have hzl := leftBeamBCS_boundarySolutionCLM_eq p ω u
  apply ofLp_injective 2; apply Complexification.ext
  · simp only [BoundaryControlNode.transferCLM_apply,
      BoundaryControlNode.transferLinearMap_apply_re,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]
    rw [leftBeamBCS_obsOp_apply, rightBeamBCS_obsOp_apply]
    have hre : ((leftBeamBCS p).boundarySolutionCLM (imag_mem_leftBeamBCS p ω) u).ofLp.re =
        beamReflectionEquiv p zr.ofLp.re := by
      rw [hzl, ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]
      rfl
    have hre_r : zr.ofLp.re ∈ (rightSysOp p).domain :=
      (rightBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp
        ((rightBeamBCS p).boundarySolutionCLM_mem_domain
          (imag_mem_rightBeamBCS p ω) (paritySignCLM.complexifyL2 u))).1
    have hobs := leftObsOp_apply_refl ⟨zr.ofLp.re, hre_r⟩
    have hsub : (⟨((leftBeamBCS p).boundarySolutionCLM _ u).ofLp.re,
        (leftBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp
          ((leftBeamBCS p).boundarySolutionCLM_mem_domain
            (imag_mem_leftBeamBCS p ω) u)).1⟩ : (leftSysOp p).domain) =
        ⟨beamReflectionEquiv p zr.ofLp.re, (mem_leftSysOp_domain_iff _).mpr
          ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
            ((mem_rightSysOp_domain_iff _).mp hre_r))⟩ := Subtype.ext hre
    rw [hsub]; exact hobs
  · simp only [BoundaryControlNode.transferCLM_apply,
      BoundaryControlNode.transferLinearMap_apply_im,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]
    rw [leftBeamBCS_obsOp_apply, rightBeamBCS_obsOp_apply]
    have him : ((leftBeamBCS p).boundarySolutionCLM (imag_mem_leftBeamBCS p ω) u).ofLp.im =
        beamReflectionEquiv p zr.ofLp.im := by
      rw [hzl, ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]
      rfl
    have him_r : zr.ofLp.im ∈ (rightSysOp p).domain :=
      (rightBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp
        ((rightBeamBCS p).boundarySolutionCLM_mem_domain
          (imag_mem_rightBeamBCS p ω) (paritySignCLM.complexifyL2 u))).2
    have hobs := leftObsOp_apply_refl ⟨zr.ofLp.im, him_r⟩
    have hsub : (⟨((leftBeamBCS p).boundarySolutionCLM _ u).ofLp.im,
        (leftBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp
          ((leftBeamBCS p).boundarySolutionCLM_mem_domain
            (imag_mem_leftBeamBCS p ω) u)).2⟩ : (leftSysOp p).domain) =
        ⟨beamReflectionEquiv p zr.ofLp.im, (mem_leftSysOp_domain_iff _).mpr
          ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
            ((mem_rightSysOp_domain_iff _).mp him_r))⟩ := Subtype.ext him
    rw [hsub]; exact hobs

private lemma beamBCS_boundarySolutionCLM_eq (p : SatelliteConstants) (ω : ℝ)
    (u : ℂ₂[ControlSpace]) :
    let zl := (leftBeamBCS p).boundarySolutionCLM (imag_mem_leftBeamBCS p ω) u
    let zr := (rightBeamBCS p).boundarySolutionCLM (imag_mem_rightBeamBCS p ω) u
    (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u =
      toLp 2 ⟨toLp 2 (zl.ofLp.re, zr.ofLp.re), toLp 2 (zl.ofLp.im, zr.ofLp.im)⟩ := by
  intro zl zr
  let zb : ℂ₂[BeamSpace p] :=
    toLp 2 ⟨toLp 2 (zl.ofLp.re, zr.ofLp.re), toLp 2 (zl.ofLp.im, zr.ofLp.im)⟩
  have hzl_dom := (leftBeamBCS p).boundarySolutionCLM_mem_domain (imag_mem_leftBeamBCS p ω) u
  have hzr_dom := (rightBeamBCS p).boundarySolutionCLM_mem_domain (imag_mem_rightBeamBCS p ω) u
  have hzl_re : zl.ofLp.re ∈ (leftSysOp p).domain :=
    (leftBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hzl_dom).1
  have hzl_im : zl.ofLp.im ∈ (leftSysOp p).domain :=
    (leftBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hzl_dom).2
  have hzr_re : zr.ofLp.re ∈ (rightSysOp p).domain :=
    (rightBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hzr_dom).1
  have hzr_im : zr.ofLp.im ∈ (rightSysOp p).domain :=
    (rightBeamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hzr_dom).2
  have hbd_l := (leftBeamBCS p).bdryOp_boundarySolutionCLM (imag_mem_leftBeamBCS p ω) u
  have hbd_r := (rightBeamBCS p).bdryOp_boundarySolutionCLM (imag_mem_rightBeamBCS p ω) u
  have hbd_re : leftBdryOp p ⟨zl.ofLp.re, leftSysOp_domain_le_leftBdryOp p hzl_re⟩ =
      rightBdryOp p ⟨zr.ofLp.re, rightSysOp_domain_le_rightBdryOp p hzr_re⟩ := by
    have h1 := congrArg (fun w : ℂ₂[ControlSpace] ↦ w.ofLp.re) hbd_l
    have h2 := congrArg (fun w : ℂ₂[ControlSpace] ↦ w.ofLp.re) hbd_r
    rw [LinearPMap.complexifyL2_apply_re, leftBeamBCS_bdryOp_apply] at h1
    rw [LinearPMap.complexifyL2_apply_re, rightBeamBCS_bdryOp_apply] at h2
    exact h1.trans h2.symm
  have hbd_im : leftBdryOp p ⟨zl.ofLp.im, leftSysOp_domain_le_leftBdryOp p hzl_im⟩ =
      rightBdryOp p ⟨zr.ofLp.im, rightSysOp_domain_le_rightBdryOp p hzr_im⟩ := by
    have h1 := congrArg (fun w : ℂ₂[ControlSpace] ↦ w.ofLp.im) hbd_l
    have h2 := congrArg (fun w : ℂ₂[ControlSpace] ↦ w.ofLp.im) hbd_r
    rw [LinearPMap.complexifyL2_apply_im, leftBeamBCS_bdryOp_apply] at h1
    rw [LinearPMap.complexifyL2_apply_im, rightBeamBCS_bdryOp_apply] at h2
    exact h1.trans h2.symm
  have hzb_dom : zb ∈ (beamBCS p).sysOp.complexifyL2.domain := by
    rw [LinearPMap.mem_complexifyL2_domain, beamBCS_mem_sysOp_domain_iff,
      beamBCS_mem_sysOp_domain_iff]
    exact ⟨(mem_beamSysOp_domain_iff _).mpr
        ((mem_beamSysDomain_iff _).mpr ⟨hzl_re, hzr_re, hbd_re⟩),
      (mem_beamSysOp_domain_iff _).mpr
        ((mem_beamSysDomain_iff _).mpr ⟨hzl_im, hzr_im, hbd_im⟩)⟩
  have hsys_l := (leftBeamBCS p).sysOp_boundarySolutionCLM (imag_mem_leftBeamBCS p ω) u
  have hsys_r := (rightBeamBCS p).sysOp_boundarySolutionCLM (imag_mem_rightBeamBCS p ω) u
  have hsys_b : ((ω : ℂ) * Complex.I) • zb -
      (beamBCS p).sysOp.complexifyL2 ⟨zb, hzb_dom⟩ = 0 := by
    have hl_re := congrArg (fun w : ℂ₂[LeftBeamSpace p] ↦ w.ofLp.re) hsys_l
    have hl_im := congrArg (fun w : ℂ₂[LeftBeamSpace p] ↦ w.ofLp.im) hsys_l
    have hr_re := congrArg (fun w : ℂ₂[RightBeamSpace p] ↦ w.ofLp.re) hsys_r
    have hr_im := congrArg (fun w : ℂ₂[RightBeamSpace p] ↦ w.ofLp.im) hsys_r
    simp only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_smul, Complexification.smul_re,
      leftBeamBCS_sysOp_apply] at hl_re
    simp only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_smul, Complexification.smul_re,
      rightBeamBCS_sysOp_apply] at hr_re
    simp only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_smul, Complexification.smul_im,
      leftBeamBCS_sysOp_apply] at hl_im
    simp only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_smul, Complexification.smul_im,
      rightBeamBCS_sysOp_apply] at hr_im
    have hw_re : ((ω : ℂ) * Complex.I).re = 0 := by simp
    have hw_im : ((ω : ℂ) * Complex.I).im = ω := by simp
    apply ofLp_injective 2; apply Complexification.ext
    · rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Complexification.sub_re, Complexification.smul_re,
        LinearPMap.complexifyL2_apply_re, beamBCS_sysOp_apply, WithLp.ofLp_zero,
        Complexification.zero_re, hw_re, hw_im, zero_smul, zero_sub]
      apply ofLp_injective 2; apply Prod.ext
      · change -((ω • zb.ofLp.im).fst) - (beamSysOp p ⟨zb.ofLp.re, _⟩).fst = 0
        rw [beamSysOp_apply_fst]
        have h := hl_re.symm
        rw [hw_re, hw_im, zero_smul, zero_sub] at h
        exact sub_eq_zero.mpr (by simpa [zb] using h)
      · change -((ω • zb.ofLp.im).snd) - (beamSysOp p ⟨zb.ofLp.re, _⟩).snd = 0
        rw [beamSysOp_apply_snd]
        have h := hr_re.symm
        rw [hw_re, hw_im, zero_smul, zero_sub] at h
        exact sub_eq_zero.mpr (by simpa [zb] using h)
    · rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Complexification.sub_im, Complexification.smul_im,
        LinearPMap.complexifyL2_apply_im, beamBCS_sysOp_apply, WithLp.ofLp_zero,
        Complexification.zero_im, hw_re, hw_im, zero_smul, add_zero]
      apply ofLp_injective 2; apply Prod.ext
      · change (ω • zb.ofLp.re).fst - (beamSysOp p ⟨zb.ofLp.im, _⟩).fst = 0
        rw [beamSysOp_apply_fst]
        have h := hl_im.symm
        rw [hw_re, hw_im, zero_smul, add_zero] at h
        exact sub_eq_zero.mpr (by simpa [zb] using h)
      · change (ω • zb.ofLp.re).snd - (beamSysOp p ⟨zb.ofLp.im, _⟩).snd = 0
        rw [beamSysOp_apply_snd]
        have h := hr_im.symm
        rw [hw_re, hw_im, zero_smul, add_zero] at h
        exact sub_eq_zero.mpr (by simpa [zb] using h)
  have hbdry_b : (beamBCS p).bdryOp.complexifyL2
      ⟨zb, (beamBCS p).domain_le_complexifyL2 hzb_dom⟩ = u := by
    apply ofLp_injective 2; apply Complexification.ext
    · rw [LinearPMap.complexifyL2_apply_re, beamBCS_bdryOp_apply, beamBdryOp_eq_right]
      have h1 := congrArg (fun w : ℂ₂[ControlSpace] ↦ w.ofLp.re) hbd_r
      rw [LinearPMap.complexifyL2_apply_re, rightBeamBCS_bdryOp_apply] at h1; exact h1
    · rw [LinearPMap.complexifyL2_apply_im, beamBCS_bdryOp_apply, beamBdryOp_eq_right]
      have h2 := congrArg (fun w : ℂ₂[ControlSpace] ↦ w.ofLp.im) hbd_r
      rw [LinearPMap.complexifyL2_apply_im, rightBeamBCS_bdryOp_apply] at h2; exact h2
  have hlam_b := imag_mem_beamBCS p ω
  have huniq := ((beamBCS p).eq_resolvent_add_boundarySolutionCLM_iff hlam_b ⟨zb, hzb_dom⟩ 0 u).mp
    ⟨hsys_b, hbdry_b⟩
  rw [map_zero, zero_add] at huniq
  exact huniq.symm

/-- Exact closed-form transfer equivalence `P_b(iω) = \mathrm{diag}(⋯)` for the combined two-beam
boundary control node `beamBCS p` at every real frequency `ω`. -/
theorem beamBCS_transferCLM_eq (p : SatelliteConstants) (ω : ℝ) (u : ComplexControlSpace) :
    complexControlEquiv ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)
      (complexControlEquiv.symm u)) = beamTransferDiagCLM p ω u := by
  have hadd : (beamBCS p).transferCLM (imag_mem_beamBCS p ω) (complexControlEquiv.symm u) =
      (leftBeamBCS p).transferCLM (imag_mem_leftBeamBCS p ω) (complexControlEquiv.symm u) +
      (rightBeamBCS p).transferCLM (imag_mem_rightBeamBCS p ω) (complexControlEquiv.symm u) := by
    have hzb := beamBCS_boundarySolutionCLM_eq p ω (complexControlEquiv.symm u)
    apply ofLp_injective 2; apply Complexification.ext
    · simp only [WithLp.ofLp_add, Complexification.add_re, BoundaryControlNode.transferCLM_apply,
        BoundaryControlNode.transferLinearMap_apply_re]
      rw [beamBCS_obsOp_apply, leftBeamBCS_obsOp_apply, rightBeamBCS_obsOp_apply, beamObsOp_apply]
      have hre1 : ((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)
          (complexControlEquiv.symm u)).ofLp.re.fst =
          ((leftBeamBCS p).boundarySolutionCLM (imag_mem_leftBeamBCS p ω)
            (complexControlEquiv.symm u)).ofLp.re := by rw [hzb]; rfl
      have hre2 : ((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)
          (complexControlEquiv.symm u)).ofLp.re.snd =
          ((rightBeamBCS p).boundarySolutionCLM (imag_mem_rightBeamBCS p ω)
            (complexControlEquiv.symm u)).ofLp.re := by rw [hzb]; rfl
      change _ = leftObsOp p _ + rightObsOp p _
      congr 1
      · exact congrArg (leftObsOp p) (Subtype.ext hre1)
      · exact congrArg (rightObsOp p) (Subtype.ext hre2)
    · simp only [WithLp.ofLp_add, Complexification.add_im, BoundaryControlNode.transferCLM_apply,
        BoundaryControlNode.transferLinearMap_apply_im]
      rw [beamBCS_obsOp_apply, leftBeamBCS_obsOp_apply, rightBeamBCS_obsOp_apply, beamObsOp_apply]
      have him1 : ((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)
          (complexControlEquiv.symm u)).ofLp.im.fst =
          ((leftBeamBCS p).boundarySolutionCLM (imag_mem_leftBeamBCS p ω)
            (complexControlEquiv.symm u)).ofLp.im := by rw [hzb]; rfl
      have him2 : ((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)
          (complexControlEquiv.symm u)).ofLp.im.snd =
          ((rightBeamBCS p).boundarySolutionCLM (imag_mem_rightBeamBCS p ω)
            (complexControlEquiv.symm u)).ofLp.im := by rw [hzb]; rfl
      change _ = leftObsOp p _ + rightObsOp p _
      congr 1
      · exact congrArg (leftObsOp p) (Subtype.ext him1)
      · exact congrArg (rightObsOp p) (Subtype.ext him2)
  have hJ : ∀ w : ComplexControlSpace,
      complexControlEquiv (paritySignCLM.complexifyL2 (complexControlEquiv.symm w)) =
        diagComplexControlCLM 1 (-1) w := fun w ↦ by
    apply ofLp_injective 2; ext i; fin_cases i <;> apply Complex.ext <;>
      simp [ContinuousLinearMap.ofLp_complexifyL2_apply]
  have hJ' : paritySignCLM.complexifyL2 (complexControlEquiv.symm u) =
      complexControlEquiv.symm (diagComplexControlCLM 1 (-1) u) := by
    rw [← hJ u, complexControlEquiv.symm_apply_apply]
  have hJ_l : ∀ z : ℂ₂[ControlSpace],
      complexControlEquiv (paritySignCLM.complexifyL2 z) =
        diagComplexControlCLM 1 (-1) (complexControlEquiv z) := fun z ↦ by
    simpa using hJ (complexControlEquiv z)
  rw [hadd, map_add, leftBeamBCS_transferCLM_eq, hJ_l, hJ', rightBeamBCS_transferCLM_eq,
    rightBeamBCS_transferCLM_eq, ← rightBeamTransferCLM_add_parity_eq_beamTransferDiagCLM p ω]
  rfl

/-! ### 2. Lemma 3.5: Beam Transfer Growth Bound and `P_b(0)` Nonsingularity -/

/-- **Lemma 3.5 (, part 1)**: `P_b(0)` is nonsingular (bijective). -/
theorem beamBCS_transferCLM_zero_bijective (p : SatelliteConstants) :
    Function.Bijective ((beamBCS p).transferCLM (imag_mem_beamBCS p 0)) := by
  have heq : ((beamBCS p).transferCLM (imag_mem_beamBCS p 0) :
      ℂ₂[ControlSpace] → ℂ₂[ControlSpace]) =
      complexControlEquiv.symm ∘ beamTransferDiagCLM p 0 ∘ complexControlEquiv := by
    ext u
    have h := congrArg complexControlEquiv.symm
      (beamBCS_transferCLM_eq p 0 (complexControlEquiv u))
    simpa [complexControlEquiv.symm_apply_apply] using h
  rw [heq]
  exact complexControlEquiv.symm.bijective.comp
    ((beamTransferDiagCLM_zero_bijective p).comp complexControlEquiv.bijective)

/-- **Lemma 3.5 (, part 2)**: there exists `M > 0` such that
`‖P_b(iω)‖ ≤ M (|ω| + 1)` for all `ω ∈ ℝ`. -/
theorem beamBCS_transferCLM_bound (p : SatelliteConstants) :
    ∃ M > 0, ∀ ω : ℝ,
      ‖(beamBCS p).transferCLM (imag_mem_beamBCS p ω)‖ ≤ M * (|ω| + 1) := by
  rcases exists_beamTransferDiagCLM_high_freq_bound p with ⟨ω₀, hω₀, M₀, hM₀, hhigh⟩
  obtain ⟨C_raw, hC_raw⟩ := (BoundaryControlNode.isGraphBoundedObs_iff _).mp
    (beamBCS_isGraphBoundedObs p)
  let C_b : ℝ := max C_raw 0
  let C_g : ℝ := Real.sqrt 2 * C_b
  have hcont : Continuous (fun ω : ℝ ↦
      (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)) :=
    (beamBCS p).continuous_boundarySolutionCLM_of_continuous (by fun_prop) (imag_mem_beamBCS p)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.norm.continuousOn (s := Icc (-ω₀) ω₀))
  let M_low : ℝ := C_g * (1 + ω₀) * max B₀ 0 + 1
  refine ⟨max M₀ M_low, by positivity, fun ω ↦ ?_⟩
  by_cases hω : ω₀ ≤ |ω|
  · have hnorm : ‖(beamBCS p).transferCLM (imag_mem_beamBCS p ω)‖ =
        ‖beamTransferDiagCLM p ω‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
        have h4 : (beamBCS p).transferCLM (imag_mem_beamBCS p ω) u =
            complexControlEquiv.symm (beamTransferDiagCLM p ω (complexControlEquiv u)) := by
          have := congrArg complexControlEquiv.symm
            (beamBCS_transferCLM_eq p ω (complexControlEquiv u))
          simpa [complexControlEquiv.symm_apply_apply] using this
        rw [h4, complexControlEquiv.symm.norm_map]
        exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [complexControlEquiv.norm_map])
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
        rw [← beamBCS_transferCLM_eq p ω u, complexControlEquiv.norm_map]
        exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by
          rw [complexControlEquiv.symm.norm_map])
    rw [hnorm]
    exact (hhigh ω hω).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hIcc : ω ∈ Icc (-ω₀) ω₀ := abs_le.mp (le_of_not_ge hω)
    have hD_le : ‖(beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)‖ ≤ max B₀ 0 :=
      (le_trans (le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm) (hB₀ ω hIcc)).trans
        (le_max_left _ _)
    have htr : ‖(beamBCS p).transferCLM (imag_mem_beamBCS p ω)‖ ≤
        C_g * (1 + |ω|) * ‖(beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      set z := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
      have hsys := (beamBCS p).sysOp_boundarySolutionCLM (imag_mem_beamBCS p ω) u
      have hre : ∀ w : ℂ₂[BeamSpace p], ‖w.ofLp.re‖ ≤ ‖w‖ ∧ ‖w.ofLp.im‖ ≤ ‖w‖ := fun w ↦
        ⟨le_of_sq_le_sq (by nlinarith [WithLp.complexification_norm_sq_eq w, sq_nonneg ‖w.ofLp.im‖])
          (norm_nonneg w),
         le_of_sq_le_sq (by nlinarith [WithLp.complexification_norm_sq_eq w, sq_nonneg ‖w.ofLp.re‖])
          (norm_nonneg w)⟩
      let B : ℝ := C_b * (1 + |ω|) * (‖(beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)‖ *
        ‖u‖)
      have hbd : ∀ x : (beamBCS p).sysOp.domain,
          ‖(x : BeamSpace p)‖ ≤ ‖z‖ → ‖(beamBCS p).sysOp x‖ ≤ |ω| * ‖z‖ →
          ‖(beamBCS p).obsOp x‖ ≤ B := fun x hx1 hx2 ↦ by
        refine (hC_raw x).trans ((mul_le_mul_of_nonneg_right (le_max_left C_raw 0)
          (by positivity)).trans ((mul_le_mul_of_nonneg_left (add_le_add hx1 hx2)
            (by positivity)).trans ?_))
        rw [show C_b * (‖z‖ + |ω| * ‖z‖) = C_b * (1 + |ω|) * ‖z‖ by ring]
        exact mul_le_mul_of_nonneg_left
          (((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)).le_opNorm u) (by positivity)
      have hsys_re : ‖(beamBCS p).sysOp ⟨z.ofLp.re, ((LinearPMap.mem_complexifyL2_domain _ _).mp
          ((beamBCS p).boundarySolutionCLM_mem_domain (imag_mem_beamBCS p ω) u)).1⟩‖ ≤
          |ω| * ‖z‖ := by
        have h1 := congrArg (fun w ↦ w.ofLp.re) hsys
        rw [LinearPMap.complexifyL2_apply_re] at h1
        have hnw := (hre (((ω : ℂ) * Complex.I) • z)).1
        rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          at hnw
        exact h1 ▸ hnw
      have hsys_im : ‖(beamBCS p).sysOp ⟨z.ofLp.im, ((LinearPMap.mem_complexifyL2_domain _ _).mp
          ((beamBCS p).boundarySolutionCLM_mem_domain (imag_mem_beamBCS p ω) u)).2⟩‖ ≤
          |ω| * ‖z‖ := by
        have h1 := congrArg (fun w ↦ w.ofLp.im) hsys
        rw [LinearPMap.complexifyL2_apply_im] at h1
        have hnw := (hre (((ω : ℂ) * Complex.I) • z)).2
        rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          at hnw
        exact h1 ▸ hnw
      have hobs_re : ‖((beamBCS p).transferCLM (imag_mem_beamBCS p ω) u).ofLp.re‖ ≤ B := by
        rw [BoundaryControlNode.transferCLM_apply, BoundaryControlNode.transferLinearMap_apply_re]
        exact hbd _ (hre z).1 hsys_re
      have hobs_im : ‖((beamBCS p).transferCLM (imag_mem_beamBCS p ω) u).ofLp.im‖ ≤ B := by
        rw [BoundaryControlNode.transferCLM_apply, BoundaryControlNode.transferLinearMap_apply_im]
        exact hbd _ (hre z).2 hsys_im
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [WithLp.complexification_norm_sq_eq]
      have hsq2 : (2 : ℝ) * B ^ 2 = (C_g * (1 + |ω|) *
          ‖(beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)‖ * ‖u‖) ^ 2 := by
        conv_lhs => rw [(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm]
        dsimp only [C_g, B]; ring
      linarith [pow_le_pow_left₀ (norm_nonneg _) hobs_re 2,
        pow_le_pow_left₀ (norm_nonneg _) hobs_im 2]
    have hnorm_w : |ω| ≤ ω₀ := (not_le.mp hω).le
    have hle_low : ‖(beamBCS p).transferCLM (imag_mem_beamBCS p ω)‖ ≤ M_low := by
      calc ‖(beamBCS p).transferCLM (imag_mem_beamBCS p ω)‖
          ≤ C_g * (1 + |ω|) * ‖(beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)‖ := htr
        _ ≤ C_g * (1 + ω₀) * max B₀ 0 := by gcongr
        _ ≤ M_low := by dsimp [M_low]; linarith
    exact hle_low.trans ((le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg ω])).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end Papers.arxiv_2204_03292
end

