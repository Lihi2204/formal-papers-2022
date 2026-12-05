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

public import Papers.arxiv_2204_03292.ObserverController
public import Papers.arxiv_2204_03292.SatelliteStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Passive and Observer-Based Robust Controllers for the Flexible Satellite Model

Completes Section 4 of Govindaraj, Humaloja, and Paunonen (`arXiv:2204.03292`)
under standard Lean axioms:
* Theorem 4.3 (`passiveController_solvesRobustOutputRegulation_satellite`): the finite-dimensional
  passive internal-model controller solves the robust output regulation problem for the coupled
  flexible satellite model for every `c₁ > 0` and `c₂ > 0`, together with the complex-plane and
  real-axis transfer-function realization identities `\eqref{minrea}`
  (`passiveController_transfer_of_complex`, `passiveController_transfer_minrea`,
  `passiveController_transfer_of_pos`, `passiveController_transfer_coeff_eq_minrea`).
* Theorem 4.4 (`observerController_blocksExosystemError`,
  `observerController_solvesRobustOutputRegulation_satellite`,
  `observerController_solvesRobustOutputRegulation_satellite_adjoint`,
  `exists_hurwitz_gain_satellite`): the infinite-dimensional observer-based internal-model
  controller blocks exosystem errors and solves the robust output regulation problem for the
  satellite model, with explicit stabilizing gain `K₁ = -B₁^*`.
* Section 4.2 (`satellite_passiveController_perturbation_margin`,
  `satellite_observerController_perturbation_margin`): closed-loop stability margins and bounded
  perturbation bounds `‖Δ‖ < α₁ / M_e`.
* Section 4.3 (`simInitialState`, `simInitialState_mem_domain`, `simInitialState_ne_zero`,
  `sim_passiveController_solves`, `sim_observerController_exists_solves`): concrete simulation
  parameters, domain-admissible non-zero initial satellite state, and joint non-vacuity for both
  controllers.

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 4.1.1, Theorem 4.3 & `\eqref{minrea}` (lines 1456–1466).
  - Section 4.1.2, Theorem 4.4 (, lines 1467–1512).
  - Section 4.2 (Robustness of Closed-loop Stability, lines 1513–1517).
  - Section 4.3 (Simulations, lines 1518–1584).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory OperatorSemigroup Set TauCeti TauCeti.Semigroups WithLp
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2204_03292

universe u
local notation "ℂ₂[" E "]" => WithLp 2 (Complexification E)

/-! ### 1. Theorem 4.3: Passive Internal-Model Controller for the Satellite Model -/

/-- Bijectivity of `C R(iω, (satelliteSemigroup p).generator) B` along `iℝ`. -/
theorem satelliteSemigroup_transferCLM_bijective (p : SatelliteConstants) (ω : ℝ) :
    Function.Bijective ((satelliteC p).complexifyL2.comp
      (((satelliteSemigroup p).toStronglyContinuousSemigroup.generator.complexifyL2.resolvent
        ((ω : ℂ) * Complex.I)).comp (satelliteB p).complexifyL2)) := by
  rw [satelliteSemigroup_generator p, ← satelliteTransferCLM_def p ω]
  exact satelliteTransferCLM_bijective p ω

/-- **Theorem 4.3 (closed-loop stability)**: `passiveController sched c₁ c₂` stabilizes the coupled
flexible satellite model for every `c₁ > 0` and `c₂ > 0`. -/
theorem passiveController_closedLoop_exponentiallyStable_satellite (p : SatelliteConstants)
    {q : ℕ} (sched : FrequencySchedule q) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (closedLoopSemigroup (satelliteSemigroup p).toStronglyContinuousSemigroup
      (satelliteB p) (satelliteC p)
      (passiveController sched c₁ c₂)).IsUniformlyExponentiallyStable :=
  passiveController_closedLoop_exponentiallyStable sched (satelliteSemigroup p)
    (satelliteSemigroup_isUniformlyExponentiallyStable p) (adjoint_satelliteB p)
    (satelliteSemigroup_transferCLM_bijective p) hc₁ hc₂

/-- **Theorem 4.3**: `passiveController sched c₁ c₂` solves the Robust
Output Regulation Problem for the coupled flexible satellite model `(A, B, B_d, C)` for every
`c₁ > 0` and `c₂ > 0`. -/
theorem passiveController_solvesRobustOutputRegulation_satellite (p : SatelliteConstants)
    (b_d1 : LeftIntervalLp) (b_d2 : RightIntervalLp) {q : ℕ} (sched : FrequencySchedule q)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    SolvesRobustOutputRegulation sched (satelliteSemigroup p).toStronglyContinuousSemigroup
      (satelliteB p) (satelliteBd p b_d1 b_d2) (satelliteC p) (passiveController sched c₁ c₂) :=
  passiveController_solvesRobustOutputRegulation sched (satelliteSemigroup p)
    (satelliteSemigroup_isUniformlyExponentiallyStable p) (satelliteBd p b_d1 b_d2)
    (adjoint_satelliteB p) (satelliteSemigroup_transferCLM_bijective p) hc₁ hc₂

/-- Transfer-function evaluation `\eqref{minrea}` along the positive real axis `σ > 0`: if
`σ z - 𝒢₁ z = 𝒢₂ e`, then the controller output `K z - κ e` equals
`-(c₂ + 1/σ + ∑_k c₁² σ / (σ² + ω_k²)) e`. -/
theorem passiveController_transfer_of_pos {q : ℕ} (sched : FrequencySchedule q) (c₁ c₂ σ : ℝ)
    (hσ : 0 < σ) (z : PassiveCtrlSpace q) (e : ControlSpace)
    (hz : σ • z - passiveG1 sched z = passiveG2 q c₁ e) :
    (passiveController sched c₁ c₂).gainOp z -
        (passiveController sched c₁ c₂).feedthroughOp e =
      -(c₂ + 1 / σ + ∑ k : Fin q, c₁ ^ 2 * σ / (σ ^ 2 + (sched.freq k) ^ 2)) • e := by
  have hfst : σ • z.fst = -e := by
    have h := congrArg WithLp.fst hz
    simpa [WithLp.sub_fst, WithLp.smul_fst, passiveG1_fst, passiveG2_fst] using h
  have hz_fst : z.fst = -(1 / σ) • e := by
    apply smul_right_injective ControlSpace hσ.ne'
    dsimp only
    rw [hfst, neg_smul, smul_neg, smul_smul, mul_one_div_cancel hσ.ne', one_smul]
  have hk_fst (k : Fin q) :
      (z.snd.ofLp k).fst = -(c₁ * σ / (σ ^ 2 + (sched.freq k) ^ 2)) • e := by
    let ωk := sched.freq k
    have h1 : σ • (z.snd.ofLp k).fst - ωk • (z.snd.ofLp k).snd = (-c₁) • e := by
      have h := congrArg (fun w : PassiveCtrlSpace q ↦ (w.snd.ofLp k).fst) hz
      simpa [ωk, passiveG1_snd_apply, passiveG2_snd_apply] using h
    have h2 : σ • (z.snd.ofLp k).snd + ωk • (z.snd.ofLp k).fst = 0 := by
      have h := congrArg (fun w : PassiveCtrlSpace q ↦ (w.snd.ofLp k).snd) hz
      simpa [ωk, passiveG1_snd_apply, passiveG2_snd_apply, neg_smul, sub_neg_eq_add] using h
    have hv : σ • (z.snd.ofLp k).snd = (-ωk) • (z.snd.ofLp k).fst := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h2
    have hden : 0 < σ ^ 2 + ωk ^ 2 := by positivity
    have hcomb : (σ ^ 2 + ωk ^ 2) • (z.snd.ofLp k).fst = (-(c₁ * σ)) • e := by
      have h1s := congrArg (σ • ·) h1
      dsimp only at h1s
      rw [smul_sub, smul_comm σ ωk, hv, smul_smul, smul_smul, smul_smul, mul_neg, mul_neg,
        neg_smul, neg_smul, sub_neg_eq_add, ← add_smul, ← sq, ← sq, mul_comm σ c₁,
        ← neg_smul] at h1s
      exact h1s
    apply smul_right_injective ControlSpace hden.ne'
    dsimp only
    rw [hcomb, smul_smul, mul_neg]
    congr 2; field_simp [hden.ne']; rfl
  rw [passiveController_gainOp_apply, hz_fst, passiveController_feedthroughOp_apply]
  have hsum : ∑ k : Fin q, c₁ • (z.snd.ofLp k).fst =
      -(∑ k : Fin q, c₁ ^ 2 * σ / (σ ^ 2 + (sched.freq k) ^ 2)) • e := by
    calc ∑ k : Fin q, c₁ • (z.snd.ofLp k).fst
        = ∑ k : Fin q, (-(c₁ ^ 2 * σ / (σ ^ 2 + (sched.freq k) ^ 2))) • e := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hk_fst k, smul_smul, mul_neg]
          congr 1; ring
      _ = (∑ k : Fin q, -(c₁ ^ 2 * σ / (σ ^ 2 + (sched.freq k) ^ 2))) • e := by
          rw [← Finset.sum_smul]
      _ = -(∑ k : Fin q, c₁ ^ 2 * σ / (σ ^ 2 + (sched.freq k) ^ 2)) • e := by
          rw [Finset.sum_neg_distrib, neg_smul]
  rw [hsum, neg_smul, neg_smul, neg_smul, add_smul, add_smul]
  abel

/-- At `c₁ = √2`, each symmetric pole pair `(σ - iω_k)⁻¹ + (σ + iω_k)⁻¹` in `\eqref{minrea}`
matches `(√2)² σ / (σ² + ω_k²)`. -/
theorem real_pole_pair_eq_passive_term (σ ωk : ℝ) (hσ : 0 < σ) :
    ((Real.sqrt 2) ^ 2 * σ / (σ ^ 2 + ωk ^ 2) : ℂ) =
      1 / ((σ : ℂ) - Complex.I * ωk) + 1 / ((σ : ℂ) + Complex.I * ωk) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp : (σ : ℂ) - Complex.I * ωk ≠ 0 := fun h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hr
    linarith
  have hm : (σ : ℂ) + Complex.I * ωk ≠ 0 := fun h ↦ by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hr
    linarith
  have hp' : (σ : ℂ) - ↑ωk * Complex.I ≠ 0 := by simpa [mul_comm] using hp
  have hm' : (σ : ℂ) + ↑ωk * Complex.I ≠ 0 := by simpa [mul_comm] using hm
  have hden : (σ : ℂ) ^ 2 + (ωk : ℂ) ^ 2 ≠ 0 := by
    have hre : ((σ : ℂ) ^ 2 + (ωk : ℂ) ^ 2).re = σ ^ 2 + ωk ^ 2 := by
      simp [Complex.add_re, sq]
    intro h
    rw [h, Complex.zero_re] at hre
    nlinarith [sq_nonneg ωk]
  rw [hsq]
  field_simp [hp', hm', hden]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Scalar realization identity `\eqref{minrea}` along `σ > 0` at `c₁ = √2`:
`-(c₂ + 1/σ + ∑_k 2σ/(σ² + ω_k²)) = -c₂ - 1/σ - ∑_k ((σ - iω_k)⁻¹ + (σ + iω_k)⁻¹)`. -/
theorem passiveController_transfer_coeff_eq_minrea {q : ℕ} (sched : FrequencySchedule q)
    (c₂ σ : ℝ) (hσ : 0 < σ) :
    (-(c₂ + 1 / σ +
        ∑ k : Fin q, (Real.sqrt 2) ^ 2 * σ / (σ ^ 2 + (sched.freq k) ^ 2)) : ℂ) =
      -(c₂ : ℂ) - 1 / (σ : ℂ) -
        ∑ k : Fin q,
          (1 / ((σ : ℂ) - Complex.I * sched.freq k) +
            1 / ((σ : ℂ) + Complex.I * sched.freq k)) := by
  push_cast
  have hsum : ∑ k : Fin q,
      (((Real.sqrt 2 : ℂ) ^ 2 * (σ : ℂ)) / ((σ : ℂ) ^ 2 + (sched.freq k : ℂ) ^ 2)) =
      ∑ k : Fin q, (1 / ((σ : ℂ) - Complex.I * sched.freq k) +
        1 / ((σ : ℂ) + Complex.I * sched.freq k)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [Complex.ofReal_pow] using real_pole_pair_eq_passive_term σ (sched.freq k) hσ
  rw [hsum]
  ring

private def passiveProj0 (q : ℕ) : PassiveCtrlSpace q →L[ℝ] ControlSpace :=
  (ContinuousLinearMap.fst ℝ ControlSpace (PiLp 2 (fun _ : Fin q ↦ HarmonicBlock))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ControlSpace
      (PiLp 2 (fun _ : Fin q ↦ HarmonicBlock))).toContinuousLinearMap

private def passiveProjFst {q : ℕ} (k : Fin q) : PassiveCtrlSpace q →L[ℝ] ControlSpace :=
  let toPi := (ContinuousLinearMap.snd ℝ ControlSpace
      (PiLp 2 (fun _ : Fin q ↦ HarmonicBlock))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ControlSpace
      (PiLp 2 (fun _ : Fin q ↦ HarmonicBlock))).toContinuousLinearMap
  let toHarm := (ContinuousLinearMap.proj k).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ↦ HarmonicBlock)).toContinuousLinearMap.comp
      toPi)
  (ContinuousLinearMap.fst ℝ ControlSpace ControlSpace).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ControlSpace ControlSpace).toContinuousLinearMap.comp
      toHarm)

private def passiveProjSnd {q : ℕ} (k : Fin q) : PassiveCtrlSpace q →L[ℝ] ControlSpace :=
  let toPi := (ContinuousLinearMap.snd ℝ ControlSpace
      (PiLp 2 (fun _ : Fin q ↦ HarmonicBlock))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ControlSpace
      (PiLp 2 (fun _ : Fin q ↦ HarmonicBlock))).toContinuousLinearMap
  let toHarm := (ContinuousLinearMap.proj k).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q ↦ HarmonicBlock)).toContinuousLinearMap.comp
      toPi)
  (ContinuousLinearMap.snd ℝ ControlSpace ControlSpace).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ControlSpace ControlSpace).toContinuousLinearMap.comp
      toHarm)

private lemma passiveProj0_apply {q : ℕ} (z : PassiveCtrlSpace q) : passiveProj0 q z = z.fst := rfl
private lemma passiveProjFst_apply {q : ℕ} (k : Fin q) (z : PassiveCtrlSpace q) :
    passiveProjFst k z = (z.snd.ofLp k).fst := rfl
private lemma passiveProjSnd_apply {q : ℕ} (k : Fin q) (z : PassiveCtrlSpace q) :
    passiveProjSnd k z = (z.snd.ofLp k).snd := rfl

private lemma complexifyL2_finset_sum {E F ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (s : Finset ι) (f : ι → E →L[ℝ] F) :
    (∑ i ∈ s, f i).complexifyL2 = ∑ i ∈ s, (f i).complexifyL2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousLinearMap.complexifyL2_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ContinuousLinearMap.complexifyL2_add, ih, Finset.sum_insert hi]

private lemma complexifyL2_real_smul_apply {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r : ℝ) (T : E →L[ℝ] F) (z : ℂ₂[E]) :
    (r • T).complexifyL2 z = (r : ℂ) • T.complexifyL2 z := by
  rw [ContinuousLinearMap.complexifyL2_smul, smul_apply]
  exact (algebraMap_smul ℂ r (T.complexifyL2 z)).symm

/-- Complex-plane transfer-function evaluation `\eqref{minrea}` off the internal-model poles
`{0, ±iω_k}`: if `s z - (𝒢₁)_ℂ z = (𝒢₂)_ℂ e`, then `K_ℂ z - κ_ℂ e` equals
`-(c₂ + 1/s + ∑_k c₁² s / (s² + ω_k²)) e`. -/
theorem passiveController_transfer_of_complex {q : ℕ} (sched : FrequencySchedule q) (c₁ c₂ : ℝ)
    {s : ℂ} (hs0 : s ≠ 0) (hsk : ∀ k : Fin q, s ^ 2 + (sched.freq k : ℂ) ^ 2 ≠ 0)
    (z : ℂ₂[PassiveCtrlSpace q]) (e : ℂ₂[ControlSpace])
    (hz : s • z - (passiveG1 sched).complexifyL2 z = (passiveG2 q c₁).complexifyL2 e) :
    (passiveController sched c₁ c₂).gainOp.complexifyL2 z -
        (passiveController sched c₁ c₂).feedthroughOp.complexifyL2 e =
      -((c₂ : ℂ) + 1 / s +
        ∑ k : Fin q, (c₁ : ℂ) ^ 2 * s / (s ^ 2 + (sched.freq k : ℂ) ^ 2)) • e := by
  have hG1_0 : (passiveProj0 q).comp (passiveG1 sched) = 0 := by
    ext x; simp [passiveProj0_apply]
  have hG2_0 : (passiveProj0 q).comp (passiveG2 q c₁) = (-1 : ℝ) • ContinuousLinearMap.id ℝ _ := by
    ext x; simp [passiveProj0_apply]
  have h0_eq : s • ((passiveProj0 q).complexifyL2 z) = -e := by
    have h := congrArg (passiveProj0 q).complexifyL2 hz
    rw [map_sub, map_smul, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.complexifyL2_comp,
      ← ContinuousLinearMap.complexifyL2_comp, hG1_0, hG2_0,
      ContinuousLinearMap.complexifyL2_zero, zero_apply, sub_zero,
      complexifyL2_real_smul_apply, ContinuousLinearMap.complexifyL2_id,
      ContinuousLinearMap.id_apply] at h
    simpa using h
  have hz0 : (passiveProj0 q).complexifyL2 z = -(1 / s) • e := by
    apply smul_right_injective ℂ₂[ControlSpace] hs0
    dsimp only
    rw [h0_eq, neg_smul, smul_neg, smul_smul, mul_one_div_cancel hs0, one_smul]
  have hk_fst (k : Fin q) : (passiveProjFst k).complexifyL2 z =
      -((c₁ : ℂ) * s / (s ^ 2 + (sched.freq k : ℂ) ^ 2)) • e := by
    let ωk := sched.freq k
    have hG1_f : (passiveProjFst k).comp (passiveG1 sched) = ωk • passiveProjSnd k := by
      ext x; simp [ωk, passiveProjFst_apply, passiveProjSnd_apply]
    have hG1_s : (passiveProjSnd k).comp (passiveG1 sched) = (-ωk) • passiveProjFst k := by
      ext x; simp [ωk, passiveProjFst_apply, passiveProjSnd_apply]
    have hG2_f : (passiveProjFst k).comp (passiveG2 q c₁) =
        (-c₁) • ContinuousLinearMap.id ℝ _ := by
      ext x; simp [passiveProjFst_apply]
    have hG2_s : (passiveProjSnd k).comp (passiveG2 q c₁) = 0 := by
      ext x; simp [passiveProjSnd_apply]
    have hf := congrArg (passiveProjFst k).complexifyL2 hz
    have hs := congrArg (passiveProjSnd k).complexifyL2 hz
    rw [map_sub, map_smul, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.complexifyL2_comp, ← ContinuousLinearMap.complexifyL2_comp,
      hG1_f, hG2_f, complexifyL2_real_smul_apply, complexifyL2_real_smul_apply,
      ContinuousLinearMap.complexifyL2_id, ContinuousLinearMap.id_apply] at hf
    rw [map_sub, map_smul, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.complexifyL2_comp, ← ContinuousLinearMap.complexifyL2_comp,
      hG1_s, hG2_s, complexifyL2_real_smul_apply, ContinuousLinearMap.complexifyL2_zero,
      zero_apply] at hs
    have hv : s • ((passiveProjSnd k).complexifyL2 z) =
        (-(ωk : ℂ)) • ((passiveProjFst k).complexifyL2 z) := by
      rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at hs
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hs
    have hcomb : (s ^ 2 + (ωk : ℂ) ^ 2) • ((passiveProjFst k).complexifyL2 z) =
        (-((c₁ : ℂ) * s)) • e := by
      have h1s := congrArg (s • ·) hf
      rw [smul_sub, smul_comm s (ωk : ℂ), hv, smul_smul, smul_smul, smul_smul, mul_neg,
        Complex.ofReal_neg, mul_neg, neg_smul, neg_smul, sub_neg_eq_add, ← add_smul, ← sq, ← sq,
        mul_comm s (c₁ : ℂ), ← neg_smul] at h1s
      exact h1s
    apply smul_right_injective ℂ₂[ControlSpace] (hsk k)
    dsimp only
    rw [hcomb, smul_smul]
    congr 1; field_simp [hsk k]
  have hgain : (passiveController sched c₁ c₂).gainOp =
      passiveProj0 q + ∑ k : Fin q, c₁ • passiveProjFst k := by
    ext x
    simp only [passiveController_gainOp_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, passiveProj0_apply, passiveProjFst_apply]
  have hfeed : (passiveController sched c₁ c₂).feedthroughOp =
      c₂ • ContinuousLinearMap.id ℝ ControlSpace := by
    ext x; simp [passiveController_feedthroughOp_apply]
  rw [hgain, hfeed, ContinuousLinearMap.complexifyL2_add, complexifyL2_finset_sum,
    add_apply, FunLike.coe_sum, Finset.sum_apply, hz0, complexifyL2_real_smul_apply,
    ContinuousLinearMap.complexifyL2_id, ContinuousLinearMap.id_apply]
  have hsum : ∑ k : Fin q, (c₁ • passiveProjFst k).complexifyL2 z =
      -(∑ k : Fin q, (c₁ : ℂ) ^ 2 * s / (s ^ 2 + (sched.freq k : ℂ) ^ 2)) • e := by
    calc ∑ k : Fin q, (c₁ • passiveProjFst k).complexifyL2 z
        = ∑ k : Fin q, (c₁ : ℂ) • (passiveProjFst k).complexifyL2 z := by
          refine Finset.sum_congr rfl fun k _ ↦ complexifyL2_real_smul_apply c₁ _ z
      _ = ∑ k : Fin q, (-((c₁ : ℂ) ^ 2 * s / (s ^ 2 + (sched.freq k : ℂ) ^ 2))) • e := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hk_fst k, neg_smul, smul_neg, smul_smul, neg_smul]
          congr 2; ring
      _ = (∑ k : Fin q, -((c₁ : ℂ) ^ 2 * s / (s ^ 2 + (sched.freq k : ℂ) ^ 2))) • e := by
          rw [← Finset.sum_smul]
      _ = -(∑ k : Fin q, (c₁ : ℂ) ^ 2 * s / (s ^ 2 + (sched.freq k : ℂ) ^ 2)) • e := by
          rw [Finset.sum_neg_distrib, neg_smul]
  rw [hsum, neg_smul, neg_smul, neg_smul, add_smul, add_smul]
  abel

/-- Complex pole-pair decomposition `(√2)² s / (s² + ω_k²) = (s - iω_k)⁻¹ + (s + iω_k)⁻¹` off
`s = ±iω_k`. -/
theorem complex_pole_pair_eq_passive_term (s : ℂ) (ωk : ℝ) (hp : s - Complex.I * ωk ≠ 0)
    (hm : s + Complex.I * ωk ≠ 0) :
    (Real.sqrt 2 : ℂ) ^ 2 * s / (s ^ 2 + (ωk : ℂ) ^ 2) =
      1 / (s - Complex.I * ωk) + 1 / (s + Complex.I * ωk) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfac : s ^ 2 + (ωk : ℂ) ^ 2 = (s - Complex.I * ωk) * (s + Complex.I * ωk) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hden : s ^ 2 + (ωk : ℂ) ^ 2 ≠ 0 := hfac ▸ mul_ne_zero hp hm
  rw [hsq, hfac]
  field_simp [hp, hm]
  ring

/-- Complex-plane transfer realization `\eqref{minrea}` at `c₁ = √2` off `{0, ±iω_k}`:
if `s z - (𝒢₁)_ℂ z = (𝒢₂)_ℂ e`, then
`K_ℂ z - κ_ℂ e = (-c₂ I - s⁻¹ I - ∑_{k=1}^q ((s - iω_k)⁻¹ + (s + iω_k)⁻¹) I) e`. -/
theorem passiveController_transfer_minrea {q : ℕ} (sched : FrequencySchedule q) (c₂ : ℝ) {s : ℂ}
    (hs0 : s ≠ 0)
    (hsk : ∀ k : Fin q, s - Complex.I * sched.freq k ≠ 0 ∧ s + Complex.I * sched.freq k ≠ 0)
    (z : ℂ₂[PassiveCtrlSpace q]) (e : ℂ₂[ControlSpace])
    (hz : s • z - (passiveG1 sched).complexifyL2 z = (passiveG2 q (Real.sqrt 2)).complexifyL2 e) :
    (passiveController sched (Real.sqrt 2) c₂).gainOp.complexifyL2 z -
        (passiveController sched (Real.sqrt 2) c₂).feedthroughOp.complexifyL2 e =
      (-(c₂ : ℂ) - 1 / s -
        ∑ k : Fin q, (1 / (s - Complex.I * sched.freq k) +
          1 / (s + Complex.I * sched.freq k))) • e := by
  have hden : ∀ k : Fin q, s ^ 2 + (sched.freq k : ℂ) ^ 2 ≠ 0 := fun k ↦ by
    have hfac : s ^ 2 + (sched.freq k : ℂ) ^ 2 =
        (s - Complex.I * sched.freq k) * (s + Complex.I * sched.freq k) := by
      ring_nf; rw [Complex.I_sq]; ring
    exact hfac ▸ mul_ne_zero (hsk k).1 (hsk k).2
  rw [passiveController_transfer_of_complex sched (Real.sqrt 2) c₂ hs0 hden z e hz]
  congr 1
  have hsum : ∑ k : Fin q, (Real.sqrt 2 : ℂ) ^ 2 * s / (s ^ 2 + (sched.freq k : ℂ) ^ 2) =
      ∑ k : Fin q, (1 / (s - Complex.I * sched.freq k) + 1 / (s + Complex.I * sched.freq k)) :=
    Finset.sum_congr rfl fun k _ ↦
      complex_pole_pair_eq_passive_term s (sched.freq k) (hsk k).1 (hsk k).2
  rw [hsum]
  ring

/-! ### 2. Theorem 4.4: Observer-Based Internal-Model Controller for the Satellite Model -/

/-- The observer-based internal-model controller blocks all exosystem error frequencies `ω = 0` and
`ω = ±ω_k`, regardless of the choice of stabilizing gain `K₁`. -/
theorem observerController_blocksExosystemError {q : ℕ} (sched : FrequencySchedule q)
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (S_plant : StronglyContinuousSemigroup X) (B : ControlSpace →L[ℝ] X)
    (C : X →L[ℝ] ControlSpace) (K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace) :
    (observerController sched S_plant B C K₁).blocksExosystemError sched := by
  rw [FeedbackController.blocksExosystemError_iff]
  intro ω hω ζ eHat heq
  let ctrl := observerController sched S_plant B C K₁
  let z : ℂ₂[PassiveCtrlSpace q] := toLp 2 ⟨ζ.1.ofLp.re.fst, ζ.1.ofLp.im.fst⟩
  obtain ⟨hre_d, him_d⟩ := (LinearPMap.mem_complexifyL2_domain ctrl.semigroup.generator ζ.1).mp ζ.2
  have hre : -ω • z.ofLp.im - obsG1 sched z.ofLp.re = obsG2 q eHat.ofLp.re := by
    have h := congrArg (fun w : ℂ₂[ObserverStateSpace q X] ↦ w.ofLp.re.fst) heq
    simp only [WithLp.ofLp_sub, Complexification.sub_re, WithLp.sub_fst, WithLp.ofLp_smul,
      Complexification.smul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_smul, zero_sub, WithLp.neg_fst, WithLp.smul_fst, LinearPMap.complexifyL2_apply_re,
      observerController_generator_apply sched S_plant B C K₁ ⟨ζ.1.ofLp.re, hre_d⟩,
      WithLp.toLp_fst, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, observerController_inputOp] at h
    simpa [z, neg_smul] using h
  have him : ω • z.ofLp.re - obsG1 sched z.ofLp.im = obsG2 q eHat.ofLp.im := by
    have h := congrArg (fun w : ℂ₂[ObserverStateSpace q X] ↦ w.ofLp.im.fst) heq
    simp only [WithLp.ofLp_sub, Complexification.sub_im, WithLp.sub_fst, WithLp.ofLp_smul,
      Complexification.smul_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_smul, WithLp.smul_fst, LinearPMap.complexifyL2_apply_im,
      observerController_generator_apply sched S_plant B C K₁ ⟨ζ.1.ofLp.im, him_d⟩,
      WithLp.toLp_fst, ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_im, observerController_inputOp] at h
    simpa [z] using h
  rcases hω with rfl | hnz
  · exact ofLp_injective 2 (Complexification.ext
      (neg_eq_zero.mp (by simpa using (congrArg WithLp.fst hre).symm))
      (neg_eq_zero.mp (by simpa using (congrArg WithLp.fst him).symm)))
  · have ⟨j, hj_sq⟩ : ∃ j : Fin q, ω ^ 2 = (sched.freq j) ^ 2 := by
      rcases hnz with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> exact ⟨j, by ring⟩
    let ωj := sched.freq j
    have hstep (a b : PassiveCtrlSpace q) (e e' : ControlSpace) (s : ℝ) (hs : s ^ 2 = ωj ^ 2)
        (ha : s • a - obsG1 sched b = obsG2 q e)
        (hb : -s • b - obsG1 sched a = obsG2 q e') : e = 0 := by
      have h1 : s • (a.snd.ofLp j).fst - ωj • (b.snd.ofLp j).snd = e := by
        simpa [ωj] using congrArg (fun p : PassiveCtrlSpace q ↦ (p.snd.ofLp j).fst) ha
      have h2 : (-s) • (b.snd.ofLp j).snd + ωj • (a.snd.ofLp j).fst = 0 := by
        simpa [ωj, neg_smul, sub_neg_eq_add] using
          congrArg (fun p : PassiveCtrlSpace q ↦ (p.snd.ofLp j).snd) hb
      have hu : ωj • (a.snd.ofLp j).fst = s • (b.snd.ofLp j).snd :=
        eq_of_sub_eq_zero (by convert h2 using 1; simp [neg_smul]; abel)
      have hc := congrArg (ωj • ·) h1
      rw [smul_sub, smul_comm ωj s, hu, smul_smul, smul_smul, ← sub_smul, ← sq, ← sq, hs,
        sub_self, zero_smul] at hc
      exact (smul_eq_zero.mp hc.symm).resolve_left (sched.freq_ne_zero j)
    exact ofLp_injective 2 (Complexification.ext
      (hstep z.ofLp.im z.ofLp.re eHat.ofLp.re eHat.ofLp.im (-ω) (by linear_combination hj_sq)
        (by simpa [neg_smul] using hre) (by simpa [neg_smul] using him))
      (hstep z.ofLp.re z.ofLp.im eHat.ofLp.im eHat.ofLp.re ω hj_sq him
        (by simpa [neg_smul] using hre)))

/-- Abstract robust output regulation for the observer-based controller with arbitrary stabilizing
gain `K₁`. -/
theorem observerController_solvesRobustOutputRegulation {q : ℕ} (sched : FrequencySchedule q)
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {S_plant : StronglyContinuousSemigroup X} (hS : S_plant.IsUniformlyExponentiallyStable)
    (B : ControlSpace →L[ℝ] X) (B_d : DisturbanceSpace →L[ℝ] X) (C : X →L[ℝ] ControlSpace)
    {K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace}
    (hK₁ : (StronglyContinuousSemigroup.ofBounded
      (obsG1 sched + (observerB1 sched S_plant B C).comp K₁)).IsUniformlyExponentiallyStable) :
    SolvesRobustOutputRegulation sched S_plant B B_d C
      (observerController sched S_plant B C K₁) :=
  solvesRobustOutputRegulation_of_blocksExosystemError B_d
    (observerController_blocksExosystemError sched S_plant B C K₁)
    (observerController_closedLoop_exponentiallyStable sched hS B C hK₁)

/-- **Theorem 4.4**: for any gain `K₁` making `G₁ + B₁ K₁` Hurwitz, the
observer-based internal-model controller solves the Robust Output Regulation Problem for the coupled
flexible satellite model `(A, B, B_d, C)`. -/
theorem observerController_solvesRobustOutputRegulation_satellite (p : SatelliteConstants)
    (b_d1 : LeftIntervalLp) (b_d2 : RightIntervalLp) {q : ℕ} (sched : FrequencySchedule q)
    {K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace}
    (hK₁ : (StronglyContinuousSemigroup.ofBounded (obsG1 sched +
      (observerB1 sched (satelliteSemigroup p).toStronglyContinuousSemigroup
        (satelliteB p) (satelliteC p)).comp K₁)).IsUniformlyExponentiallyStable) :
    SolvesRobustOutputRegulation sched (satelliteSemigroup p).toStronglyContinuousSemigroup
      (satelliteB p) (satelliteBd p b_d1 b_d2) (satelliteC p)
      (observerController sched (satelliteSemigroup p).toStronglyContinuousSemigroup
        (satelliteB p) (satelliteC p) K₁) :=
  observerController_solvesRobustOutputRegulation sched
    (satelliteSemigroup_isUniformlyExponentiallyStable p) (satelliteB p)
    (satelliteBd p b_d1 b_d2) (satelliteC p) hK₁

/-- **Theorem 4.4 (constructive adjoint gain)**: choosing `K₁ = -B₁^*` solves the Robust Output
Regulation Problem for the coupled flexible satellite model `(A, B, B_d, C)`. -/
theorem observerController_solvesRobustOutputRegulation_satellite_adjoint (p : SatelliteConstants)
    (b_d1 : LeftIntervalLp) (b_d2 : RightIntervalLp) {q : ℕ} (sched : FrequencySchedule q) :
    SolvesRobustOutputRegulation sched (satelliteSemigroup p).toStronglyContinuousSemigroup
      (satelliteB p) (satelliteBd p b_d1 b_d2) (satelliteC p)
      (observerController sched (satelliteSemigroup p).toStronglyContinuousSemigroup
        (satelliteB p) (satelliteC p)
        (-(observerB1 sched (satelliteSemigroup p).toStronglyContinuousSemigroup
          (satelliteB p) (satelliteC p)).adjoint)) :=
  observerController_solvesRobustOutputRegulation_satellite p b_d1 b_d2 sched
    (isUniformlyExponentiallyStable_obsG1_sub_observerB1_adjoint sched
      (satelliteSemigroup_isUniformlyExponentiallyStable p) (satelliteB p) (satelliteC p)
      (satelliteSemigroup_transferCLM_bijective p))

/-- **Existence of a stabilizing gain `K₁` for the satellite model**: there exists `K₁` making
`G₁ + B₁ K₁` Hurwitz and solving the Robust Output Regulation Problem for `(A, B, B_d, C)`. -/
theorem exists_hurwitz_gain_satellite (p : SatelliteConstants) (b_d1 : LeftIntervalLp)
    (b_d2 : RightIntervalLp) {q : ℕ} (sched : FrequencySchedule q) :
    ∃ K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace,
      (StronglyContinuousSemigroup.ofBounded (obsG1 sched +
        (observerB1 sched (satelliteSemigroup p).toStronglyContinuousSemigroup
          (satelliteB p) (satelliteC p)).comp K₁)).IsUniformlyExponentiallyStable ∧
      SolvesRobustOutputRegulation sched (satelliteSemigroup p).toStronglyContinuousSemigroup
        (satelliteB p) (satelliteBd p b_d1 b_d2) (satelliteC p)
        (observerController sched (satelliteSemigroup p).toStronglyContinuousSemigroup
          (satelliteB p) (satelliteC p) K₁) := by
  obtain ⟨K₁, hK₁⟩ := exists_hurwitz_gain_observerB1 sched
    (satelliteSemigroup_isUniformlyExponentiallyStable p) (satelliteB p) (satelliteC p)
    (satelliteSemigroup_transferCLM_bijective p)
  exact ⟨K₁, hK₁, observerController_solvesRobustOutputRegulation_satellite p b_d1 b_d2 sched hK₁⟩

/-! ### 3. Section 4.2: Closed-Loop Stability Margin and Bounded Perturbation Robustness -/

/-- **Section 4.2 (passive controller stability margin)**: for `c₁, c₂ > 0`, the closed-loop
semigroup `T_e(t)` admits a margin `α₁ > 0` and constant `M_e ≥ 1` such that every perturbation
`Δ ∈ ℒ(X_e)` with `‖Δ‖ < α₁ / M_e` preserves exponential stability with margin
`α₁ - M_e ‖Δ‖`. -/
theorem satellite_passiveController_perturbation_margin (p : SatelliteConstants) {q : ℕ}
    (sched : FrequencySchedule q) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    let S_e := closedLoopSemigroup (satelliteSemigroup p).toStronglyContinuousSemigroup
      (satelliteB p) (satelliteC p) (passiveController sched c₁ c₂)
    ∃ α₁ > 0, ∃ M_e : ℝ, 1 ≤ M_e ∧ S_e.HasGrowthBound (-α₁) M_e ∧
      ∀ Δ : ExtendedSpace (SatelliteSpace p) (PassiveCtrlSpace q) →L[ℝ]
        ExtendedSpace (SatelliteSpace p) (PassiveCtrlSpace q), ‖Δ‖ < α₁ / M_e →
        ∃! T_tilde : StronglyContinuousSemigroup
          (ExtendedSpace (SatelliteSpace p) (PassiveCtrlSpace q)),
          T_tilde.generator = Δ.toLinearMap +ᵥ S_e.generator ∧
          T_tilde.HasGrowthBound (-(α₁ - M_e * ‖Δ‖)) M_e ∧
          T_tilde.IsUniformlyExponentiallyStable := by
  intro S_e
  obtain ⟨α₁, hα₁, M_e, hb⟩ :=
    (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S_e).mp
      (passiveController_closedLoop_exponentiallyStable_satellite p sched hc₁ hc₂)
  exact ⟨α₁, hα₁, M_e, hb.one_le, hb, fun Δ hΔ ↦
    perturbed_semigroup_hasGrowthBound_and_stable S_e hb Δ hΔ⟩

/-- **Section 4.2 (observer-based controller stability margin)**: for any Hurwitz gain `K₁`, the
closed-loop semigroup `T_e(t)` admits a margin `α₁ > 0` and constant `M_e ≥ 1` such that every
perturbation `Δ ∈ ℒ(X_e)` with `‖Δ‖ < α₁ / M_e` preserves exponential stability with margin
`α₁ - M_e ‖Δ‖`. -/
theorem satellite_observerController_perturbation_margin (p : SatelliteConstants) {q : ℕ}
    (sched : FrequencySchedule q) {K₁ : PassiveCtrlSpace q →L[ℝ] ControlSpace}
    (hK₁ : (StronglyContinuousSemigroup.ofBounded (obsG1 sched +
      (observerB1 sched (satelliteSemigroup p).toStronglyContinuousSemigroup
        (satelliteB p) (satelliteC p)).comp K₁)).IsUniformlyExponentiallyStable) :
    let S_e := closedLoopSemigroup (satelliteSemigroup p).toStronglyContinuousSemigroup
      (satelliteB p) (satelliteC p)
      (observerController sched (satelliteSemigroup p).toStronglyContinuousSemigroup
        (satelliteB p) (satelliteC p) K₁)
    ∃ α₁ > 0, ∃ M_e : ℝ, 1 ≤ M_e ∧ S_e.HasGrowthBound (-α₁) M_e ∧
      ∀ Δ : ExtendedSpace (SatelliteSpace p)
        (ObserverStateSpace q (SatelliteSpace p)) →L[ℝ]
        ExtendedSpace (SatelliteSpace p) (ObserverStateSpace q (SatelliteSpace p)),
        ‖Δ‖ < α₁ / M_e →
        ∃! T_tilde : StronglyContinuousSemigroup
          (ExtendedSpace (SatelliteSpace p) (ObserverStateSpace q (SatelliteSpace p))),
          T_tilde.generator = Δ.toLinearMap +ᵥ S_e.generator ∧
          T_tilde.HasGrowthBound (-(α₁ - M_e * ‖Δ‖)) M_e ∧
          T_tilde.IsUniformlyExponentiallyStable := by
  intro S_e
  obtain ⟨α₁, hα₁, M_e, hb⟩ :=
    (StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff S_e).mp
      (observerController_closedLoop_exponentiallyStable sched
        (satelliteSemigroup_isUniformlyExponentiallyStable p) (satelliteB p) (satelliteC p) hK₁)
  exact ⟨α₁, hα₁, M_e, hb.one_le, hb, fun Δ hΔ ↦
    perturbed_semigroup_hasGrowthBound_and_stable S_e hb Δ hΔ⟩

/-! ### 4. Section 4.3: Concrete Simulation Initial State and Joint Non-Vacuity -/

private lemma preimage_neg_Ioo_ctrl (a b : ℝ) :
    (fun ξ : ℝ ↦ -ξ) ⁻¹' Ioo a b = Ioo (-b) (-a) := by
  ext ξ; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith

private lemma measurePreserving_neg_lr_ctrl : MeasurePreserving (fun ξ : ℝ ↦ -ξ)
    (volume.restrict (Ioo (-1 : ℝ) 0)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs,
    show Ioo (-1 : ℝ) 0 = (fun ξ : ℝ ↦ -ξ) ⁻¹' Ioo 0 1 by rw [preimage_neg_Ioo_ctrl]; simp,
    ← preimage_inter,
    show (fun ξ : ℝ ↦ -ξ) ⁻¹' (s ∩ Ioo 0 1) = ((-1 : ℝ) * ·) ⁻¹' (s ∩ Ioo 0 1) by ext; simp,
    Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
  simp

private lemma simRightCurv_contDiff : ContDiff ℝ 2 (fun ξ : ℝ ↦ 4 * (1 - ξ) ^ 2) :=
  contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)

/-- Right-panel initial bending curvature `w_r''(·, 0) = 4 (1 - ξ)²` in `RightH2` (`H²(0, 1)`). -/
def simRightCurvH2 : RightH2 := rightH2OfContDiffOn simRightCurv_contDiff.contDiffOn

/-- Right-panel initial state `(0, 4 (1 - ξ)²)` in `RightBeamSpace simSatelliteConstants`. -/
def simRightInitialState : RightBeamSpace simSatelliteConstants :=
  ⟨0, Wkp.value 2 simRightCurvH2⟩

/-- Left-panel initial state `(0, 4 (1 + ξ)²)` in `LeftBeamSpace simSatelliteConstants`. -/
def simLeftInitialState : LeftBeamSpace simSatelliteConstants :=
  beamReflectionEquiv simSatelliteConstants simRightInitialState

/-- Concrete Section 4.3 satellite initial state `x₀ = [0, 4(1+ξ)², 0, 4(1-ξ)², 0, 0]ᵀ`. -/
def simInitialState : SatelliteSpace simSatelliteConstants :=
  toLp 2 (toLp 2 (simLeftInitialState, simRightInitialState),
    (0 : RigidBodySpace simSatelliteConstants))

/-- Almost-everywhere evaluation `(simInitialState).fst.snd.curv = 4 (1 - ξ)²` on `(0, 1)`. -/
theorem simRightInitialState_curv_ae :
    (simRightInitialState.curv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun ξ ↦ 4 * (1 - ξ) ^ 2 :=
  value_rightH2OfContDiffOn_ae simRightCurv_contDiff.contDiffOn

/-- Almost-everywhere evaluation `(simInitialState).fst.fst.curv = 4 (1 + ξ)²` on `(-1, 0)`. -/
theorem simLeftInitialState_curv_ae :
    (simLeftInitialState.curv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)]
      fun ξ ↦ 4 * (1 + ξ) ^ 2 := by
  have hcomp := MeasureTheory.QuasiMeasurePreserving.ae_eq_comp
    measurePreserving_neg_lr_ctrl.quasiMeasurePreserving simRightInitialState_curv_ae
  filter_upwards [coeFn_intervalReflectionEquiv simRightInitialState.curv, hcomp]
    with ξ h1 h2
  simp only [Function.comp_apply] at h2
  rw [simLeftInitialState, beamReflectionEquiv_curv, h1, h2]
  ring

/-- The concrete Section 4.3 initial state `simInitialState` belongs to `D(A)`. -/
theorem simInitialState_mem_domain :
    simInitialState ∈ (satelliteA simSatelliteConstants).domain := by
  have hval1 : valAt1 simRightCurvH2 = 0 := by
    rw [simRightCurvH2, valAt1_rightH2OfContDiffOn]; norm_num
  have hderiv1 : derivAt1 simRightCurvH2 = 0 := by
    rw [simRightCurvH2, derivAt1_rightH2OfContDiffOn simRightCurv_contDiff]
    have hd : HasDerivAt (fun ξ : ℝ ↦ 4 * (1 - ξ) ^ 2) (-8 * (1 - (1 : ℝ))) 1 := by
      have h1 : HasDerivAt (fun ξ : ℝ ↦ (1 - ξ) ^ 2) (2 * (1 - (1 : ℝ)) ^ 1 * (-1)) 1 :=
        ((hasDerivAt_id' (1 : ℝ)).const_sub 1).pow 2
      exact (h1.const_mul 4).congr_deriv (by ring)
    rw [hd.deriv]; norm_num
  have hxr_mem : simRightInitialState ∈ (rightSysOp simSatelliteConstants).domain := by
    rw [mem_rightSysOp_domain_iff, mem_rightSysDomain_iff]
    refine ⟨⟨0, by simp [simRightInitialState, ← Wkp.valueL_apply]⟩,
      ⟨simRightCurvH2, ?_, hval1, hderiv1⟩⟩
    rw [SatelliteConstants.EI_def, simSatelliteConstants_E, simSatelliteConstants_I, mul_one,
      one_smul]
    rfl
  have hxr_bdry : rightBdryOp simSatelliteConstants
      ⟨simRightInitialState, rightSysOp_domain_le_rightBdryOp _ hxr_mem⟩ = 0 := by
    have hm0 : rightMomH2 ⟨simRightInitialState, (mem_rightSysOp_domain_iff _).mp hxr_mem⟩ = 0 :=
      rightMomH2_eq_of_value (by simp [simRightInitialState, ← Wkp.valueL_apply])
    rw [rightBdryOp_apply, hm0, map_zero, map_zero]
    apply ofLp_injective 2; ext i; fin_cases i <;> simp
  have hxl_mem : simLeftInitialState ∈ (leftSysOp simSatelliteConstants).domain :=
    (mem_leftSysOp_domain_iff _).mpr
      ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr ((mem_rightSysOp_domain_iff _).mp hxr_mem))
  have hxl_bdry : leftBdryOp simSatelliteConstants
      ⟨simLeftInitialState, leftSysOp_domain_le_leftBdryOp _ hxl_mem⟩ = 0 := by
    change leftBdryOp simSatelliteConstants ⟨beamReflectionEquiv simSatelliteConstants
      simRightInitialState, _⟩ = 0
    rw [leftBdryOp_apply_refl ⟨simRightInitialState, hxr_mem⟩, hxr_bdry, map_zero]
  have hxb_mem : simInitialState.fst ∈ (beamSysOp simSatelliteConstants).domain :=
    (mem_beamSysOp_domain_iff _).mpr
      ((mem_beamSysDomain_iff _).mpr ⟨hxl_mem, hxr_mem, hxl_bdry.trans hxr_bdry.symm⟩)
  refine (mem_satelliteA_domain_iff _).mpr ⟨hxb_mem, ?_⟩
  rw [beamBdryOp_eq_right]
  have hsub : (⟨simInitialState.fst.snd, rightSysOp_domain_le_rightBdryOp simSatelliteConstants
      (beamSysDomain_right_mem ((mem_beamBdryOp_domain_iff _).mp
        (beamSysOp_domain_le_beamBdryOp simSatelliteConstants hxb_mem)))⟩ :
      (rightBdryOp simSatelliteConstants).domain) =
      ⟨simRightInitialState, rightSysOp_domain_le_rightBdryOp _ hxr_mem⟩ := rfl
  rw [hsub, hxr_bdry]
  change (0 : ControlSpace) = rigidBodyC simSatelliteConstants 0
  rw [map_zero]

/-- The concrete Section 4.3 initial state `simInitialState` is non-zero. -/
theorem simInitialState_ne_zero : simInitialState ≠ 0 := by
  intro h
  have hcurv : Wkp.value 2 simRightCurvH2 = 0 := by
    have hc := congrArg (fun x : SatelliteSpace simSatelliteConstants ↦ x.fst.snd.curv) h
    simpa [simInitialState, simRightInitialState] using hc
  have hzero : simRightCurvH2 = 0 :=
    rightH2_value_injective (hcurv.trans (by rw [← Wkp.valueL_apply, map_zero]))
  have hv0 : valAt0 simRightCurvH2 = 4 := by
    rw [simRightCurvH2, valAt0_rightH2OfContDiffOn]; norm_num
  rw [hzero, map_zero] at hv0
  norm_num at hv0

/-- **Joint non-vacuity (Section 4.3, passive controller)**: on the simulation parameters
`simSatelliteConstants`, `c₁ = 5 / 2`, `c₂ = 4`, schedule `simFrequencySchedule`, initial state
`(simInitialState, 0)`, disturbance `simDisturbanceSignal`, and reference `simReferenceSignal`,
the passive controller solves the robust output regulation problem and drives the tracking error to
zero exponentially. -/
theorem sim_passiveController_solves (b_d1 : LeftIntervalLp) (b_d2 : RightIntervalLp) :
    let S := (satelliteSemigroup simSatelliteConstants).toStronglyContinuousSemigroup
    let B := satelliteB simSatelliteConstants
    let B_d := satelliteBd simSatelliteConstants b_d1 b_d2
    let C := satelliteC simSatelliteConstants
    let ctrl := passiveController simFrequencySchedule (5 / 2) 4
    SolvesRobustOutputRegulation simFrequencySchedule S B B_d C ctrl ∧
      ∃ α₁ > 0, Tendsto (fun t : ℝ ↦ Real.exp (α₁ * t) *
        ‖closedLoopError S B B_d C ctrl (toLp 2 (simInitialState, 0))
          simDisturbanceSignal simReferenceSignal t‖) atTop (𝓝 0) := by
  intro S B B_d C ctrl
  have hsol : SolvesRobustOutputRegulation simFrequencySchedule S B B_d C ctrl :=
    passiveController_solvesRobustOutputRegulation_satellite simSatelliteConstants b_d1 b_d2
      simFrequencySchedule (by norm_num) (by norm_num)
  rw [solvesRobustOutputRegulation_iff] at hsol
  obtain ⟨α₁, hα₁, htrack⟩ := hsol.2.1
  exact ⟨(solvesRobustOutputRegulation_iff).mpr hsol, α₁, hα₁,
    htrack (toLp 2 (simInitialState, 0)) simDisturbanceSignal simReferenceSignal
      isDisturbanceSignal_simDisturbanceSignal isReferenceSignal_simReferenceSignal⟩

/-- **Joint non-vacuity (Section 4.3, observer-based controller)**: on the simulation parameters
`simSatelliteConstants`, schedule `simFrequencySchedule`, initial state `(simInitialState, 0)`,
disturbance `simDisturbanceSignal`, and reference `simReferenceSignal`, the observer-based
controller with constructive gain `K₁ = -B₁^*` solves the robust output regulation problem and
drives the tracking error to zero exponentially. -/
theorem sim_observerController_exists_solves (b_d1 : LeftIntervalLp) (b_d2 : RightIntervalLp) :
    let S := (satelliteSemigroup simSatelliteConstants).toStronglyContinuousSemigroup
    let B := satelliteB simSatelliteConstants
    let B_d := satelliteBd simSatelliteConstants b_d1 b_d2
    let C := satelliteC simSatelliteConstants
    ∃ K₁ : PassiveCtrlSpace 3 →L[ℝ] ControlSpace,
      let ctrl := observerController simFrequencySchedule S B C K₁
      SolvesRobustOutputRegulation simFrequencySchedule S B B_d C ctrl ∧
      ∃ α₁ > 0, Tendsto (fun t : ℝ ↦ Real.exp (α₁ * t) *
        ‖closedLoopError S B B_d C ctrl (toLp 2 (simInitialState, 0))
          simDisturbanceSignal simReferenceSignal t‖) atTop (𝓝 0) := by
  intro S B B_d C
  obtain ⟨K₁, _, hsol⟩ :=
    exists_hurwitz_gain_satellite simSatelliteConstants b_d1 b_d2 simFrequencySchedule
  rw [solvesRobustOutputRegulation_iff] at hsol
  obtain ⟨α₁, hα₁, htrack⟩ := hsol.2.1
  exact ⟨K₁, (solvesRobustOutputRegulation_iff).mpr hsol, α₁, hα₁,
    htrack (toLp 2 (simInitialState, 0)) simDisturbanceSignal simReferenceSignal
      isDisturbanceSignal_simDisturbanceSignal isReferenceSignal_simReferenceSignal⟩

end Papers.arxiv_2204_03292

end
