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

public import Papers.arxiv_2204_03292.BeamResolventBounds

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification

/-!
# Beam Resolvent Bounds and High-Frequency Sensitivity Invertibility

Formalizes Lemmas 3.6, 3.7, and 3.8 of Govindaraj, Humaloja, and Paunonen (`arXiv:2204.03292`)
under standard Lean axioms:
* Lemma 3.6: `‖R(iω, A_{b_{-1}}) B_b‖ ≤ C' √(|ω| + 1)`, strict
  positivity `\mathrm{Re} ⟪P_b(iω) u, u⟫ > 0` for `u ≠ 0`, and nonsingularity of
  `I + P_b(iω) P_c(iω)` for all `ω ≠ 0`.
* Lemma 3.7: `‖C_b R(iω, A_b)‖ ≤ C'' √(|ω| + 1)`.
* Lemma 3.8: uniform bounded invertibility of `I + P_b(iω) P_c(iω)` for
  sufficiently large `|ω| ≥ ω₀`.

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 3, Lemma 3.6 (, , ,
    lines 995–1078).
  - Section 3, Lemma 3.7 (, lines 1080–1113).
  - Section 3, Lemma 3.8 (, lines 1114–1352).

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter MeasureTheory OperatorSemigroup Set TauCeti TauCeti.Semigroups WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2204_03292

local notation "ℂ₂[" E "]" => WithLp 2 (Complexification E)

/-! ### 1. Rigid-Body Complex Transfer Operator and Lemma 3.6 -/

/-- Unbounded `LinearPMap` wrapper around `rigidBodyA p = 0` on `RigidBodySpace p`. -/
def rigidBodyOp (p : SatelliteConstants) : RigidBodySpace p →ₗ.[ℝ] RigidBodySpace p :=
  (rigidBodyA p).toLinearMap.toPMap ⊤

@[simp]
theorem mem_rigidBodyOp_domain (p : SatelliteConstants) (x : RigidBodySpace p) :
    x ∈ (rigidBodyOp p).domain := by
  change x ∈ (⊤ : Submodule ℝ (RigidBodySpace p)); trivial

theorem rigidBodyOp_apply_eq_zero (p : SatelliteConstants) (x : (rigidBodyOp p).domain) :
    rigidBodyOp p x = 0 := by
  change rigidBodyA p x.1 = 0; simp [rigidBodyA_apply]

/-- For every nonzero `ω : ℝ`, `iω` belongs to `ρ(A_c)` with `A_c = 0`. -/
theorem rigidBodyOp_imag_mem_resolventSet (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    ((ω : ℂ) * Complex.I) ∈ (rigidBodyOp p).complexifyL2.resolventSet := by
  have hiω : ((ω : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  let R : ℂ₂[RigidBodySpace p] →L[ℂ] ℂ₂[RigidBodySpace p] :=
    (1 / ((ω : ℂ) * Complex.I)) • ContinuousLinearMap.id ℂ _
  have hmem : ∀ y : ℂ₂[RigidBodySpace p], R y ∈ (rigidBodyOp p).complexifyL2.domain := fun y ↦ by
    rw [LinearPMap.mem_complexifyL2_domain]
    exact ⟨mem_rigidBodyOp_domain p _, mem_rigidBodyOp_domain p _⟩
  have hzero : ∀ z : (rigidBodyOp p).complexifyL2.domain,
      (rigidBodyOp p).complexifyL2 z = 0 := fun z ↦ by
    apply ofLp_injective 2; apply Complexification.ext
    · rw [LinearPMap.complexifyL2_apply_re, rigidBodyOp_apply_eq_zero]; simp
    · rw [LinearPMap.complexifyL2_apply_im, rigidBodyOp_apply_eq_zero]; simp
  have hiso : (rigidBodyOp p).complexifyL2.IsResolventAt ((ω : ℂ) * Complex.I) R :=
    { mem_domain := hmem
      smul_sub_apply := fun y ↦ by
        rw [hzero, sub_zero]
        change ((ω : ℂ) * Complex.I) • ((1 / ((ω : ℂ) * Complex.I)) • y) = y
        rw [smul_smul, mul_one_div_cancel hiω, one_smul]
      apply_smul_sub := fun x ↦ by
        rw [hzero, sub_zero]
        change (1 / ((ω : ℂ) * Complex.I)) • (((ω : ℂ) * Complex.I) • (x : ℂ₂[RigidBodySpace p])) =
          (x : ℂ₂[RigidBodySpace p])
        rw [smul_smul, one_div_mul_cancel hiω, one_smul] }
  exact hiso.mem_resolventSet

theorem rigidBodyOp_resolvent_imag (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    (rigidBodyOp p).complexifyL2.resolvent ((ω : ℂ) * Complex.I) =
      (1 / ((ω : ℂ) * Complex.I)) • ContinuousLinearMap.id ℂ ℂ₂[RigidBodySpace p] := by
  have hiω : ((ω : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  let R : ℂ₂[RigidBodySpace p] →L[ℂ] ℂ₂[RigidBodySpace p] :=
    (1 / ((ω : ℂ) * Complex.I)) • ContinuousLinearMap.id ℂ _
  have hmem : ∀ y : ℂ₂[RigidBodySpace p], R y ∈ (rigidBodyOp p).complexifyL2.domain := fun y ↦ by
    rw [LinearPMap.mem_complexifyL2_domain]
    exact ⟨mem_rigidBodyOp_domain p _, mem_rigidBodyOp_domain p _⟩
  have hzero : ∀ z : (rigidBodyOp p).complexifyL2.domain,
      (rigidBodyOp p).complexifyL2 z = 0 := fun z ↦ by
    apply ofLp_injective 2; apply Complexification.ext
    · rw [LinearPMap.complexifyL2_apply_re, rigidBodyOp_apply_eq_zero]; simp
    · rw [LinearPMap.complexifyL2_apply_im, rigidBodyOp_apply_eq_zero]; simp
  exact LinearPMap.resolvent_eq_of_isResolventAt
    { mem_domain := hmem
      smul_sub_apply := fun y ↦ by
        rw [hzero, sub_zero]
        change ((ω : ℂ) * Complex.I) • ((1 / ((ω : ℂ) * Complex.I)) • y) = y
        rw [smul_smul, mul_one_div_cancel hiω, one_smul]
      apply_smul_sub := fun x ↦ by
        rw [hzero, sub_zero]
        change (1 / ((ω : ℂ) * Complex.I)) • (((ω : ℂ) * Complex.I) • (x : ℂ₂[RigidBodySpace p])) =
          (x : ℂ₂[RigidBodySpace p])
        rw [smul_smul, one_div_mul_cancel hiω, one_smul] }

/-- Complexified center rigid-body transfer operator `P_c(iω) = C_c R(iω, A_c) B_c` on
`ℂ₂[ControlSpace]`. -/
def rigidBodyComplexTransferCLM (p : SatelliteConstants) (ω : ℝ) :
    ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace] :=
  (rigidBodyC p).complexifyL2.comp
    (((rigidBodyOp p).complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp
      (rigidBodyB p).complexifyL2)

theorem rigidBodyComplexTransferCLM_eq (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0)
    (u : ComplexControlSpace) :
    complexControlEquiv (rigidBodyComplexTransferCLM p ω (complexControlEquiv.symm u)) =
      rigidBodyTransferCLM p ω u := by
  rw [rigidBodyComplexTransferCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    rigidBodyOp_resolvent_imag p hω, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  have hc : (1 / ((ω : ℂ) * Complex.I)) = ((-ω⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [one_div, mul_inv_rev, Complex.inv_I, Complex.ofReal_neg, Complex.ofReal_inv]; ring
  have hm : (1 / (p.m : ℂ)) = ((p.m⁻¹ : ℝ) : ℂ) := by rw [one_div, Complex.ofReal_inv]
  have hIm : (1 / (p.inertia : ℂ)) = ((p.inertia⁻¹ : ℝ) : ℂ) := by
    rw [one_div, Complex.ofReal_inv]
  apply ofLp_injective 2; ext i; fin_cases i
  · change (complexControlEquiv (((1 / ((ω : ℂ) * Complex.I)) •
        (rigidBodyC p).complexifyL2 ((rigidBodyB p).complexifyL2
          (complexControlEquiv.symm u))))).ofLp 0 = (rigidBodyTransferCLM p ω u).ofLp 0
    simp only [complexControlEquiv_apply_zero, rigidBodyTransferCLM_zero, hc, hm,
      WithLp.ofLp_smul, Complexification.smul_re, Complexification.smul_im,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im, complexControlEquiv_symm_re,
      complexControlEquiv_symm_im]
    apply Complex.ext
    · simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        rigidBodyC_zero, rigidBodyB_linVel, mkControl_zero, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        mul_one, zero_mul, add_zero, zero_add]
      ring
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        rigidBodyC_zero, rigidBodyB_linVel, mkControl_zero, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        mul_one, zero_mul, add_zero, zero_add]
      ring
  · change (complexControlEquiv (((1 / ((ω : ℂ) * Complex.I)) •
        (rigidBodyC p).complexifyL2 ((rigidBodyB p).complexifyL2
          (complexControlEquiv.symm u))))).ofLp 1 = (rigidBodyTransferCLM p ω u).ofLp 1
    simp only [complexControlEquiv_apply_one, rigidBodyTransferCLM_one, hc, hIm,
      WithLp.ofLp_smul, Complexification.smul_re, Complexification.smul_im,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im, complexControlEquiv_symm_re,
      complexControlEquiv_symm_im]
    apply Complex.ext
    · simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        rigidBodyC_one, rigidBodyB_angVel, mkControl_one, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        mul_one, zero_mul, add_zero, zero_add]
      ring
    · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        rigidBodyC_one, rigidBodyB_angVel, mkControl_one, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        mul_one, zero_mul, add_zero, zero_add]
      ring

theorem rigidBodyComplexTransferCLM_bijective (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    Function.Bijective (rigidBodyComplexTransferCLM p ω) := by
  have heq : (rigidBodyComplexTransferCLM p ω : ℂ₂[ControlSpace] → ℂ₂[ControlSpace]) =
      complexControlEquiv.symm ∘ rigidBodyTransferCLM p ω ∘ complexControlEquiv := by
    ext u
    have h := congrArg complexControlEquiv.symm
      (rigidBodyComplexTransferCLM_eq p hω (complexControlEquiv u))
    simpa [complexControlEquiv.symm_apply_apply] using h
  rw [heq]
  exact complexControlEquiv.symm.bijective.comp
    ((rigidBodyTransferCLM_bijective p hω).comp complexControlEquiv.bijective)

theorem rigidBodyComplexTransferCLM_re_inner_zero (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0)
    (u : ℂ₂[ControlSpace]) :
    (⟪u, rigidBodyComplexTransferCLM p ω u⟫_ℂ).re = 0 := by
  have h := rigidBodyTransferCLM_re_inner_zero p ω (complexControlEquiv u)
  rw [← complexControlEquiv.inner_map_map u (rigidBodyComplexTransferCLM p ω u)]
  have h1 : complexControlEquiv (rigidBodyComplexTransferCLM p ω u) =
      rigidBodyTransferCLM p ω (complexControlEquiv u) := by
    simpa [complexControlEquiv.symm_apply_apply] using
      rigidBodyComplexTransferCLM_eq p hω (complexControlEquiv u)
  rwa [h1]

private lemma beamBCS_boundarySolution_re_im_mem (p : SatelliteConstants) (ω : ℝ)
    (u : ℂ₂[ControlSpace]) :
    let z := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
    z.ofLp.re ∈ (beamSysOp p).domain ∧ z.ofLp.im ∈ (beamSysOp p).domain := by
  have hz := (beamBCS p).boundarySolutionCLM_mem_domain (imag_mem_beamBCS p ω) u
  exact ⟨(beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hz).1,
    (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hz).2⟩

private lemma beamBCS_boundary_re_im_eq (p : SatelliteConstants) (ω : ℝ) (u : ℂ₂[ControlSpace]) :
    let z := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
    let hz_re : z.ofLp.re ∈ (beamSysOp p).domain :=
      (beamBCS_boundarySolution_re_im_mem p ω u).1
    let hz_im : z.ofLp.im ∈ (beamSysOp p).domain :=
      (beamBCS_boundarySolution_re_im_mem p ω u).2
    beamSysOp p ⟨z.ofLp.re, hz_re⟩ = (-ω) • z.ofLp.im ∧
      beamSysOp p ⟨z.ofLp.im, hz_im⟩ = ω • z.ofLp.re ∧
      beamBdryOp p ⟨z.ofLp.re, beamSysOp_domain_le_beamBdryOp p hz_re⟩ = u.ofLp.re ∧
      beamBdryOp p ⟨z.ofLp.im, beamSysOp_domain_le_beamBdryOp p hz_im⟩ = u.ofLp.im ∧
      beamObsOp p ⟨z.ofLp.re, hz_re⟩ =
        ((beamBCS p).transferCLM (imag_mem_beamBCS p ω) u).ofLp.re ∧
      beamObsOp p ⟨z.ofLp.im, hz_im⟩ =
        ((beamBCS p).transferCLM (imag_mem_beamBCS p ω) u).ofLp.im := by
  intro z hz_re hz_im
  have hsys := (beamBCS p).sysOp_boundarySolutionCLM (imag_mem_beamBCS p ω) u
  have hbdry := (beamBCS p).bdryOp_boundarySolutionCLM (imag_mem_beamBCS p ω) u
  have hsys_re := congrArg (fun w ↦ w.ofLp.re) hsys
  have hsys_im := congrArg (fun w ↦ w.ofLp.im) hsys
  rw [LinearPMap.complexifyL2_apply_re, beamBCS_sysOp_apply, WithLp.ofLp_smul,
    Complexification.smul_re] at hsys_re
  rw [LinearPMap.complexifyL2_apply_im, beamBCS_sysOp_apply, WithLp.ofLp_smul,
    Complexification.smul_im] at hsys_im
  have hbd_re := congrArg (fun w ↦ w.ofLp.re) hbdry
  have hbd_im := congrArg (fun w ↦ w.ofLp.im) hbdry
  rw [LinearPMap.complexifyL2_apply_re, beamBCS_bdryOp_apply] at hbd_re
  rw [LinearPMap.complexifyL2_apply_im, beamBCS_bdryOp_apply] at hbd_im
  refine ⟨?_, ?_, hbd_re, hbd_im, ?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, zero_smul, Complex.mul_im, add_zero, zero_sub,
      ← neg_smul] at hsys_re
    exact hsys_re
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, zero_smul, Complex.mul_im, add_zero] at hsys_im
    exact hsys_im
  · rw [BoundaryControlNode.transferCLM_apply, BoundaryControlNode.transferLinearMap_apply_re,
      beamBCS_obsOp_apply]
  · rw [BoundaryControlNode.transferCLM_apply, BoundaryControlNode.transferLinearMap_apply_im,
      beamBCS_obsOp_apply]

/-- Exact real-part power balance `\mathrm{Re} ⟪P_b(iω) u, u⟫ = (γ/(ρa)²) (‖f‖²)` on the beam
boundary solution `z = D_b(iω) u`. -/
theorem beamBCS_re_inner_transfer_eq (p : SatelliteConstants) (ω : ℝ) (u : ℂ₂[ControlSpace]) :
    let z := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
    (⟪(beamBCS p).transferCLM (imag_mem_beamBCS p ω) u, u⟫_ℂ).re =
      p.γ * (‖(p.ρa)⁻¹ • z.ofLp.re.fst.mom‖ ^ 2 + ‖(p.ρa)⁻¹ • z.ofLp.re.snd.mom‖ ^ 2 +
        ‖(p.ρa)⁻¹ • z.ofLp.im.fst.mom‖ ^ 2 + ‖(p.ρa)⁻¹ • z.ofLp.im.snd.mom‖ ^ 2) := by
  intro z
  rcases beamBCS_boundarySolution_re_im_mem p ω u with ⟨hz_re, hz_im⟩
  rcases beamBCS_boundary_re_im_eq p ω u with ⟨hs_re, hs_im, hb_re, hb_im, ho_re, ho_im⟩
  have hp_re := beamSysOp_inner_eq p ⟨z.ofLp.re, hz_re⟩
  have hp_im := beamSysOp_inner_eq p ⟨z.ofLp.im, hz_im⟩
  rw [hs_re, hb_re, ho_re, inner_smul_right] at hp_re
  rw [hs_im, hb_im, ho_im, inner_smul_right] at hp_im
  dsimp only at hp_re hp_im
  rw [real_inner_comm ((beamBCS p).transferCLM (imag_mem_beamBCS p ω) u).ofLp.re u.ofLp.re]
    at hp_re
  rw [real_inner_comm ((beamBCS p).transferCLM (imag_mem_beamBCS p ω) u).ofLp.im u.ofLp.im]
    at hp_im
  rw [WithLp.complexification_re_inner, mul_add, mul_add, mul_add]
  have hcm : ⟪z.ofLp.im, z.ofLp.re⟫_ℝ = ⟪z.ofLp.re, z.ofLp.im⟫_ℝ := real_inner_comm _ _
  rw [hcm, neg_mul, mul_add] at hp_im
  rw [neg_mul, mul_add] at hp_re
  linarith only [hp_re, hp_im]

/-- **Lemma 3.6 (, passivity strictness)**: `\mathrm{Re} ⟪P_b(iω) u, u⟫ > 0`
for all `ω : ℝ` and `u ≠ 0`. -/
theorem beamBCS_re_inner_transfer_pos (p : SatelliteConstants) (ω : ℝ) {u : ℂ₂[ControlSpace]}
    (hu : u ≠ 0) :
    0 < (⟪(beamBCS p).transferCLM (imag_mem_beamBCS p ω) u, u⟫_ℂ).re := by
  set z := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
  have heq := beamBCS_re_inner_transfer_eq p ω u
  by_contra hle
  push Not at hle
  rw [heq] at hle
  have hγ := p.γ_pos
  have hm_re : ‖(p.ρa)⁻¹ • z.ofLp.re.snd.mom‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(p.ρa)⁻¹ • z.ofLp.re.fst.mom‖,
      sq_nonneg ‖(p.ρa)⁻¹ • z.ofLp.re.snd.mom‖,
      sq_nonneg ‖(p.ρa)⁻¹ • z.ofLp.im.fst.mom‖,
      sq_nonneg ‖(p.ρa)⁻¹ • z.ofLp.im.snd.mom‖]
  have hm_im : ‖(p.ρa)⁻¹ • z.ofLp.im.snd.mom‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖(p.ρa)⁻¹ • z.ofLp.re.fst.mom‖,
      sq_nonneg ‖(p.ρa)⁻¹ • z.ofLp.re.snd.mom‖,
      sq_nonneg ‖(p.ρa)⁻¹ • z.ofLp.im.fst.mom‖,
      sq_nonneg ‖(p.ρa)⁻¹ • z.ofLp.im.snd.mom‖]
  have hmom_re : z.ofLp.re.snd.mom = 0 := by
    have hs := congrArg (p.ρa • ·) (norm_eq_zero.mp (sq_eq_zero_iff.mp hm_re))
    rwa [smul_smul, mul_inv_cancel₀ p.ρa_ne_zero, one_smul, smul_zero] at hs
  have hmom_im : z.ofLp.im.snd.mom = 0 := by
    have hs := congrArg (p.ρa • ·) (norm_eq_zero.mp (sq_eq_zero_iff.mp hm_im))
    rwa [smul_smul, mul_inv_cancel₀ p.ρa_ne_zero, one_smul, smul_zero] at hs
  rcases beamBCS_boundarySolution_re_im_mem p ω u with ⟨hz_re, hz_im⟩
  have hzr_re : z.ofLp.re.snd ∈ (rightSysOp p).domain :=
    beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp hz_re)
  have hzr_im : z.ofLp.im.snd ∈ (rightSysOp p).domain :=
    beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp hz_im)
  have hw1_re : rightMomH2 ⟨z.ofLp.re.snd, (mem_rightSysOp_domain_iff _).mp hzr_re⟩ = 0 :=
    rightMomH2_eq_of_value (by rw [hmom_re, smul_zero, ← Wkp.valueL_apply, map_zero])
  have hw1_im : rightMomH2 ⟨z.ofLp.im.snd, (mem_rightSysOp_domain_iff _).mp hzr_im⟩ = 0 :=
    rightMomH2_eq_of_value (by rw [hmom_im, smul_zero, ← Wkp.valueL_apply, map_zero])
  rcases beamBCS_boundary_re_im_eq p ω u with ⟨_, _, hb_re, hb_im, _, _⟩
  have hu_re : u.ofLp.re = 0 := by
    rw [← hb_re, beamBdryOp_eq_right, rightBdryOp_apply, hw1_re, map_zero, map_zero]
    apply ofLp_injective 2; ext i; fin_cases i <;> simp
  have hu_im : u.ofLp.im = 0 := by
    rw [← hb_im, beamBdryOp_eq_right, rightBdryOp_apply, hw1_im, map_zero, map_zero]
    apply ofLp_injective 2; ext i; fin_cases i <;> simp
  exact hu (ofLp_injective 2 (Complexification.ext hu_re hu_im))

private def rightSkewForm (p : SatelliteConstants) (a b : (rightSysOp p).domain) : ℝ :=
  (p.ρa)⁻¹ * ⟪a.1.mom, (rightSysOp p b).mom⟫_ℝ - p.EI * ⟪a.1.curv, (rightSysOp p b).curv⟫_ℝ

private lemma rightSkewForm_sub (p : SatelliteConstants) (a b : (rightSysOp p).domain) :
    rightSkewForm p a b - rightSkewForm p b a =
      ⟪rightObsOp p b, rightBdryOp p ⟨a.1, rightSysOp_domain_le_rightBdryOp p a.2⟩⟫_ℝ -
        ⟪rightObsOp p a, rightBdryOp p ⟨b.1, rightSysOp_domain_le_rightBdryOp p b.2⟩⟫_ℝ := by
  let a' : rightSysDomain p := ⟨a.1, (mem_rightSysOp_domain_iff a.1).mp a.2⟩
  let b' : rightSysDomain p := ⟨b.1, (mem_rightSysOp_domain_iff b.1).mp b.2⟩
  have hpart : ∀ (u v : (rightSysOp p).domain),
      rightSkewForm p u v =
        -p.γ * ⟪Wkp.value 2 (rightMomH2 ⟨u.1, (mem_rightSysOp_domain_iff _).mp u.2⟩),
            Wkp.value 2 (rightMomH2 ⟨v.1, (mem_rightSysOp_domain_iff _).mp v.2⟩)⟫_ℝ -
          ⟪Wkp.value 2 (rightMomH2 ⟨u.1, (mem_rightSysOp_domain_iff _).mp u.2⟩),
            secondDerivLp (rightCurvH2 ⟨v.1, (mem_rightSysOp_domain_iff _).mp v.2⟩)⟫_ℝ -
          ⟪Wkp.value 2 (rightCurvH2 ⟨u.1, (mem_rightSysOp_domain_iff _).mp u.2⟩),
            secondDerivLp (rightMomH2 ⟨v.1, (mem_rightSysOp_domain_iff _).mp v.2⟩)⟫_ℝ :=
    fun u v ↦ by
      let u' : rightSysDomain p := ⟨u.1, (mem_rightSysOp_domain_iff _).mp u.2⟩
      let v' : rightSysDomain p := ⟨v.1, (mem_rightSysOp_domain_iff _).mp v.2⟩
      have h1 : (p.ρa)⁻¹ * ⟪u.1.mom, (rightSysOp p v).mom⟫_ℝ =
          -p.γ * ⟪Wkp.value 2 (rightMomH2 u'), Wkp.value 2 (rightMomH2 v')⟫_ℝ -
            ⟪Wkp.value 2 (rightMomH2 u'), secondDerivLp (rightCurvH2 v')⟫_ℝ := by
        rw [rightSysOp_apply_mom, inner_sub_right, inner_smul_right, mul_sub]
        have ha : (p.ρa)⁻¹ * (-p.γ * ⟪u.1.mom, (p.ρa)⁻¹ • v.1.mom⟫_ℝ) =
            -p.γ * ⟪Wkp.value 2 (rightMomH2 u'), Wkp.value 2 (rightMomH2 v')⟫_ℝ := by
          rw [mul_left_comm, ← real_inner_smul_left, ← value_rightMomH2 u', ← value_rightMomH2 v']
        have hb : (p.ρa)⁻¹ * ⟪u.1.mom, secondDerivLp (rightCurvH2 v')⟫_ℝ =
            ⟪Wkp.value 2 (rightMomH2 u'), secondDerivLp (rightCurvH2 v')⟫_ℝ := by
          rw [← real_inner_smul_left, ← value_rightMomH2 u']
        rw [ha, hb]
      have h2 : p.EI * ⟪u.1.curv, (rightSysOp p v).curv⟫_ℝ =
          ⟪Wkp.value 2 (rightCurvH2 u'), secondDerivLp (rightMomH2 v')⟫_ℝ := by
        rw [rightSysOp_apply_curv, ← real_inner_smul_left, ← value_rightCurvH2 u']
      dsimp only [rightSkewForm]; rw [h1, h2]
  have hg1 := rightH2_green_secondDeriv (rightCurvH2 b') (rightMomH2 a')
  have hg2 := rightH2_green_secondDeriv (rightCurvH2 a') (rightMomH2 b')
  rw [valAt1_rightCurvH2 b', derivAt1_rightCurvH2 b', zero_mul, zero_mul, sub_zero, zero_sub]
    at hg1
  rw [valAt1_rightCurvH2 a', derivAt1_rightCurvH2 a', zero_mul, zero_mul, sub_zero, zero_sub]
    at hg2
  have hin1 : ⟪rightObsOp p b, rightBdryOp p ⟨a.1, rightSysOp_domain_le_rightBdryOp p a.2⟩⟫_ℝ =
      derivAt0 (rightCurvH2 b') * valAt0 (rightMomH2 a') -
        valAt0 (rightCurvH2 b') * derivAt0 (rightMomH2 a') := by
    rw [controlSpace_inner, rightObsOp_apply, rightBdryOp_apply, mkControl_zero, mkControl_one,
      mkControl_zero, mkControl_one]
    dsimp only [a', b']; ring
  have hin2 : ⟪rightObsOp p a, rightBdryOp p ⟨b.1, rightSysOp_domain_le_rightBdryOp p b.2⟩⟫_ℝ =
      derivAt0 (rightCurvH2 a') * valAt0 (rightMomH2 b') -
        valAt0 (rightCurvH2 a') * derivAt0 (rightMomH2 b') := by
    rw [controlSpace_inner, rightObsOp_apply, rightBdryOp_apply, mkControl_zero, mkControl_one,
      mkControl_zero, mkControl_one]
    dsimp only [a', b']; ring
  have hc0 : ⟪Wkp.value 2 (rightMomH2 b'), Wkp.value 2 (rightMomH2 a')⟫_ℝ =
      ⟪Wkp.value 2 (rightMomH2 a'), Wkp.value 2 (rightMomH2 b')⟫_ℝ := real_inner_comm _ _
  have hc1 : ⟪Wkp.value 2 (rightMomH2 a'), secondDerivLp (rightCurvH2 b')⟫_ℝ =
      ⟪secondDerivLp (rightCurvH2 b'), Wkp.value 2 (rightMomH2 a')⟫_ℝ := real_inner_comm _ _
  have hc2 : ⟪Wkp.value 2 (rightMomH2 b'), secondDerivLp (rightCurvH2 a')⟫_ℝ =
      ⟪secondDerivLp (rightCurvH2 a'), Wkp.value 2 (rightMomH2 b')⟫_ℝ := real_inner_comm _ _
  dsimp only [a', b'] at hg1 hg2 hin1 hin2 hc0 hc1 hc2
  rw [hpart a b, hpart b a, hc0, hc1, hc2]
  linarith only [hg1, hg2, hin1, hin2]

private def leftSkewForm (p : SatelliteConstants) (a b : (leftSysOp p).domain) : ℝ :=
  (p.ρa)⁻¹ * ⟪a.1.mom, (leftSysOp p b).mom⟫_ℝ - p.EI * ⟪a.1.curv, (leftSysOp p b).curv⟫_ℝ

private lemma leftSkewForm_sub (p : SatelliteConstants) (a b : (leftSysOp p).domain) :
    leftSkewForm p a b - leftSkewForm p b a =
      ⟪leftObsOp p b, leftBdryOp p ⟨a.1, leftSysOp_domain_le_leftBdryOp p a.2⟩⟫_ℝ -
        ⟪leftObsOp p a, leftBdryOp p ⟨b.1, leftSysOp_domain_le_leftBdryOp p b.2⟩⟫_ℝ := by
  have har_mem : (beamReflectionEquiv p).symm a.1 ∈ (rightSysOp p).domain :=
    (mem_rightSysOp_domain_iff _).mpr
      ((mem_leftSysDomain_iff_refl _).mp ((mem_leftSysOp_domain_iff _).mp a.2))
  have hbr_mem : (beamReflectionEquiv p).symm b.1 ∈ (rightSysOp p).domain :=
    (mem_rightSysOp_domain_iff _).mpr
      ((mem_leftSysDomain_iff_refl _).mp ((mem_leftSysOp_domain_iff _).mp b.2))
  let ar : (rightSysOp p).domain := ⟨(beamReflectionEquiv p).symm a.1, har_mem⟩
  let br : (rightSysOp p).domain := ⟨(beamReflectionEquiv p).symm b.1, hbr_mem⟩
  have ha_sub : (⟨beamReflectionEquiv p ar.1, (mem_leftSysOp_domain_iff _).mpr
      ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
        ((mem_rightSysOp_domain_iff _).mp ar.2))⟩ : (leftSysOp p).domain) = a :=
    Subtype.ext ((beamReflectionEquiv p).apply_symm_apply a.1)
  have hb_sub : (⟨beamReflectionEquiv p br.1, (mem_leftSysOp_domain_iff _).mpr
      ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
        ((mem_rightSysOp_domain_iff _).mp br.2))⟩ : (leftSysOp p).domain) = b :=
    Subtype.ext ((beamReflectionEquiv p).apply_symm_apply b.1)
  have hls : ∀ (u v : (leftSysOp p).domain) (ur vr : (rightSysOp p).domain),
      u.1 = beamReflectionEquiv p ur.1 →
      (⟨beamReflectionEquiv p vr.1, (mem_leftSysOp_domain_iff _).mpr
        ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
          ((mem_rightSysOp_domain_iff _).mp vr.2))⟩ : (leftSysOp p).domain) = v →
      leftSkewForm p u v = rightSkewForm p ur vr := fun u v ur vr hu hv ↦ by
    have hsys : leftSysOp p v = beamReflectionEquiv p (rightSysOp p vr) := by
      rw [← hv]; exact leftSysOp_apply_refl vr
    have hm : ⟪u.1.mom, (leftSysOp p v).mom⟫_ℝ = ⟪ur.1.mom, (rightSysOp p vr).mom⟫_ℝ := by
      rw [hu, hsys, beamReflectionEquiv_mom, beamReflectionEquiv_mom,
        intervalReflectionEquiv.inner_map_map]
    have hc : ⟪u.1.curv, (leftSysOp p v).curv⟫_ℝ = ⟪ur.1.curv, (rightSysOp p vr).curv⟫_ℝ := by
      rw [hu, hsys, beamReflectionEquiv_curv, beamReflectionEquiv_curv,
        intervalReflectionEquiv.inner_map_map]
    dsimp only [leftSkewForm, rightSkewForm]; rw [hm, hc]
  have hpar : ∀ x y : ControlSpace, ⟪paritySignCLM x, paritySignCLM y⟫_ℝ = ⟪x, y⟫_ℝ :=
    fun x y ↦ by
      rw [controlSpace_inner, controlSpace_inner, paritySignCLM_zero, paritySignCLM_one,
        paritySignCLM_zero, paritySignCLM_one]; ring
  have hob_a : leftObsOp p a = paritySignCLM (rightObsOp p ar) := by
    rw [← ha_sub]; exact leftObsOp_apply_refl ar
  have hob_b : leftObsOp p b = paritySignCLM (rightObsOp p br) := by
    rw [← hb_sub]; exact leftObsOp_apply_refl br
  have hbd_a : leftBdryOp p ⟨a.1, leftSysOp_domain_le_leftBdryOp p a.2⟩ =
      paritySignCLM (rightBdryOp p ⟨ar.1, rightSysOp_domain_le_rightBdryOp p ar.2⟩) := by
    have hsub : (⟨beamReflectionEquiv p ar.1, leftSysOp_domain_le_leftBdryOp p
        ((mem_leftSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
          ((mem_rightSysOp_domain_iff _).mp ar.2)))⟩ : (leftBdryOp p).domain) =
        ⟨a.1, leftSysOp_domain_le_leftBdryOp p a.2⟩ :=
      Subtype.ext ((beamReflectionEquiv p).apply_symm_apply a.1)
    rw [← hsub]; exact leftBdryOp_apply_refl ar
  have hbd_b : leftBdryOp p ⟨b.1, leftSysOp_domain_le_leftBdryOp p b.2⟩ =
      paritySignCLM (rightBdryOp p ⟨br.1, rightSysOp_domain_le_rightBdryOp p br.2⟩) := by
    have hsub : (⟨beamReflectionEquiv p br.1, leftSysOp_domain_le_leftBdryOp p
        ((mem_leftSysOp_domain_iff _).mpr ((beamReflectionEquiv_mem_leftSysDomain_iff _).mpr
          ((mem_rightSysOp_domain_iff _).mp br.2)))⟩ : (leftBdryOp p).domain) =
        ⟨b.1, leftSysOp_domain_le_leftBdryOp p b.2⟩ :=
      Subtype.ext ((beamReflectionEquiv p).apply_symm_apply b.1)
    rw [← hsub]; exact leftBdryOp_apply_refl br
  rw [hls a b ar br ((beamReflectionEquiv p).apply_symm_apply a.1).symm hb_sub,
    hls b a br ar ((beamReflectionEquiv p).apply_symm_apply b.1).symm ha_sub,
    rightSkewForm_sub, hob_a, hob_b, hbd_a, hbd_b, hpar, hpar]

private def beamSkewForm (p : SatelliteConstants) (a b : (beamSysOp p).domain) : ℝ :=
  let ha := (mem_beamSysOp_domain_iff a.1).mp a.2
  let hb := (mem_beamSysOp_domain_iff b.1).mp b.2
  leftSkewForm p ⟨a.1.fst, beamSysDomain_left_mem ha⟩ ⟨b.1.fst, beamSysDomain_left_mem hb⟩ +
    rightSkewForm p ⟨a.1.snd, beamSysDomain_right_mem ha⟩ ⟨b.1.snd, beamSysDomain_right_mem hb⟩

private lemma beamSkewForm_sub (p : SatelliteConstants) (a b : (beamSysOp p).domain) :
    beamSkewForm p a b - beamSkewForm p b a =
      ⟪beamObsOp p b, beamBdryOp p ⟨a.1, beamSysOp_domain_le_beamBdryOp p a.2⟩⟫_ℝ -
        ⟪beamObsOp p a, beamBdryOp p ⟨b.1, beamSysOp_domain_le_beamBdryOp p b.2⟩⟫_ℝ := by
  have hl := leftSkewForm_sub p
    ⟨a.1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp a.2)⟩
    ⟨b.1.fst, beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp b.2)⟩
  have hr := rightSkewForm_sub p
    ⟨a.1.snd, beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp a.2)⟩
    ⟨b.1.snd, beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp b.2)⟩
  have hbl_a : leftBdryOp p ⟨a.1.fst, leftSysOp_domain_le_leftBdryOp p
      (beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp a.2))⟩ =
      beamBdryOp p ⟨a.1, beamSysOp_domain_le_beamBdryOp p a.2⟩ :=
    (beamBdryOp_eq_left p ⟨a.1, beamSysOp_domain_le_beamBdryOp p a.2⟩).symm
  have hbl_b : leftBdryOp p ⟨b.1.fst, leftSysOp_domain_le_leftBdryOp p
      (beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp b.2))⟩ =
      beamBdryOp p ⟨b.1, beamSysOp_domain_le_beamBdryOp p b.2⟩ :=
    (beamBdryOp_eq_left p ⟨b.1, beamSysOp_domain_le_beamBdryOp p b.2⟩).symm
  have hbr_a : rightBdryOp p ⟨a.1.snd, rightSysOp_domain_le_rightBdryOp p
      (beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp a.2))⟩ =
      beamBdryOp p ⟨a.1, beamSysOp_domain_le_beamBdryOp p a.2⟩ :=
    (beamBdryOp_eq_right p ⟨a.1, beamSysOp_domain_le_beamBdryOp p a.2⟩).symm
  have hbr_b : rightBdryOp p ⟨b.1.snd, rightSysOp_domain_le_rightBdryOp p
      (beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp b.2))⟩ =
      beamBdryOp p ⟨b.1, beamSysOp_domain_le_beamBdryOp p b.2⟩ :=
    (beamBdryOp_eq_right p ⟨b.1, beamSysOp_domain_le_beamBdryOp p b.2⟩).symm
  dsimp only at hl hr
  rw [hbl_a, hbl_b] at hl
  rw [hbr_a, hbr_b] at hr
  rw [beamObsOp_apply p a, beamObsOp_apply p b, inner_add_left, inner_add_left]
  dsimp only [beamSkewForm]; linarith only [hl, hr]

private lemma beamBCS_skew_im_inner (p : SatelliteConstants) (ω : ℝ) (u : ℂ₂[ControlSpace]) :
    let z := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
    let M_mom := (p.ρa)⁻¹ * (‖z.ofLp.re.fst.mom‖ ^ 2 + ‖z.ofLp.re.snd.mom‖ ^ 2 +
      ‖z.ofLp.im.fst.mom‖ ^ 2 + ‖z.ofLp.im.snd.mom‖ ^ 2)
    let M_curv := p.EI * (‖z.ofLp.re.fst.curv‖ ^ 2 + ‖z.ofLp.re.snd.curv‖ ^ 2 +
      ‖z.ofLp.im.fst.curv‖ ^ 2 + ‖z.ofLp.im.snd.curv‖ ^ 2)
    |ω * (M_mom - M_curv)| ≤ ‖(beamBCS p).transferCLM (imag_mem_beamBCS p ω) u‖ * ‖u‖ := by
  intro z M_mom M_curv
  set y := (beamBCS p).transferCLM (imag_mem_beamBCS p ω) u
  rcases beamBCS_boundarySolution_re_im_mem p ω u with ⟨hz_re, hz_im⟩
  rcases beamBCS_boundary_re_im_eq p ω u with ⟨hs_re, hs_im, hb_re, hb_im, ho_re, ho_im⟩
  have hsk := beamSkewForm_sub p ⟨z.ofLp.re, hz_re⟩ ⟨z.ofLp.im, hz_im⟩
  have hleft : beamSkewForm p ⟨z.ofLp.re, hz_re⟩ ⟨z.ofLp.im, hz_im⟩ -
      beamSkewForm p ⟨z.ofLp.im, hz_im⟩ ⟨z.ofLp.re, hz_re⟩ = ω * (M_mom - M_curv) := by
    have hzre_l := beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp hz_re)
    have hzre_r := beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp hz_re)
    have hzim_l := beamSysDomain_left_mem ((mem_beamSysOp_domain_iff _).mp hz_im)
    have hzim_r := beamSysDomain_right_mem ((mem_beamSysOp_domain_iff _).mp hz_im)
    have h1l : (leftSysOp p ⟨z.ofLp.re.fst, hzre_l⟩) = (-ω) • z.ofLp.im.fst := by
      have h := congrArg (fun w : BeamSpace p ↦ w.fst) hs_re
      rwa [beamSysOp_apply_fst] at h
    have h1r : (rightSysOp p ⟨z.ofLp.re.snd, hzre_r⟩) = (-ω) • z.ofLp.im.snd := by
      have h := congrArg (fun w : BeamSpace p ↦ w.snd) hs_re
      rwa [beamSysOp_apply_snd] at h
    have h2l : (leftSysOp p ⟨z.ofLp.im.fst, hzim_l⟩) = ω • z.ofLp.re.fst := by
      have h := congrArg (fun w : BeamSpace p ↦ w.fst) hs_im
      rwa [beamSysOp_apply_fst] at h
    have h2r : (rightSysOp p ⟨z.ofLp.im.snd, hzim_r⟩) = ω • z.ofLp.re.snd := by
      have h := congrArg (fun w : BeamSpace p ↦ w.snd) hs_im
      rwa [beamSysOp_apply_snd] at h
    dsimp only [beamSkewForm, leftSkewForm, rightSkewForm]
    rw [h1l, h1r, h2l, h2r]
    simp only [BeamStateSpace.smul_mom, BeamStateSpace.smul_curv, inner_smul_right,
      real_inner_self_eq_norm_sq]
    dsimp only [M_mom, M_curv]; ring
  have hright : ⟪beamObsOp p ⟨z.ofLp.im, hz_im⟩,
        beamBdryOp p ⟨z.ofLp.re, beamSysOp_domain_le_beamBdryOp p hz_re⟩⟫_ℝ -
      ⟪beamObsOp p ⟨z.ofLp.re, hz_re⟩,
        beamBdryOp p ⟨z.ofLp.im, beamSysOp_domain_le_beamBdryOp p hz_im⟩⟫_ℝ =
      -(⟪y, u⟫_ℂ).im := by
    rw [ho_re, ho_im, hb_re, hb_im, WithLp.complexification_im_inner]
    rw [real_inner_comm u.ofLp.im y.ofLp.re, real_inner_comm u.ofLp.re y.ofLp.im]; ring
  rw [← hleft, hsk, hright, abs_neg]
  exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm y u)

/-- **Lemma 3.6 (, resolvent bound)**: there exists `C' > 0` such that
`‖D_b(iω)‖ ≤ C' √(|ω| + 1)` for all `ω ∈ ℝ`. -/
theorem beamBCS_boundarySolutionCLM_bound (p : SatelliteConstants) :
    ∃ C' > 0, ∀ ω : ℝ,
      ‖(beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)‖ ≤
        C' * Real.sqrt (|ω| + 1) := by
  have hρ := p.ρa_pos
  have hγ := p.γ_pos
  obtain ⟨M, hM, hP_bd⟩ := beamBCS_transferCLM_bound p
  have hcont : Continuous (fun ω : ℝ ↦
      (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)) :=
    (beamBCS p).continuous_boundarySolutionCLM_of_continuous (by fun_prop) (imag_mem_beamBCS p)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.norm.continuousOn (s := Icc (-1 : ℝ) 1))
  set C_high : ℝ := Real.sqrt ((2 * p.ρa / p.γ + 1) * M)
  set C' : ℝ := max C_high (max B₁ 1)
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C', hC', fun ω ↦ ?_⟩
  by_cases hω : 1 ≤ |ω|
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    set z := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
    set y := (beamBCS p).transferCLM (imag_mem_beamBCS p ω) u
    set M_mom : ℝ := (p.ρa)⁻¹ * (‖z.ofLp.re.fst.mom‖ ^ 2 + ‖z.ofLp.re.snd.mom‖ ^ 2 +
      ‖z.ofLp.im.fst.mom‖ ^ 2 + ‖z.ofLp.im.snd.mom‖ ^ 2)
    set M_curv : ℝ := p.EI * (‖z.ofLp.re.fst.curv‖ ^ 2 + ‖z.ofLp.re.snd.curv‖ ^ 2 +
      ‖z.ofLp.im.fst.curv‖ ^ 2 + ‖z.ofLp.im.snd.curv‖ ^ 2)
    have hnorm_eq : ‖z‖ ^ 2 = M_mom + M_curv := by
      rw [WithLp.complexification_norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2, BeamStateSpace.norm_sq_eq, BeamStateSpace.norm_sq_eq,
        BeamStateSpace.norm_sq_eq, BeamStateSpace.norm_sq_eq]
      dsimp only [M_mom, M_curv]; ring
    have hre := beamBCS_re_inner_transfer_eq p ω u
    dsimp only at hre
    have hre_scaled : p.γ / p.ρa * M_mom = (⟪y, u⟫_ℂ).re := by
      dsimp only [M_mom, y, z]
      rw [hre]
      simp only [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hρ).le, mul_pow]
      field_simp [p.ρa_ne_zero]
    have hmom_le : M_mom ≤ (p.ρa / p.γ) * (‖y‖ * ‖u‖) := by
      have hre_le : (⟪y, u⟫_ℂ).re ≤ ‖y‖ * ‖u‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm y u)
      have hpos : 0 < p.ρa / p.γ := div_pos hρ hγ
      calc M_mom = (p.ρa / p.γ) * (p.γ / p.ρa * M_mom) := by
            field_simp [p.ρa_ne_zero, p.γ_ne_zero]
        _ = (p.ρa / p.γ) * (⟪y, u⟫_ℂ).re := by rw [hre_scaled]
        _ ≤ (p.ρa / p.γ) * (‖y‖ * ‖u‖) := mul_le_mul_of_nonneg_left hre_le hpos.le
    have him := beamBCS_skew_im_inner p ω u
    dsimp only at him
    have him_abs : |M_mom - M_curv| ≤ ‖y‖ * ‖u‖ := by
      rw [abs_mul] at him
      have h1 : |M_mom - M_curv| ≤ |ω| * |M_mom - M_curv| :=
        le_mul_of_one_le_left (abs_nonneg _) hω
      exact h1.trans him
    have hcurv_le : M_curv ≤ (p.ρa / p.γ + 1) * (‖y‖ * ‖u‖) := by
      have h1 : -(‖y‖ * ‖u‖) ≤ M_mom - M_curv := (abs_le.mp him_abs).1
      linarith [hmom_le, h1]
    have hy_le : ‖y‖ ≤ M * (|ω| + 1) * ‖u‖ :=
      ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).le_opNorm u |>.trans
        (mul_le_mul_of_nonneg_right (hP_bd ω) (norm_nonneg u))
    have hrad_nn : 0 ≤ (2 * p.ρa / p.γ + 1) * M := by positivity
    have hcoef_nn : 0 ≤ 2 * p.ρa / p.γ + 1 := by positivity
    have hz_sq : ‖z‖ ^ 2 ≤ (C' * Real.sqrt (|ω| + 1) * ‖u‖) ^ 2 := by
      calc ‖z‖ ^ 2 = M_mom + M_curv := hnorm_eq
        _ ≤ (2 * p.ρa / p.γ + 1) * (‖y‖ * ‖u‖) :=
            (add_le_add hmom_le hcurv_le).trans_eq (by ring)
        _ ≤ (2 * p.ρa / p.γ + 1) * ((M * (|ω| + 1) * ‖u‖) * ‖u‖) := by
            gcongr
        _ = ((2 * p.ρa / p.γ + 1) * M) * (|ω| + 1) * ‖u‖ ^ 2 := by ring
        _ = (C_high * Real.sqrt (|ω| + 1) * ‖u‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn, Real.sq_sqrt (by positivity)]
        _ ≤ (C' * Real.sqrt (|ω| + 1) * ‖u‖) ^ 2 := by
            gcongr; exact le_max_left _ _
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hz_sq
  · have hIcc : ω ∈ Icc (-1 : ℝ) 1 := abs_le.mp (le_of_not_ge hω)
    have hbd : ‖(beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)‖ ≤ max B₁ 1 :=
      ((le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm).trans (hB₁ ω hIcc)).trans
        (le_max_left _ _)
    have hsqrt_one : 1 ≤ Real.sqrt (|ω| + 1) :=
      Real.one_le_sqrt.mpr (by linarith [abs_nonneg ω])
    exact hbd.trans ((le_max_right C_high _).trans (le_mul_of_one_le_right hC'.le hsqrt_one))

/-- **Lemma 3.6 (, invertibility)**: `I + P_b(iω) P_c(iω)` is bijective for
all `ω ≠ 0`. -/
theorem id_add_beamBCS_transfer_comp_rigidBody_bijective (p : SatelliteConstants) {ω : ℝ}
    (hω : ω ≠ 0) :
    Function.Bijective (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
      ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp (rigidBodyComplexTransferCLM p ω)) := by
  let S := ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
    ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp (rigidBodyComplexTransferCLM p ω)
  have hinj : Function.Injective S := by
    change Function.Injective S.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv_eq : v + (beamBCS p).transferCLM (imag_mem_beamBCS p ω)
        (rigidBodyComplexTransferCLM p ω v) = 0 := hv
    by_contra hv0
    set w := rigidBodyComplexTransferCLM p ω v
    have hw0 : w ≠ 0 := fun h ↦ hv0 ((rigidBodyComplexTransferCLM_bijective p hω).1
      (h.trans (map_zero _).symm))
    have hv_neg : v = -((beamBCS p).transferCLM (imag_mem_beamBCS p ω) w) :=
      eq_neg_of_add_eq_zero_left hv_eq
    have hre_pc : (⟪v, w⟫_ℂ).re = 0 := rigidBodyComplexTransferCLM_re_inner_zero p hω v
    have hre_pb : (⟪(beamBCS p).transferCLM (imag_mem_beamBCS p ω) w, w⟫_ℂ).re = 0 := by
      have hneg := congrArg (fun z : ℂ₂[ControlSpace] ↦ (⟪z, w⟫_ℂ).re) hv_neg
      rw [hre_pc, inner_neg_left, Complex.neg_re, zero_eq_neg] at hneg
      exact hneg
    exact (beamBCS_re_inner_transfer_pos p ω hw0).ne' hre_pb
  have : Module.Finite ℝ ℂ₂[ControlSpace] :=
    Module.Finite.equiv (WithLp.complexificationEquivProd ControlSpace).symm.toLinearEquiv
  have : FiniteDimensional ℂ ℂ₂[ControlSpace] :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ ℂ₂[ControlSpace]
  exact ⟨hinj, (LinearMap.injective_iff_surjective.mp hinj)⟩

/-! ### 2. Observation-Resolvent Bound: Lemma 3.7 -/

private def beamClampedObsResolventLinearMap (p : SatelliteConstants) (ω : ℝ) :
    ℂ₂[BeamSpace p] →ₗ[ℂ] ℂ₂[ControlSpace] :=
  let obsC := (LinearPMap.mk (beamBCS p).sysOp.domain (beamBCS p).obsOp).complexifyL2
  let R_b := (beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
  let R_dom : ℂ₂[BeamSpace p] →ₗ[ℂ] (beamBCS p).sysOp.complexifyL2.domain :=
    R_b.toLinearMap.codRestrict (beamBCS p).sysOp.complexifyL2.domain fun f ↦
      (beamBCS p).clampedOp_complexifyL2_domain_le
        (LinearPMap.resolvent_mem_domain (imag_mem_beamBCS p ω) f)
  obsC.toFun.comp ((LinearEquiv.ofEq _ _ (by simp [obsC])).toLinearMap.comp R_dom)

private lemma beamClampedObsResolventLinearMap_re (p : SatelliteConstants) (ω : ℝ)
    (f : ℂ₂[BeamSpace p]) :
    (beamClampedObsResolventLinearMap p ω f).ofLp.re =
      (beamBCS p).obsOp ⟨((beamBCS p).clampedOp.complexifyL2.resolvent
        ((ω : ℂ) * Complex.I) f).ofLp.re,
        ((LinearPMap.mem_complexifyL2_domain _ _).mp
          ((beamBCS p).clampedOp_complexifyL2_domain_le
            (LinearPMap.resolvent_mem_domain (imag_mem_beamBCS p ω) f))).1⟩ := by
  simp [beamClampedObsResolventLinearMap]

private lemma beamClampedObsResolventLinearMap_im (p : SatelliteConstants) (ω : ℝ)
    (f : ℂ₂[BeamSpace p]) :
    (beamClampedObsResolventLinearMap p ω f).ofLp.im =
      (beamBCS p).obsOp ⟨((beamBCS p).clampedOp.complexifyL2.resolvent
        ((ω : ℂ) * Complex.I) f).ofLp.im,
        ((LinearPMap.mem_complexifyL2_domain _ _).mp
          ((beamBCS p).clampedOp_complexifyL2_domain_le
            (LinearPMap.resolvent_mem_domain (imag_mem_beamBCS p ω) f))).2⟩ := by
  simp [beamClampedObsResolventLinearMap]

private lemma beamClampedObsResolventLinearMap_bound (p : SatelliteConstants) (ω : ℝ) :
    ∃ C : ℝ, ∀ f : ℂ₂[BeamSpace p], ‖beamClampedObsResolventLinearMap p ω f‖ ≤ C * ‖f‖ := by
  obtain ⟨C_raw, hC_raw⟩ := (BoundaryControlNode.isGraphBoundedObs_iff _).mp
    (beamBCS_isGraphBoundedObs p)
  set C_b : ℝ := max C_raw 0
  set R_b := (beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
  refine ⟨Real.sqrt 2 * C_b * ((1 + |ω|) * ‖R_b‖ + 1), fun f ↦ ?_⟩
  set x := R_b f
  have hx_cl : x ∈ (beamBCS p).clampedOp.complexifyL2.domain :=
    LinearPMap.resolvent_mem_domain (imag_mem_beamBCS p ω) f
  have hx_sys : x ∈ (beamBCS p).sysOp.complexifyL2.domain :=
    (beamBCS p).clampedOp_complexifyL2_domain_le hx_cl
  have hsys_eq : (beamBCS p).sysOp.complexifyL2 ⟨x, hx_sys⟩ =
      ((ω : ℂ) * Complex.I) • x - f := by
    have hcl : (beamBCS p).clampedOp.complexifyL2 ⟨x, hx_cl⟩ =
        (beamBCS p).sysOp.complexifyL2 ⟨x, hx_sys⟩ := by
      apply ofLp_injective 2; apply Complexification.ext <;>
        simp [LinearPMap.complexifyL2_apply_re, LinearPMap.complexifyL2_apply_im,
          beamBCS_sysOp_apply]
    have hres := LinearPMap.smul_sub_apply_resolvent (imag_mem_beamBCS p ω) f
    change ((ω : ℂ) * Complex.I) • x - (beamBCS p).clampedOp.complexifyL2 ⟨x, hx_cl⟩ = f at hres
    rw [hcl] at hres
    rw [← hres]; abel
  have hre : ∀ w : ℂ₂[BeamSpace p], ‖w.ofLp.re‖ ≤ ‖w‖ ∧ ‖w.ofLp.im‖ ≤ ‖w‖ := fun w ↦
    ⟨le_of_sq_le_sq (by nlinarith [WithLp.complexification_norm_sq_eq w, sq_nonneg ‖w.ofLp.im‖])
      (norm_nonneg w),
     le_of_sq_le_sq (by nlinarith [WithLp.complexification_norm_sq_eq w, sq_nonneg ‖w.ofLp.re‖])
      (norm_nonneg w)⟩
  have hsys_norm : ‖(beamBCS p).sysOp.complexifyL2 ⟨x, hx_sys⟩‖ ≤
      (|ω| * ‖R_b‖ + 1) * ‖f‖ := by
    rw [hsys_eq]
    calc ‖((ω : ℂ) * Complex.I) • x - f‖
        ≤ ‖((ω : ℂ) * Complex.I) • x‖ + ‖f‖ := norm_sub_le _ _
      _ = |ω| * ‖x‖ + ‖f‖ := by
          rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      _ ≤ |ω| * (‖R_b‖ * ‖f‖) + ‖f‖ := by gcongr; exact R_b.le_opNorm f
      _ = (|ω| * ‖R_b‖ + 1) * ‖f‖ := by ring
  let B : ℝ := C_b * ((1 + |ω|) * ‖R_b‖ + 1) * ‖f‖
  have hobs_bd : ∀ y : (beamBCS p).sysOp.domain, ‖(y : BeamSpace p)‖ ≤ ‖R_b‖ * ‖f‖ →
      ‖(beamBCS p).sysOp y‖ ≤ (|ω| * ‖R_b‖ + 1) * ‖f‖ → ‖(beamBCS p).obsOp y‖ ≤ B :=
    fun y h1 h2 ↦ by
      refine (hC_raw y).trans ((mul_le_mul_of_nonneg_right (le_max_left C_raw 0)
        (by positivity)).trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2)
          (by positivity)).trans_eq ?_))
      dsimp only [B]; ring
  have hobs_re : ‖(beamClampedObsResolventLinearMap p ω f).ofLp.re‖ ≤ B := by
    rw [beamClampedObsResolventLinearMap_re]
    have hsys_re : ‖(beamBCS p).sysOp ⟨x.ofLp.re,
        ((LinearPMap.mem_complexifyL2_domain _ _).mp hx_sys).1⟩‖ ≤
        ‖(beamBCS p).sysOp.complexifyL2 ⟨x, hx_sys⟩‖ := by
      have h := (hre ((beamBCS p).sysOp.complexifyL2 ⟨x, hx_sys⟩)).1
      rw [LinearPMap.complexifyL2_apply_re] at h
      exact h
    exact hobs_bd _ ((hre x).1.trans (R_b.le_opNorm f)) (hsys_re.trans hsys_norm)
  have hobs_im : ‖(beamClampedObsResolventLinearMap p ω f).ofLp.im‖ ≤ B := by
    rw [beamClampedObsResolventLinearMap_im]
    have hsys_im : ‖(beamBCS p).sysOp ⟨x.ofLp.im,
        ((LinearPMap.mem_complexifyL2_domain _ _).mp hx_sys).2⟩‖ ≤
        ‖(beamBCS p).sysOp.complexifyL2 ⟨x, hx_sys⟩‖ := by
      have h := (hre ((beamBCS p).sysOp.complexifyL2 ⟨x, hx_sys⟩)).2
      rw [LinearPMap.complexifyL2_apply_im] at h
      exact h
    exact hobs_bd _ ((hre x).2.trans (R_b.le_opNorm f)) (hsys_im.trans hsys_norm)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [WithLp.complexification_norm_sq_eq]
  have h2 : (2 : ℝ) * B ^ 2 = (Real.sqrt 2 * C_b * ((1 + |ω|) * ‖R_b‖ + 1) * ‖f‖) ^ 2 := by
    conv_lhs => rw [(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm]
    dsimp only [B]; ring
  linarith [pow_le_pow_left₀ (norm_nonneg _) hobs_re 2,
    pow_le_pow_left₀ (norm_nonneg _) hobs_im 2]

/-- Bounded observation-resolvent operator `C_b R(iω, A_b) : ℂ₂[X_b] →L[ℂ] ℂ₂[ControlSpace]`. -/
def beamClampedObsResolventCLM (p : SatelliteConstants) (ω : ℝ) :
    ℂ₂[BeamSpace p] →L[ℂ] ℂ₂[ControlSpace] :=
  (beamClampedObsResolventLinearMap p ω).mkContinuous
    (beamClampedObsResolventLinearMap_bound p ω).choose
    (beamClampedObsResolventLinearMap_bound p ω).choose_spec

theorem beamClampedObsResolventCLM_apply_re (p : SatelliteConstants) (ω : ℝ)
    (f : ℂ₂[BeamSpace p]) :
    (beamClampedObsResolventCLM p ω f).ofLp.re =
      (beamBCS p).obsOp ⟨((beamBCS p).clampedOp.complexifyL2.resolvent
        ((ω : ℂ) * Complex.I) f).ofLp.re,
        ((LinearPMap.mem_complexifyL2_domain _ _).mp
          ((beamBCS p).clampedOp_complexifyL2_domain_le
            (LinearPMap.resolvent_mem_domain (imag_mem_beamBCS p ω) f))).1⟩ :=
  beamClampedObsResolventLinearMap_re p ω f

theorem beamClampedObsResolventCLM_apply_im (p : SatelliteConstants) (ω : ℝ)
    (f : ℂ₂[BeamSpace p]) :
    (beamClampedObsResolventCLM p ω f).ofLp.im =
      (beamBCS p).obsOp ⟨((beamBCS p).clampedOp.complexifyL2.resolvent
        ((ω : ℂ) * Complex.I) f).ofLp.im,
        ((LinearPMap.mem_complexifyL2_domain _ _).mp
          ((beamBCS p).clampedOp_complexifyL2_domain_le
            (LinearPMap.resolvent_mem_domain (imag_mem_beamBCS p ω) f))).2⟩ :=
  beamClampedObsResolventLinearMap_im p ω f

private lemma beamSysOp_polarized_inner_eq (p : SatelliteConstants) (a b : (beamSysOp p).domain) :
    ⟪(a : BeamSpace p), beamSysOp p b⟫_ℝ + ⟪(b : BeamSpace p), beamSysOp p a⟫_ℝ =
      -2 * p.γ * (⟪(p.ρa)⁻¹ • a.1.fst.mom, (p.ρa)⁻¹ • b.1.fst.mom⟫_ℝ +
          ⟪(p.ρa)⁻¹ • a.1.snd.mom, (p.ρa)⁻¹ • b.1.snd.mom⟫_ℝ) +
        ⟪beamBdryOp p ⟨a.1, beamSysOp_domain_le_beamBdryOp p a.2⟩, beamObsOp p b⟫_ℝ +
        ⟪beamBdryOp p ⟨b.1, beamSysOp_domain_le_beamBdryOp p b.2⟩, beamObsOp p a⟫_ℝ := by
  have hp := beamSysOp_inner_eq p (a + b)
  have hm := beamSysOp_inner_eq p (a - b)
  have hba_a : (⟨(a + b).1, beamSysOp_domain_le_beamBdryOp p (a + b).2⟩ :
      (beamBdryOp p).domain) =
      ⟨a.1, beamSysOp_domain_le_beamBdryOp p a.2⟩ +
        ⟨b.1, beamSysOp_domain_le_beamBdryOp p b.2⟩ := rfl
  have hba_s : (⟨(a - b).1, beamSysOp_domain_le_beamBdryOp p (a - b).2⟩ :
      (beamBdryOp p).domain) =
      ⟨a.1, beamSysOp_domain_le_beamBdryOp p a.2⟩ -
        ⟨b.1, beamSysOp_domain_le_beamBdryOp p b.2⟩ := rfl
  rw [hba_a, Submodule.coe_add, LinearPMap.map_add, inner_add_left, inner_add_right,
    inner_add_right, LinearPMap.map_add, map_add, inner_add_left, inner_add_right,
    inner_add_right] at hp
  rw [hba_s, Submodule.coe_sub, LinearPMap.map_sub, inner_sub_left, inner_sub_right,
    inner_sub_right, LinearPMap.map_sub, map_sub, inner_sub_left, inner_sub_right,
    inner_sub_right] at hm
  have hm1a : (p.ρa)⁻¹ • (a.1 + b.1).fst.mom =
      (p.ρa)⁻¹ • a.1.fst.mom + (p.ρa)⁻¹ • b.1.fst.mom := smul_add _ _ _
  have hm1s : (p.ρa)⁻¹ • (a.1 - b.1).fst.mom =
      (p.ρa)⁻¹ • a.1.fst.mom - (p.ρa)⁻¹ • b.1.fst.mom := smul_sub _ _ _
  have hm2a : (p.ρa)⁻¹ • (a.1 + b.1).snd.mom =
      (p.ρa)⁻¹ • a.1.snd.mom + (p.ρa)⁻¹ • b.1.snd.mom := smul_add _ _ _
  have hm2s : (p.ρa)⁻¹ • (a.1 - b.1).snd.mom =
      (p.ρa)⁻¹ • a.1.snd.mom - (p.ρa)⁻¹ • b.1.snd.mom := smul_sub _ _ _
  rw [hm1a, hm2a, norm_add_sq_real, norm_add_sq_real] at hp
  rw [hm1s, hm2s, norm_sub_sq_real, norm_sub_sq_real] at hm
  linarith only [hp, hm]

private lemma beamMom_scaled_norm_le (p : SatelliteConstants) (w : BeamSpace p) :
    ‖(p.ρa)⁻¹ • w.fst.mom‖ ≤ (Real.sqrt p.ρa)⁻¹ * ‖w‖ ∧
      ‖(p.ρa)⁻¹ • w.snd.mom‖ ≤ (Real.sqrt p.ρa)⁻¹ * ‖w‖ := by
  have h1 : ∀ (q : RightBeamSpace p), ‖(p.ρa)⁻¹ • q.mom‖ ^ 2 ≤ (p.ρa)⁻¹ * ‖q‖ ^ 2 := fun q ↦ by
    have hge : (p.ρa)⁻¹ * ‖q.mom‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [BeamStateSpace.norm_sq_eq]; linarith [mul_nonneg p.EI_pos.le (sq_nonneg ‖q.curv‖)]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr p.ρa_pos).le, mul_pow, sq]
    calc (p.ρa)⁻¹ * (p.ρa)⁻¹ * ‖q.mom‖ ^ 2 = (p.ρa)⁻¹ * ((p.ρa)⁻¹ * ‖q.mom‖ ^ 2) := by ring
      _ ≤ (p.ρa)⁻¹ * ‖q‖ ^ 2 := mul_le_mul_of_nonneg_left hge (inv_pos.mpr p.ρa_pos).le
  have h2 : ∀ (q : LeftBeamSpace p), ‖(p.ρa)⁻¹ • q.mom‖ ^ 2 ≤ (p.ρa)⁻¹ * ‖q‖ ^ 2 := fun q ↦ by
    have hge : (p.ρa)⁻¹ * ‖q.mom‖ ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [BeamStateSpace.norm_sq_eq]; linarith [mul_nonneg p.EI_pos.le (sq_nonneg ‖q.curv‖)]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr p.ρa_pos).le, mul_pow, sq]
    calc (p.ρa)⁻¹ * (p.ρa)⁻¹ * ‖q.mom‖ ^ 2 = (p.ρa)⁻¹ * ((p.ρa)⁻¹ * ‖q.mom‖ ^ 2) := by ring
      _ ≤ (p.ρa)⁻¹ * ‖q‖ ^ 2 := mul_le_mul_of_nonneg_left hge (inv_pos.mpr p.ρa_pos).le
  have hfst : ‖w.fst‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖w.snd‖]
  have hsnd : ‖w.snd‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖w.fst‖]
  refine ⟨?_, ?_⟩
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt p.ρa_pos.le]
    exact (h2 w.fst).trans (mul_le_mul_of_nonneg_left hfst (inv_pos.mpr p.ρa_pos).le)
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt p.ρa_pos.le]
    exact (h1 w.snd).trans (mul_le_mul_of_nonneg_left hsnd (inv_pos.mpr p.ρa_pos).le)

private lemma beamBCS_obs_resolvent_id (p : SatelliteConstants) (ω : ℝ)
    (x z : ℂ₂[BeamSpace p]) (u : ℂ₂[ControlSpace]) (f : ℂ₂[BeamSpace p])
    (hx_re : x.ofLp.re ∈ (beamSysOp p).domain) (hx_im : x.ofLp.im ∈ (beamSysOp p).domain)
    (hz_re : z.ofLp.re ∈ (beamSysOp p).domain) (hz_im : z.ofLp.im ∈ (beamSysOp p).domain)
    (hxs_re : beamSysOp p ⟨x.ofLp.re, hx_re⟩ = (-ω) • x.ofLp.im - f.ofLp.re)
    (hxs_im : beamSysOp p ⟨x.ofLp.im, hx_im⟩ = ω • x.ofLp.re - f.ofLp.im)
    (hxbd_re : beamBdryOp p ⟨x.ofLp.re, beamSysOp_domain_le_beamBdryOp p hx_re⟩ = 0)
    (hxbd_im : beamBdryOp p ⟨x.ofLp.im, beamSysOp_domain_le_beamBdryOp p hx_im⟩ = 0)
    (hxo_re : beamObsOp p ⟨x.ofLp.re, hx_re⟩ = u.ofLp.re)
    (hxo_im : beamObsOp p ⟨x.ofLp.im, hx_im⟩ = u.ofLp.im)
    (hzs_re : beamSysOp p ⟨z.ofLp.re, hz_re⟩ = (-ω) • z.ofLp.im)
    (hzs_im : beamSysOp p ⟨z.ofLp.im, hz_im⟩ = ω • z.ofLp.re)
    (hzb_re : beamBdryOp p ⟨z.ofLp.re, beamSysOp_domain_le_beamBdryOp p hz_re⟩ = u.ofLp.re)
    (hzb_im : beamBdryOp p ⟨z.ofLp.im, beamSysOp_domain_le_beamBdryOp p hz_im⟩ = u.ofLp.im) :
    ‖u‖ ^ 2 = -(⟪z, f⟫_ℂ).re + 2 * p.γ *
      ((⟪(p.ρa)⁻¹ • x.ofLp.re.fst.mom, (p.ρa)⁻¹ • z.ofLp.re.fst.mom⟫_ℝ +
          ⟪(p.ρa)⁻¹ • x.ofLp.re.snd.mom, (p.ρa)⁻¹ • z.ofLp.re.snd.mom⟫_ℝ) +
        (⟪(p.ρa)⁻¹ • x.ofLp.im.fst.mom, (p.ρa)⁻¹ • z.ofLp.im.fst.mom⟫_ℝ +
          ⟪(p.ρa)⁻¹ • x.ofLp.im.snd.mom, (p.ρa)⁻¹ • z.ofLp.im.snd.mom⟫_ℝ)) := by
  have hp_re := beamSysOp_polarized_inner_eq p ⟨x.ofLp.re, hx_re⟩ ⟨z.ofLp.re, hz_re⟩
  have hp_im := beamSysOp_polarized_inner_eq p ⟨x.ofLp.im, hx_im⟩ ⟨z.ofLp.im, hz_im⟩
  rw [hzs_re, hxs_re, hxbd_re, inner_zero_left, add_zero, hzb_re, hxo_re, inner_smul_right,
    inner_sub_right, inner_smul_right] at hp_re
  rw [hzs_im, hxs_im, hxbd_im, inner_zero_left, add_zero, hzb_im, hxo_im, inner_smul_right,
    inner_sub_right, inner_smul_right] at hp_im
  dsimp only at hp_re hp_im
  have hc_ri : ⟪z.ofLp.re, x.ofLp.im⟫_ℝ = ⟪x.ofLp.im, z.ofLp.re⟫_ℝ := real_inner_comm _ _
  have hc_ir : ⟪z.ofLp.im, x.ofLp.re⟫_ℝ = ⟪x.ofLp.re, z.ofLp.im⟫_ℝ := real_inner_comm _ _
  have hu_re_sq : ⟪u.ofLp.re, u.ofLp.re⟫_ℝ + ⟪u.ofLp.im, u.ofLp.im⟫_ℝ = ‖u‖ ^ 2 := by
    rw [WithLp.complexification_norm_sq_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hzf_eq : ⟪z.ofLp.re, f.ofLp.re⟫_ℝ + ⟪z.ofLp.im, f.ofLp.im⟫_ℝ = (⟪z, f⟫_ℂ).re :=
    (WithLp.complexification_re_inner z f).symm
  rw [hc_ri] at hp_re
  rw [hc_ir] at hp_im
  linear_combination -hp_re - hp_im - hzf_eq - hu_re_sq

/-- **Lemma 3.7**: there exists `C'' > 0` such that
`‖C_b R(iω, A_b)‖ ≤ C'' √(|ω| + 1)` for all `ω ∈ ℝ`. -/
theorem beamBCS_obs_resolvent_bound (p : SatelliteConstants) :
    ∃ C'' > 0, ∀ ω : ℝ,
      ‖beamClampedObsResolventCLM p ω‖ ≤ C'' * Real.sqrt (|ω| + 1) := by
  have hρ := p.ρa_pos
  have hγ := p.γ_pos
  obtain ⟨K_b, hKb, hKb_bd⟩ := exists_bound_resolvent_beamClampedOp p
  obtain ⟨C', hC', hD_bd⟩ := beamBCS_boundarySolutionCLM_bound p
  set C'' : ℝ := (1 + 8 * p.γ * K_b / p.ρa) * C'
  refine ⟨C'', by positivity, fun ω ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun f ↦ ?_⟩
  set u := beamClampedObsResolventCLM p ω f
  set x := (beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I) f
  set z := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
  have hx_cl : x ∈ (beamBCS p).clampedOp.complexifyL2.domain :=
    LinearPMap.resolvent_mem_domain (imag_mem_beamBCS p ω) f
  have hx_sys : x ∈ (beamBCS p).sysOp.complexifyL2.domain :=
    (beamBCS p).clampedOp_complexifyL2_domain_le hx_cl
  have hx_re : x.ofLp.re ∈ (beamSysOp p).domain :=
    (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hx_sys).1
  have hx_im : x.ofLp.im ∈ (beamSysOp p).domain :=
    (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hx_sys).2
  have hres := LinearPMap.smul_sub_apply_resolvent (imag_mem_beamBCS p ω) f
  have hcl_sys : (beamBCS p).clampedOp.complexifyL2 ⟨x, hx_cl⟩ =
      (beamBCS p).sysOp.complexifyL2 ⟨x, hx_sys⟩ := by
    apply ofLp_injective 2; apply Complexification.ext <;>
      simp [LinearPMap.complexifyL2_apply_re, LinearPMap.complexifyL2_apply_im,
        beamBCS_sysOp_apply]
  rw [show (⟨(beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I) f, hx_cl⟩ :
      (beamBCS p).clampedOp.complexifyL2.domain) = ⟨x, hx_cl⟩ from rfl, hcl_sys] at hres
  have hxs_re : beamSysOp p ⟨x.ofLp.re, hx_re⟩ = (-ω) • x.ofLp.im - f.ofLp.re := by
    have h := congrArg (fun w ↦ w.ofLp.re) hres
    rw [WithLp.ofLp_sub, Complexification.sub_re, WithLp.ofLp_smul, Complexification.smul_re,
      LinearPMap.complexifyL2_apply_re, beamBCS_sysOp_apply] at h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, zero_smul, Complex.mul_im, add_zero, zero_sub] at h
    rw [← h, ← neg_smul]; abel
  have hxs_im : beamSysOp p ⟨x.ofLp.im, hx_im⟩ = ω • x.ofLp.re - f.ofLp.im := by
    have h := congrArg (fun w ↦ w.ofLp.im) hres
    rw [WithLp.ofLp_sub, Complexification.sub_im, WithLp.ofLp_smul, Complexification.smul_im,
      LinearPMap.complexifyL2_apply_im, beamBCS_sysOp_apply] at h
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, zero_smul, Complex.mul_im, add_zero] at h
    rw [← h]; abel
  have hxb0 : (beamBCS p).bdryOp.complexifyL2
      ⟨x, (beamBCS p).domain_le_complexifyL2 hx_sys⟩ = 0 :=
    ((beamBCS p).mem_clampedOp_complexifyL2_domain_iff x).mp hx_cl |>.choose_spec
  have hxbd_re : beamBdryOp p ⟨x.ofLp.re, beamSysOp_domain_le_beamBdryOp p hx_re⟩ = 0 := by
    have h := congrArg (fun w ↦ w.ofLp.re) hxb0
    rwa [LinearPMap.complexifyL2_apply_re, beamBCS_bdryOp_apply, WithLp.ofLp_zero,
      Complexification.zero_re] at h
  have hxbd_im : beamBdryOp p ⟨x.ofLp.im, beamSysOp_domain_le_beamBdryOp p hx_im⟩ = 0 := by
    have h := congrArg (fun w ↦ w.ofLp.im) hxb0
    rwa [LinearPMap.complexifyL2_apply_im, beamBCS_bdryOp_apply, WithLp.ofLp_zero,
      Complexification.zero_im] at h
  have hxo_re : beamObsOp p ⟨x.ofLp.re, hx_re⟩ = u.ofLp.re := by
    change _ = (beamClampedObsResolventCLM p ω f).ofLp.re
    rw [beamClampedObsResolventCLM_apply_re, beamBCS_obsOp_apply]
  have hxo_im : beamObsOp p ⟨x.ofLp.im, hx_im⟩ = u.ofLp.im := by
    change _ = (beamClampedObsResolventCLM p ω f).ofLp.im
    rw [beamClampedObsResolventCLM_apply_im, beamBCS_obsOp_apply]
  rcases beamBCS_boundarySolution_re_im_mem p ω u with ⟨hz_re, hz_im⟩
  rcases beamBCS_boundary_re_im_eq p ω u with ⟨hzs_re, hzs_im, hzb_re, hzb_im, _, _⟩
  have hid := beamBCS_obs_resolvent_id p ω x z u f hx_re hx_im hz_re hz_im hxs_re hxs_im
    hxbd_re hxbd_im hxo_re hxo_im hzs_re hzs_im hzb_re hzb_im
  have hx_le : ‖x‖ ≤ K_b * ‖f‖ := by
    have h0 := hKb_bd ω
    rw [← beamBCS_clampedOp p] at h0
    exact (((beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I)).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right h0 (norm_nonneg f))
  have hz_le : ‖z‖ ≤ C' * Real.sqrt (|ω| + 1) * ‖u‖ :=
    ((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)).le_opNorm u |>.trans
      (mul_le_mul_of_nonneg_right (hD_bd ω) (norm_nonneg u))
  have hre_norm : ∀ w : ℂ₂[BeamSpace p], ‖w.ofLp.re‖ ≤ ‖w‖ ∧ ‖w.ofLp.im‖ ≤ ‖w‖ := fun w ↦
    ⟨le_of_sq_le_sq (by nlinarith [WithLp.complexification_norm_sq_eq w, sq_nonneg ‖w.ofLp.im‖])
      (norm_nonneg w),
     le_of_sq_le_sq (by nlinarith [WithLp.complexification_norm_sq_eq w, sq_nonneg ‖w.ofLp.re‖])
      (norm_nonneg w)⟩
  have hterm : ∀ (a b : BeamSpace p), ‖a‖ ≤ ‖x‖ → ‖b‖ ≤ ‖z‖ →
      (⟪(p.ρa)⁻¹ • a.fst.mom, (p.ρa)⁻¹ • b.fst.mom⟫_ℝ +
        ⟪(p.ρa)⁻¹ • a.snd.mom, (p.ρa)⁻¹ • b.snd.mom⟫_ℝ) ≤ 2 * (p.ρa)⁻¹ * ‖x‖ * ‖z‖ :=
    fun a b ha hb ↦ by
      have ha1 := (beamMom_scaled_norm_le p a).1.trans
        (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      have ha2 := (beamMom_scaled_norm_le p a).2.trans
        (mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      have hb1 := (beamMom_scaled_norm_le p b).1.trans
        (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      have hb2 := (beamMom_scaled_norm_le p b).2.trans
        (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      have hsq_rt : (Real.sqrt p.ρa)⁻¹ * (Real.sqrt p.ρa)⁻¹ = (p.ρa)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hρ.le]
      have hcs1 : ⟪(p.ρa)⁻¹ • a.fst.mom, (p.ρa)⁻¹ • b.fst.mom⟫_ℝ ≤ (p.ρa)⁻¹ * ‖x‖ * ‖z‖ := by
        refine (real_inner_le_norm _ _).trans ((mul_le_mul ha1 hb1 (norm_nonneg _)
          (by positivity)).trans_eq ?_)
        calc (Real.sqrt p.ρa)⁻¹ * ‖x‖ * ((Real.sqrt p.ρa)⁻¹ * ‖z‖) =
              ((Real.sqrt p.ρa)⁻¹ * (Real.sqrt p.ρa)⁻¹) * ‖x‖ * ‖z‖ := by ring
          _ = (p.ρa)⁻¹ * ‖x‖ * ‖z‖ := by rw [hsq_rt]
      have hcs2 : ⟪(p.ρa)⁻¹ • a.snd.mom, (p.ρa)⁻¹ • b.snd.mom⟫_ℝ ≤ (p.ρa)⁻¹ * ‖x‖ * ‖z‖ := by
        refine (real_inner_le_norm _ _).trans ((mul_le_mul ha2 hb2 (norm_nonneg _)
          (by positivity)).trans_eq ?_)
        calc (Real.sqrt p.ρa)⁻¹ * ‖x‖ * ((Real.sqrt p.ρa)⁻¹ * ‖z‖) =
              ((Real.sqrt p.ρa)⁻¹ * (Real.sqrt p.ρa)⁻¹) * ‖x‖ * ‖z‖ := by ring
          _ = (p.ρa)⁻¹ * ‖x‖ * ‖z‖ := by rw [hsq_rt]
      linarith only [hcs1, hcs2]
  have hzf_le : -(⟪z, f⟫_ℂ).re ≤ ‖z‖ * ‖f‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm z f))
  have ht1 := hterm x.ofLp.re z.ofLp.re (hre_norm x).1 (hre_norm z).1
  have ht2 := hterm x.ofLp.im z.ofLp.im (hre_norm x).2 (hre_norm z).2
  have hleft_le : ‖f‖ + 8 * p.γ / p.ρa * ‖x‖ ≤ ‖f‖ + 8 * p.γ / p.ρa * (K_b * ‖f‖) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_le (by positivity))
  have htotal : ‖u‖ ^ 2 ≤ C'' * Real.sqrt (|ω| + 1) * ‖f‖ * ‖u‖ := by
    calc ‖u‖ ^ 2
        ≤ ‖z‖ * ‖f‖ + 2 * p.γ * (2 * (p.ρa)⁻¹ * ‖x‖ * ‖z‖ +
            2 * (p.ρa)⁻¹ * ‖x‖ * ‖z‖) := by
          rw [hid]
          exact add_le_add hzf_le (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity))
      _ = (‖f‖ + 8 * p.γ / p.ρa * ‖x‖) * ‖z‖ := by ring
      _ ≤ (‖f‖ + 8 * p.γ / p.ρa * (K_b * ‖f‖)) * (C' * Real.sqrt (|ω| + 1) * ‖u‖) :=
          mul_le_mul hleft_le hz_le (norm_nonneg z) (by positivity)
      _ = C'' * Real.sqrt (|ω| + 1) * ‖f‖ * ‖u‖ := by dsimp only [C'']; ring
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; positivity
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    rw [sq] at htotal
    exact le_of_mul_le_mul_right htotal hupos

/-! ### 3. High-Frequency Uniform Sensitivity Bound: Lemma 3.8 -/

/-- **Lemma 3.8**: there exist `ω₀ > 0` and `M_tilde > 0` such that
`(I + P_b(iω) P_c(iω))⁻¹` exists and satisfies `‖(I + P_b(iω) P_c(iω))⁻¹‖ ≤ M_tilde` for all
`|ω| ≥ ω₀`. -/
theorem id_add_beamBCS_transfer_comp_rigidBody_inv_bound (p : SatelliteConstants) :
    ∃ ω₀ > 0, ∃ M_tilde > 0, ∀ ω : ℝ, ω₀ ≤ |ω| →
      ∃ S_inv : ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace],
        (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
          ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
            (rigidBodyComplexTransferCLM p ω)).comp S_inv =
          ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] ∧
        S_inv.comp (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
          ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
            (rigidBodyComplexTransferCLM p ω)) =
          ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] ∧
        ‖S_inv‖ ≤ M_tilde := by
  obtain ⟨ω₀, hω₀, M_tilde, hM, hdiag⟩ := exists_sensitivityDiag_inv_bound p
  refine ⟨ω₀, hω₀, M_tilde, hM, fun ω hω ↦ ?_⟩
  have hω_ne : ω ≠ 0 := abs_pos.mp (hω₀.trans_le hω)
  obtain ⟨hR, hL, hnorm⟩ := hdiag ω hω
  let Q := diagComplexControlCLM (sensitivityQ1 p ω) (sensitivityQ2 p ω)
  let Qinv := diagComplexControlCLM (sensitivityQ1 p ω)⁻¹ (sensitivityQ2 p ω)⁻¹
  let e : ℂ₂[ControlSpace] ≃L[ℂ] ComplexControlSpace :=
    complexControlEquiv.toContinuousLinearEquiv
  let S : ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace] :=
    ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
      ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp (rigidBodyComplexTransferCLM p ω)
  let Sinv : ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace] :=
    e.symm.toContinuousLinearMap.comp (Qinv.comp e.toContinuousLinearMap)
  have hS_conj : S = e.symm.toContinuousLinearMap.comp (Q.comp e.toContinuousLinearMap) := by
    ext u
    have hid_diag := congrArg (fun T : ComplexControlSpace →L[ℂ] ComplexControlSpace ↦
        complexControlEquiv.symm (T (complexControlEquiv u)))
      (id_add_beamTransfer_comp_rigidBody_eq_diag p hω_ne)
    have hcomp : ((beamBCS p).transferCLM (imag_mem_beamBCS p ω))
        (rigidBodyComplexTransferCLM p ω u) =
        complexControlEquiv.symm ((beamTransferDiagCLM p ω)
          (rigidBodyTransferCLM p ω (complexControlEquiv u))) := by
      have h1 := rigidBodyComplexTransferCLM_eq p hω_ne (complexControlEquiv u)
      rw [complexControlEquiv.symm_apply_apply] at h1
      have h2 := congrArg complexControlEquiv.symm (beamBCS_transferCLM_eq p ω
        (rigidBodyTransferCLM p ω (complexControlEquiv u)))
      rw [complexControlEquiv.symm_apply_apply] at h2
      have h3 := congrArg complexControlEquiv.symm h1
      rw [complexControlEquiv.symm_apply_apply] at h3
      rw [h3]; exact h2
    simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      map_add, complexControlEquiv.symm_apply_apply] at hid_diag
    change S u = complexControlEquiv.symm (Q (complexControlEquiv u))
    dsimp only [S]
    rw [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hcomp]
    exact hid_diag
  refine ⟨Sinv, ?_, ?_, ?_⟩
  · change S.comp Sinv = _
    rw [hS_conj]
    ext u
    have hRu := congrArg (fun T : ComplexControlSpace →L[ℂ] ComplexControlSpace ↦
      T (e u)) hR
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hRu
    change e.symm (Q (e (e.symm (Qinv (e u))))) = u
    rw [e.apply_symm_apply]
    dsimp only [Q, Qinv]
    rw [hRu, e.symm_apply_apply]
  · change Sinv.comp S = _
    rw [hS_conj]
    ext u
    have hLu := congrArg (fun T : ComplexControlSpace →L[ℂ] ComplexControlSpace ↦
      T (e u)) hL
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hLu
    change e.symm (Qinv (e (e.symm (Q (e u))))) = u
    rw [e.apply_symm_apply]
    dsimp only [Q, Qinv]
    rw [hLu, e.symm_apply_apply]
  · refine ContinuousLinearMap.opNorm_le_bound _ hM.le fun u ↦ ?_
    change ‖complexControlEquiv.symm (Qinv (complexControlEquiv u))‖ ≤ M_tilde * ‖u‖
    rw [complexControlEquiv.symm.norm_map]
    exact (Qinv.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_eq
        (by rw [complexControlEquiv.norm_map]))

end Papers.arxiv_2204_03292
end
