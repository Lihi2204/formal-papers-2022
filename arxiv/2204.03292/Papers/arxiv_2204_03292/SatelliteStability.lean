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

public import Papers.arxiv_2204_03292.BeamSensitivityBounds

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic

/-!
# Exponential Stability and Imaginary-Axis Resolvent of the Coupled Satellite Model

Formalizes Lemma 3.3,
Theorem 3.1, and Lemma 4.2 of Govindaraj, Humaloja, and Paunonen
(`arXiv:2204.03292`) under standard Lean axioms:
* `satelliteSchurInv`: Schur-complement inverse `S(iω) = (iω I + B_c P_b(iω) C_c)⁻¹`.
* `satelliteResolventBlockCLM`: explicit `2 × 2` block formula for `R(iω, A)`.
* `satelliteA_imag_mem_resolventSet`: `iℝ ⊆ ρ(A)` (Lemma 3.3).
* `satelliteA_imag_resolvent_bounded` & `satelliteSemigroup_isUniformlyExponentiallyStable`:
  uniform imaginary-axis resolvent boundedness and uniform exponential stability of the coupled
  satellite contraction semigroup `T(t)` (Theorem 3.1).
* `satelliteTransferCLM_eq_schur` & `satelliteTransferCLM_bijective`: `P(iω) = C_c S(iω) B_c`
  and its bijectivity for all `ω ∈ ℝ` (Lemma 4.2).

## Source correspondence

* `GovHum22-updated.tex`:
  - Section 3, Theorem 3.1 (, lines 523–528, 1355–1371).
  - Section 3, Lemma 3.3 & Remark (, , ,
    , , lines 697–759).
  - Section 4, Lemma 4.2 (lines 1425–1437).

## Formalization Notes

None.
-/

public section
noncomputable section

open Complex Filter OperatorSemigroup Set TauCeti TauCeti.Semigroups WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2204_03292

local notation "ℂ₂[" E "]" => WithLp 2 (Complexification E)

/-! ### 1. Product Projections on `ℂ₂[SatelliteSpace p]` -/

private def satFstCLM (p : SatelliteConstants) : SatelliteSpace p →L[ℝ] BeamSpace p :=
  (ContinuousLinearMap.fst ℝ (BeamSpace p) (RigidBodySpace p)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p) (RigidBodySpace p)).toContinuousLinearMap

private def satSndCLM (p : SatelliteConstants) : SatelliteSpace p →L[ℝ] RigidBodySpace p :=
  (ContinuousLinearMap.snd ℝ (BeamSpace p) (RigidBodySpace p)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p) (RigidBodySpace p)).toContinuousLinearMap

private def satInlCLM (p : SatelliteConstants) : BeamSpace p →L[ℝ] SatelliteSpace p :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p)
      (RigidBodySpace p)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (BeamSpace p)).prod (0 : BeamSpace p →L[ℝ] RigidBodySpace p))

private def satInrCLM (p : SatelliteConstants) : RigidBodySpace p →L[ℝ] SatelliteSpace p :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (BeamSpace p)
      (RigidBodySpace p)).symm.toContinuousLinearMap.comp
    ((0 : RigidBodySpace p →L[ℝ] BeamSpace p).prod (ContinuousLinearMap.id ℝ (RigidBodySpace p)))

private def satFstC (p : SatelliteConstants) : ℂ₂[SatelliteSpace p] →L[ℂ] ℂ₂[BeamSpace p] :=
  (satFstCLM p).complexifyL2

private def satSndC (p : SatelliteConstants) : ℂ₂[SatelliteSpace p] →L[ℂ] ℂ₂[RigidBodySpace p] :=
  (satSndCLM p).complexifyL2

private def satInlC (p : SatelliteConstants) : ℂ₂[BeamSpace p] →L[ℂ] ℂ₂[SatelliteSpace p] :=
  (satInlCLM p).complexifyL2

private def satInrC (p : SatelliteConstants) : ℂ₂[RigidBodySpace p] →L[ℂ] ℂ₂[SatelliteSpace p] :=
  (satInrCLM p).complexifyL2

@[simp] private lemma satFstC_re (p : SatelliteConstants) (z : ℂ₂[SatelliteSpace p]) :
    (satFstC p z).ofLp.re = z.ofLp.re.fst := by
  simp [satFstC, satFstCLM, ContinuousLinearMap.ofLp_complexifyL2_apply]

@[simp] private lemma satFstC_im (p : SatelliteConstants) (z : ℂ₂[SatelliteSpace p]) :
    (satFstC p z).ofLp.im = z.ofLp.im.fst := by
  simp [satFstC, satFstCLM, ContinuousLinearMap.ofLp_complexifyL2_apply]

@[simp] private lemma satSndC_re (p : SatelliteConstants) (z : ℂ₂[SatelliteSpace p]) :
    (satSndC p z).ofLp.re = z.ofLp.re.snd := by
  simp [satSndC, satSndCLM, ContinuousLinearMap.ofLp_complexifyL2_apply]

@[simp] private lemma satSndC_im (p : SatelliteConstants) (z : ℂ₂[SatelliteSpace p]) :
    (satSndC p z).ofLp.im = z.ofLp.im.snd := by
  simp [satSndC, satSndCLM, ContinuousLinearMap.ofLp_complexifyL2_apply]

@[simp] private lemma satFstC_inlC (p : SatelliteConstants) (x : ℂ₂[BeamSpace p]) :
    satFstC p (satInlC p x) = x := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [satFstC, satInlC, satFstCLM, satInlCLM, ContinuousLinearMap.ofLp_complexifyL2_apply]

@[simp] private lemma satFstC_inrC (p : SatelliteConstants) (y : ℂ₂[RigidBodySpace p]) :
    satFstC p (satInrC p y) = 0 := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [satFstC, satInrC, satFstCLM, satInrCLM, ContinuousLinearMap.ofLp_complexifyL2_apply]

@[simp] private lemma satSndC_inlC (p : SatelliteConstants) (x : ℂ₂[BeamSpace p]) :
    satSndC p (satInlC p x) = 0 := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [satSndC, satInlC, satSndCLM, satInlCLM, ContinuousLinearMap.ofLp_complexifyL2_apply]

@[simp] private lemma satSndC_inrC (p : SatelliteConstants) (y : ℂ₂[RigidBodySpace p]) :
    satSndC p (satInrC p y) = y := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [satSndC, satInrC, satSndCLM, satInrCLM, ContinuousLinearMap.ofLp_complexifyL2_apply]

private lemma satInlC_fst_add_inrC_snd (p : SatelliteConstants) (z : ℂ₂[SatelliteSpace p]) :
    satInlC p (satFstC p z) + satInrC p (satSndC p z) = z := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    (apply ofLp_injective 2; ext <;>
      simp [satInlC, satInrC, satFstC, satSndC, satInlCLM, satInrCLM, satFstCLM, satSndCLM,
        ContinuousLinearMap.ofLp_complexifyL2_apply])

private lemma satB_complexifyL2_eq (p : SatelliteConstants) (u : ℂ₂[ControlSpace]) :
    (satelliteB p).complexifyL2 u = satInrC p ((rigidBodyB p).complexifyL2 u) := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    (apply ofLp_injective 2; ext <;>
      simp [satInrC, satInrCLM, ContinuousLinearMap.ofLp_complexifyL2_apply])

private lemma satC_complexifyL2_eq (p : SatelliteConstants) (z : ℂ₂[SatelliteSpace p]) :
    (satelliteC p).complexifyL2 z = (rigidBodyC p).complexifyL2 (satSndC p z) := by
  refine ofLp_injective 2 (Complexification.ext ?_ ?_) <;>
    simp [satSndC, satSndCLM, ContinuousLinearMap.ofLp_complexifyL2_apply]

private lemma norm_satFstC_le_one (p : SatelliteConstants) : ‖satFstC p‖ ≤ 1 := by
  rw [satFstC, ContinuousLinearMap.norm_complexifyL2]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hf : satFstCLM p x = x.fst := rfl
  exact le_of_sq_le_sq
    (by rw [hf, satelliteSpace_norm_sq]; linarith [sq_nonneg ‖x.snd‖]) (norm_nonneg x)

private lemma norm_satSndC_le_one (p : SatelliteConstants) : ‖satSndC p‖ ≤ 1 := by
  rw [satSndC, ContinuousLinearMap.norm_complexifyL2]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hs : satSndCLM p x = x.snd := rfl
  exact le_of_sq_le_sq
    (by rw [hs, satelliteSpace_norm_sq]; linarith [sq_nonneg ‖x.fst‖]) (norm_nonneg x)

private lemma norm_satInlC_le_one (p : SatelliteConstants) : ‖satInlC p‖ ≤ 1 := by
  rw [satInlC, ContinuousLinearMap.norm_complexifyL2]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact le_of_sq_le_sq
    (by
      rw [satelliteSpace_norm_sq]
      change ‖x‖ ^ 2 + ‖(0 : RigidBodySpace p)‖ ^ 2 ≤ ‖x‖ ^ 2
      simp)
    (norm_nonneg x)

private lemma norm_satInrC_le_one (p : SatelliteConstants) : ‖satInrC p‖ ≤ 1 := by
  rw [satInrC, ContinuousLinearMap.norm_complexifyL2]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact le_of_sq_le_sq
    (by
      rw [satelliteSpace_norm_sq]
      change ‖(0 : BeamSpace p)‖ ^ 2 + ‖x‖ ^ 2 ≤ ‖x‖ ^ 2
      simp)
    (norm_nonneg x)

/-! ### 2. Schur-Complement Inverse `S(iω) = (iω I + B_c P_b(iω) C_c)⁻¹` -/

private def complexClmInvOfBijective {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : ℂ₂[V] →L[ℂ] ℂ₂[V]) (hT : Function.Bijective T) :
    ℂ₂[V] →L[ℂ] ℂ₂[V] := by
  have : Module.Finite ℝ ℂ₂[V] :=
    Module.Finite.equiv (WithLp.complexificationEquivProd V).symm.toLinearEquiv
  have : FiniteDimensional ℂ ℂ₂[V] := Module.Finite.of_restrictScalars_finite ℝ ℂ ℂ₂[V]
  exact
    (LinearEquiv.ofBijective T.toLinearMap hT).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma complexClmInvOfBijective_right {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (T : ℂ₂[V] →L[ℂ] ℂ₂[V])
    (hT : Function.Bijective T) :
    T.comp (complexClmInvOfBijective T hT) = ContinuousLinearMap.id ℂ ℂ₂[V] := by
  have : Module.Finite ℝ ℂ₂[V] :=
    Module.Finite.equiv (WithLp.complexificationEquivProd V).symm.toLinearEquiv
  have : FiniteDimensional ℂ ℂ₂[V] := Module.Finite.of_restrictScalars_finite ℝ ℂ ℂ₂[V]
  ext v
  exact (LinearEquiv.ofBijective T.toLinearMap hT).apply_symm_apply v

private lemma complexClmInvOfBijective_left {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (T : ℂ₂[V] →L[ℂ] ℂ₂[V])
    (hT : Function.Bijective T) :
    (complexClmInvOfBijective T hT).comp T = ContinuousLinearMap.id ℂ ℂ₂[V] := by
  have : Module.Finite ℝ ℂ₂[V] :=
    Module.Finite.equiv (WithLp.complexificationEquivProd V).symm.toLinearEquiv
  have : FiniteDimensional ℂ ℂ₂[V] := Module.Finite.of_restrictScalars_finite ℝ ℂ ℂ₂[V]
  ext v
  exact (LinearEquiv.ofBijective T.toLinearMap hT).symm_apply_apply v

private def complexSensitivityInv (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace] :=
  complexClmInvOfBijective
    (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
      ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp (rigidBodyComplexTransferCLM p ω))
    (id_add_beamBCS_transfer_comp_rigidBody_bijective p hω)

private lemma complexSensitivityInv_right (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
        ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
          (rigidBodyComplexTransferCLM p ω)).comp (complexSensitivityInv p hω) =
      ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] :=
  complexClmInvOfBijective_right _ (id_add_beamBCS_transfer_comp_rigidBody_bijective p hω)

private lemma complexSensitivityInv_left (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    (complexSensitivityInv p hω).comp (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
        ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
          (rigidBodyComplexTransferCLM p ω)) =
      ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] :=
  complexClmInvOfBijective_left _ (id_add_beamBCS_transfer_comp_rigidBody_bijective p hω)

private lemma beamTransfer_comm_rigidBodyTransfer (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp (rigidBodyComplexTransferCLM p ω) =
      (rigidBodyComplexTransferCLM p ω).comp ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)) := by
  have hpb (u : ℂ₂[ControlSpace]) :
      (beamBCS p).transferCLM (imag_mem_beamBCS p ω) u =
        complexControlEquiv.symm (beamTransferDiagCLM p ω (complexControlEquiv u)) := by
    have h := congrArg complexControlEquiv.symm
      (beamBCS_transferCLM_eq p ω (complexControlEquiv u))
    simpa [complexControlEquiv.symm_apply_apply] using h
  have hpc (u : ℂ₂[ControlSpace]) :
      rigidBodyComplexTransferCLM p ω u =
        complexControlEquiv.symm (rigidBodyTransferCLM p ω (complexControlEquiv u)) := by
    have h := congrArg complexControlEquiv.symm
      (rigidBodyComplexTransferCLM_eq p hω (complexControlEquiv u))
    simpa [complexControlEquiv.symm_apply_apply] using h
  ext u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hpc, hpb,
    complexControlEquiv.apply_symm_apply, hpb, hpc, complexControlEquiv.apply_symm_apply]
  congr 1
  rw [beamTransferDiagCLM_of_ne_zero p hω]
  apply ofLp_injective 2; ext i; fin_cases i <;> simp <;> ring

private lemma rigidBodyB_complexifyL2_bijective (p : SatelliteConstants) :
    Function.Bijective (rigidBodyB p).complexifyL2 := by
  let invB := ((rigidBodyBEquiv p).symm : RigidBodySpace p →L[ℝ] ControlSpace).complexifyL2
  have hR : (rigidBodyB p).complexifyL2.comp invB = ContinuousLinearMap.id ℂ _ := by
    rw [← ContinuousLinearMap.complexifyL2_comp, ← ContinuousLinearMap.complexifyL2_id]
    congr 1
    exact ContinuousLinearMap.ext fun x ↦ by
      change rigidBodyB p ((rigidBodyBEquiv p).symm x) = x
      rw [← rigidBodyBEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hL : invB.comp (rigidBodyB p).complexifyL2 = ContinuousLinearMap.id ℂ _ := by
    rw [← ContinuousLinearMap.complexifyL2_comp, ← ContinuousLinearMap.complexifyL2_id]
    congr 1
    exact ContinuousLinearMap.ext fun x ↦ by
      change (rigidBodyBEquiv p).symm (rigidBodyB p x) = x
      rw [← rigidBodyBEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨fun u v h ↦ by
      have hu := congrArg (fun T : ℂ₂[ControlSpace] →L[ℂ] _ ↦ T u) hL
      have hv := congrArg (fun T : ℂ₂[ControlSpace] →L[ℂ] _ ↦ T v) hL
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      rw [← hu, ← hv, h],
    fun y ↦ ⟨invB y, by
      have hy := congrArg (fun T : ℂ₂[RigidBodySpace p] →L[ℂ] _ ↦ T y) hR
      simpa using hy⟩⟩

private lemma rigidBodyC_complexifyL2_bijective (p : SatelliteConstants) :
    Function.Bijective (rigidBodyC p).complexifyL2 := by
  let invC := ((rigidBodyCEquiv p).symm : ControlSpace →L[ℝ] RigidBodySpace p).complexifyL2
  have hR : (rigidBodyC p).complexifyL2.comp invC = ContinuousLinearMap.id ℂ _ := by
    rw [← ContinuousLinearMap.complexifyL2_comp, ← ContinuousLinearMap.complexifyL2_id]
    congr 1
    exact ContinuousLinearMap.ext fun x ↦ by
      change rigidBodyC p ((rigidBodyCEquiv p).symm x) = x
      rw [← rigidBodyCEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hL : invC.comp (rigidBodyC p).complexifyL2 = ContinuousLinearMap.id ℂ _ := by
    rw [← ContinuousLinearMap.complexifyL2_comp, ← ContinuousLinearMap.complexifyL2_id]
    congr 1
    exact ContinuousLinearMap.ext fun x ↦ by
      change (rigidBodyCEquiv p).symm (rigidBodyC p x) = x
      rw [← rigidBodyCEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]
  exact ⟨fun u v h ↦ by
      have hu := congrArg (fun T : ℂ₂[RigidBodySpace p] →L[ℂ] _ ↦ T u) hL
      have hv := congrArg (fun T : ℂ₂[RigidBodySpace p] →L[ℂ] _ ↦ T v) hL
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      rw [← hu, ← hv, h],
    fun y ↦ ⟨invC y, by
      have hy := congrArg (fun T : ℂ₂[ControlSpace] →L[ℂ] _ ↦ T y) hR
      simpa using hy⟩⟩

/-- Schur-complement inverse operator
`S(iω) = [iω I_{X_c} + B_c P_b(iω) C_c]⁻¹ : ℂ₂[X_c] →L[ℂ] ℂ₂[X_c]` defined by `\eqref{schcom}`. -/
def satelliteSchurInv (p : SatelliteConstants) (ω : ℝ) :
    ℂ₂[RigidBodySpace p] →L[ℂ] ℂ₂[RigidBodySpace p] :=
  if hω : ω = 0 then
    complexClmInvOfBijective
      ((rigidBodyB p).complexifyL2.comp
        (((beamBCS p).transferCLM (imag_mem_beamBCS p 0)).comp (rigidBodyC p).complexifyL2))
      ((rigidBodyB_complexifyL2_bijective p).comp
        ((beamBCS_transferCLM_zero_bijective p).comp (rigidBodyC_complexifyL2_bijective p)))
  else
    (1 / ((ω : ℂ) * Complex.I)) • ContinuousLinearMap.id ℂ ℂ₂[RigidBodySpace p] +
      (1 / ((ω : ℂ) ^ 2)) • ((rigidBodyB p).complexifyL2.comp
        (((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
          ((complexSensitivityInv p hω).comp (rigidBodyC p).complexifyL2)))

private lemma rigidBodyComplexTransferCLM_eq_comp (p : SatelliteConstants) {ω : ℝ} (hω : ω ≠ 0) :
    rigidBodyComplexTransferCLM p ω =
      (1 / ((ω : ℂ) * Complex.I)) •
        ((rigidBodyC p).complexifyL2.comp (rigidBodyB p).complexifyL2) := by
  have hc : (1 / ((ω : ℂ) * Complex.I)) = ((-ω⁻¹ : ℝ) : ℂ) * Complex.I := by
    rw [one_div, mul_inv_rev, Complex.inv_I, Complex.ofReal_neg, Complex.ofReal_inv]; ring
  have hm : (1 / (p.m : ℂ)) = ((p.m⁻¹ : ℝ) : ℂ) := by rw [one_div, Complex.ofReal_inv]
  have hIm : (1 / (p.inertia : ℂ)) = ((p.inertia⁻¹ : ℝ) : ℂ) := by
    rw [one_div, Complex.ofReal_inv]
  ext u
  have heq := congrArg complexControlEquiv.symm
    (rigidBodyComplexTransferCLM_eq p hω (complexControlEquiv u))
  rw [complexControlEquiv.symm_apply_apply, complexControlEquiv.symm_apply_apply] at heq
  rw [heq]
  apply complexControlEquiv.injective
  rw [complexControlEquiv.apply_symm_apply]
  apply ofLp_injective 2; ext i; fin_cases i
  · simp only [Fin.zero_eta]
    rw [rigidBodyTransferCLM_zero, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, complexControlEquiv_apply_zero,
      complexControlEquiv_apply_zero, hc, hm]
    simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
      rigidBodyC_zero, rigidBodyB_linVel]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add] <;>
      ring
  · simp only [Fin.mk_one]
    rw [rigidBodyTransferCLM_one, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, complexControlEquiv_apply_one,
      complexControlEquiv_apply_one, hc, hIm]
    simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
      rigidBodyC_one, rigidBodyB_angVel]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add] <;>
      ring

theorem satelliteSchurInv_right_inv (p : SatelliteConstants) (ω : ℝ) :
    (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[RigidBodySpace p] +
        (rigidBodyB p).complexifyL2.comp
          (((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
            (rigidBodyC p).complexifyL2)).comp (satelliteSchurInv p ω) =
      ContinuousLinearMap.id ℂ ℂ₂[RigidBodySpace p] := by
  by_cases hω : ω = 0
  · subst hω
    dsimp only [satelliteSchurInv]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    simp only [Complex.ofReal_zero, zero_mul, zero_smul, zero_add]
    exact complexClmInvOfBijective_right _ _
  · dsimp only [satelliteSchurInv]
    rw [dite_eq_right_of_eq_false (eq_false hω)]
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hiω : ((ω : ℂ) * Complex.I) ≠ 0 := mul_ne_zero hωc Complex.I_ne_zero
    let Pb := (beamBCS p).transferCLM (imag_mem_beamBCS p ω)
    let Pc := rigidBodyComplexTransferCLM p ω
    let Bc := (rigidBodyB p).complexifyL2
    let Cc := (rigidBodyC p).complexifyL2
    let Qinv := complexSensitivityInv p hω
    have hQ : (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + Pb.comp Pc).comp Qinv =
        ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] := complexSensitivityInv_right p hω
    have hcomm : Pb.comp Pc = Pc.comp Pb := beamTransfer_comm_rigidBodyTransfer p hω
    have hmid : Pb - Pb.comp Qinv - (Pb.comp Pc).comp (Pb.comp Qinv) = 0 := by
      have hcommQ : (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + Pb.comp Pc).comp Pb =
          Pb.comp (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + Pb.comp Pc) := by
        ext u
        simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, add_apply,
          ContinuousLinearMap.comp_apply]
        congr 1
        exact congrArg (fun T : ℂ₂[ControlSpace] →L[ℂ] _ ↦ Pb (T u)) hcomm.symm
      have h1 : Pb.comp Qinv + (Pb.comp Pc).comp (Pb.comp Qinv) = Pb := by
        calc Pb.comp Qinv + (Pb.comp Pc).comp (Pb.comp Qinv)
            = ((ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + Pb.comp Pc).comp Pb).comp Qinv := by
              ext u; simp [ContinuousLinearMap.comp_apply]
          _ = (Pb.comp (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + Pb.comp Pc)).comp Qinv := by
              rw [hcommQ]
          _ = Pb.comp ((ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + Pb.comp Pc).comp Qinv) := by
              ext u; simp [ContinuousLinearMap.comp_apply]
          _ = Pb := by rw [hQ, ContinuousLinearMap.comp_id]
      rw [sub_sub, h1, sub_self]
    have hcoef1 : (1 / ((ω : ℂ) * Complex.I)) * ((ω : ℂ) * Complex.I) = 1 :=
      one_div_mul_cancel hiω
    have hcoef2 : (1 / (ω : ℂ) ^ 2) * ((ω : ℂ) * Complex.I) = -(1 / ((ω : ℂ) * Complex.I)) := by
      field_simp [Complex.I_ne_zero, hωc]; rw [Complex.I_sq]
    have hcoef3 : (1 / (ω : ℂ) ^ 2) =
        -(1 / ((ω : ℂ) * Complex.I)) * (1 / ((ω : ℂ) * Complex.I)) := by
      field_simp [Complex.I_ne_zero, hωc]; rw [Complex.I_sq]
    have hPc_eq : ∀ u : ℂ₂[ControlSpace],
        (1 / (ω : ℂ) ^ 2) • Cc (Bc u) = -(1 / ((ω : ℂ) * Complex.I)) • Pc u := fun u ↦ by
      have hr := congrArg (fun T : ℂ₂[ControlSpace] →L[ℂ] _ ↦ T u)
        (rigidBodyComplexTransferCLM_eq_comp p hω)
      simp only [smul_apply, ContinuousLinearMap.comp_apply] at hr
      rw [hr, hcoef3, smul_smul]
    ext x
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, smul_add, smul_smul]
    rw [hcoef1, one_smul, hcoef2]
    change x + (1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Cc x)) +
        (-(1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Qinv (Cc x))) +
          (1 / (ω : ℂ) ^ 2) • Bc (Pb (Cc (Bc (Pb (Qinv (Cc x))))))) = x
    have hCcBc_eq : (1 / (ω : ℂ) ^ 2) • Bc (Pb (Cc (Bc (Pb (Qinv (Cc x)))))) =
        -(1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Pc (Pb (Qinv (Cc x))))) := by
      rw [← map_smul Bc, ← map_smul Pb, hPc_eq, map_smul, map_smul]
    rw [hCcBc_eq]
    have hmid_x := congrArg (fun T : ℂ₂[ControlSpace] →L[ℂ] _ ↦
      (1 / ((ω : ℂ) * Complex.I)) • Bc (T (Cc x))) hmid
    simp only [sub_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, smul_zero,
      map_sub, smul_sub] at hmid_x
    have hzero : (1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Cc x)) +
        (-(1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Qinv (Cc x))) +
          -(1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Pc (Pb (Qinv (Cc x)))))) = 0 := by
      rw [neg_smul, neg_smul]
      convert hmid_x using 1; abel
    rw [add_assoc x, hzero, add_zero]

theorem satelliteSchurInv_left_inv (p : SatelliteConstants) (ω : ℝ) :
    (satelliteSchurInv p ω).comp
        (((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[RigidBodySpace p] +
          (rigidBodyB p).complexifyL2.comp
            (((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
              (rigidBodyC p).complexifyL2)) =
      ContinuousLinearMap.id ℂ ℂ₂[RigidBodySpace p] := by
  by_cases hω : ω = 0
  · subst hω
    dsimp only [satelliteSchurInv]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    simp only [Complex.ofReal_zero, zero_mul, zero_smul, zero_add]
    exact complexClmInvOfBijective_left _ _
  · dsimp only [satelliteSchurInv]
    rw [dite_eq_right_of_eq_false (eq_false hω)]
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hiω : ((ω : ℂ) * Complex.I) ≠ 0 := mul_ne_zero hωc Complex.I_ne_zero
    let Pb := (beamBCS p).transferCLM (imag_mem_beamBCS p ω)
    let Pc := rigidBodyComplexTransferCLM p ω
    let Bc := (rigidBodyB p).complexifyL2
    let Cc := (rigidBodyC p).complexifyL2
    let Qinv := complexSensitivityInv p hω
    have hQ : Qinv.comp (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + Pb.comp Pc) =
        ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] := complexSensitivityInv_left p hω
    have hcomm : Pb.comp Pc = Pc.comp Pb := beamTransfer_comm_rigidBodyTransfer p hω
    have hmid : Pb - Pb.comp Qinv - ((Pb.comp Qinv).comp Pc).comp Pb = 0 := by
      have h1 : Pb.comp Qinv + ((Pb.comp Qinv).comp Pc).comp Pb = Pb := by
        calc Pb.comp Qinv + ((Pb.comp Qinv).comp Pc).comp Pb
            = Pb.comp Qinv + (Pb.comp Qinv).comp (Pc.comp Pb) := by
              ext u; simp [ContinuousLinearMap.comp_apply]
          _ = Pb.comp Qinv + (Pb.comp Qinv).comp (Pb.comp Pc) := by rw [← hcomm]
          _ = Pb.comp (Qinv.comp (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] + Pb.comp Pc)) := by
              ext u; simp [ContinuousLinearMap.comp_apply]
          _ = Pb := by rw [hQ, ContinuousLinearMap.comp_id]
      rw [sub_sub, h1, sub_self]
    have hcoef1 : ((ω : ℂ) * Complex.I) * (1 / ((ω : ℂ) * Complex.I)) = 1 :=
      mul_one_div_cancel hiω
    have hcoef2 : ((ω : ℂ) * Complex.I) * (1 / (ω : ℂ) ^ 2) = -(1 / ((ω : ℂ) * Complex.I)) := by
      field_simp [Complex.I_ne_zero, hωc]; rw [Complex.I_sq]
    have hcoef3 : (1 / (ω : ℂ) ^ 2) =
        -(1 / ((ω : ℂ) * Complex.I)) * (1 / ((ω : ℂ) * Complex.I)) := by
      field_simp [Complex.I_ne_zero, hωc]; rw [Complex.I_sq]
    have hPc_eq : ∀ u : ℂ₂[ControlSpace],
        (1 / (ω : ℂ) ^ 2) • Cc (Bc u) = -(1 / ((ω : ℂ) * Complex.I)) • Pc u := fun u ↦ by
      have hr := congrArg (fun T : ℂ₂[ControlSpace] →L[ℂ] _ ↦ T u)
        (rigidBodyComplexTransferCLM_eq_comp p hω)
      simp only [smul_apply, ContinuousLinearMap.comp_apply] at hr
      rw [hr, hcoef3, smul_smul]
    ext x
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, smul_add, smul_smul]
    rw [hcoef1, one_smul, hcoef2]
    change (x + -(1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Qinv (Cc x)))) +
        ((1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Cc x)) +
          (1 / (ω : ℂ) ^ 2) • Bc (Pb (Qinv (Cc (Bc (Pb (Cc x))))))) = x
    have hCcBc_eq : (1 / (ω : ℂ) ^ 2) • Bc (Pb (Qinv (Cc (Bc (Pb (Cc x)))))) =
        -(1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Qinv (Pc (Pb (Cc x))))) := by
      rw [← map_smul Bc, ← map_smul Pb, ← map_smul Qinv, hPc_eq, map_smul, map_smul, map_smul]
    rw [hCcBc_eq]
    have hmid_x := congrArg (fun T : ℂ₂[ControlSpace] →L[ℂ] _ ↦
      (1 / ((ω : ℂ) * Complex.I)) • Bc (T (Cc x))) hmid
    simp only [sub_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero, smul_zero,
      map_sub, smul_sub] at hmid_x
    have hzero : -(1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Qinv (Cc x))) +
        ((1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Cc x)) +
          -(1 / ((ω : ℂ) * Complex.I)) • Bc (Pb (Qinv (Pc (Pb (Cc x)))))) = 0 := by
      rw [neg_smul, neg_smul]
      convert hmid_x using 1; abel
    rw [add_assoc x, hzero, add_zero]

theorem satelliteSchurInv_bijective (p : SatelliteConstants) (ω : ℝ) :
    Function.Bijective (satelliteSchurInv p ω) := by
  let T := ((ω : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ₂[RigidBodySpace p] +
    (rigidBodyB p).complexifyL2.comp
      (((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp (rigidBodyC p).complexifyL2)
  have hR := satelliteSchurInv_right_inv p ω
  have hL := satelliteSchurInv_left_inv p ω
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨T y, ?_⟩⟩
  · have hx := congrArg (fun M : ℂ₂[RigidBodySpace p] →L[ℂ] _ ↦ M x) hR
    have hy := congrArg (fun M : ℂ₂[RigidBodySpace p] →L[ℂ] _ ↦ M y) hR
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, ← hy, h]
  · exact congrArg (fun M : ℂ₂[RigidBodySpace p] →L[ℂ] _ ↦ M y) hL

theorem satelliteSchurInv_high_freq_bound (p : SatelliteConstants) :
    ∃ Ω > 0, ∃ K_S > 0, ∀ ω : ℝ, Ω ≤ |ω| →
      ‖satelliteSchurInv p ω‖ ≤ K_S / |ω| := by
  obtain ⟨M, hM, hPb⟩ := beamBCS_transferCLM_bound p
  obtain ⟨ω₀, hω₀, M_tilde, hMt, hSens⟩ := id_add_beamBCS_transfer_comp_rigidBody_inv_bound p
  set Ω : ℝ := max ω₀ 1
  set K_S : ℝ := 1 + 2 * ‖(rigidBodyB p).complexifyL2‖ * M * M_tilde *
    ‖(rigidBodyC p).complexifyL2‖
  refine ⟨Ω, by positivity, K_S, by positivity, fun ω hω ↦ ?_⟩
  have hω_one : 1 ≤ |ω| := (le_max_right ω₀ 1).trans hω
  have hω₀_le : ω₀ ≤ |ω| := (le_max_left ω₀ 1).trans hω
  have hω_ne : ω ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hω_one)
  have hω_pos : 0 < |ω| := abs_pos.mpr hω_ne
  obtain ⟨S_inv, hSR, _, hS_norm⟩ := hSens ω hω₀_le
  have hQ_eq : complexSensitivityInv p hω_ne = S_inv := by
    have hL := complexSensitivityInv_left p hω_ne
    calc complexSensitivityInv p hω_ne
        = (complexSensitivityInv p hω_ne).comp (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace]) := by
          ext; simp
      _ = (complexSensitivityInv p hω_ne).comp ((ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
            ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
              (rigidBodyComplexTransferCLM p ω)).comp S_inv) := by
          rw [hSR]
      _ = ((complexSensitivityInv p hω_ne).comp (ContinuousLinearMap.id ℂ ℂ₂[ControlSpace] +
            ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
              (rigidBodyComplexTransferCLM p ω))).comp S_inv := by
          ext; simp [ContinuousLinearMap.comp_apply]
      _ = S_inv := by rw [hL]; ext; simp
  dsimp only [satelliteSchurInv]
  rw [dite_eq_right_of_eq_false (eq_false hω_ne)]
  have hn1 : ‖(1 / ((ω : ℂ) * Complex.I)) •
      ContinuousLinearMap.id ℂ ℂ₂[RigidBodySpace p]‖ ≤ 1 / |ω| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, norm_div, norm_one,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hn2_coef : ‖(1 / (ω : ℂ) ^ 2)‖ = 1 / |ω| ^ 2 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hPb_le : ‖(beamBCS p).transferCLM (imag_mem_beamBCS p ω)‖ ≤ 2 * M * |ω| := by
    have h1 := hPb ω
    have h2 : |ω| + 1 ≤ 2 * |ω| := by linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hM.le).trans_eq (by ring))
  have hn2 : ‖(1 / (ω : ℂ) ^ 2) • ((rigidBodyB p).complexifyL2.comp
      (((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
        ((complexSensitivityInv p hω_ne).comp (rigidBodyC p).complexifyL2)))‖ ≤
      (2 * ‖(rigidBodyB p).complexifyL2‖ * M * M_tilde * ‖(rigidBodyC p).complexifyL2‖) / |ω| := by
    rw [hQ_eq]
    have hcomp : ‖(rigidBodyB p).complexifyL2.comp
        (((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
          (S_inv.comp (rigidBodyC p).complexifyL2))‖ ≤
        ‖(rigidBodyB p).complexifyL2‖ * (2 * M * |ω| * (M_tilde *
          ‖(rigidBodyC p).complexifyL2‖)) := by
      refine ((rigidBodyB p).complexifyL2.opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _))
      refine (((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).opNorm_comp_le _).trans
        (mul_le_mul hPb_le ((S_inv.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_right hS_norm (ContinuousLinearMap.opNorm_nonneg _)))
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [hn2_coef]
    calc (1 / |ω| ^ 2) * ‖(rigidBodyB p).complexifyL2.comp
            (((beamBCS p).transferCLM (imag_mem_beamBCS p ω)).comp
              (S_inv.comp (rigidBodyC p).complexifyL2))‖
        ≤ (1 / |ω| ^ 2) * (‖(rigidBodyB p).complexifyL2‖ * (2 * M * |ω| * (M_tilde *
            ‖(rigidBodyC p).complexifyL2‖))) := mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = (2 * ‖(rigidBodyB p).complexifyL2‖ * M * M_tilde *
            ‖(rigidBodyC p).complexifyL2‖) / |ω| := by field_simp [hω_pos.ne']
  refine (norm_add_le _ _).trans ((add_le_add hn1 hn2).trans_eq ?_)
  dsimp only [K_S]; ring

/-! ### 3. Block Resolvent of `A` and Lemma 3.3 -/

/-- `(1, 1)` block `R₁₁(iω) = R(iω, A_b) - D_b(iω) C_c S(iω) B_c C_b R(iω, A_b)` of
`\eqref{subreseqn}`. -/
def satelliteRes11 (p : SatelliteConstants) (ω : ℝ) : ℂ₂[BeamSpace p] →L[ℂ] ℂ₂[BeamSpace p] :=
  (beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I) -
    ((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)).comp
      ((rigidBodyC p).complexifyL2.comp ((satelliteSchurInv p ω).comp
        ((rigidBodyB p).complexifyL2.comp (beamClampedObsResolventCLM p ω))))

/-- `(1, 2)` block `R₁₂(iω) = D_b(iω) C_c S(iω)` of `\eqref{subreseqn}`. -/
def satelliteRes12 (p : SatelliteConstants) (ω : ℝ) :
    ℂ₂[RigidBodySpace p] →L[ℂ] ℂ₂[BeamSpace p] :=
  ((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)).comp
    ((rigidBodyC p).complexifyL2.comp (satelliteSchurInv p ω))

/-- `(2, 1)` block `R₂₁(iω) = -S(iω) B_c C_b R(iω, A_b)` of `\eqref{subreseqn}`. -/
def satelliteRes21 (p : SatelliteConstants) (ω : ℝ) :
    ℂ₂[BeamSpace p] →L[ℂ] ℂ₂[RigidBodySpace p] :=
  -((satelliteSchurInv p ω).comp
    ((rigidBodyB p).complexifyL2.comp (beamClampedObsResolventCLM p ω)))

/-- `(2, 2)` block `R₂₂(iω) = S(iω)` of `\eqref{subreseqn}`. -/
def satelliteRes22 (p : SatelliteConstants) (ω : ℝ) :
    ℂ₂[RigidBodySpace p] →L[ℂ] ℂ₂[RigidBodySpace p] :=
  satelliteSchurInv p ω

/-- Explicit `2 × 2` block operator `[[R₁₁(iω), R₁₂(iω)], [R₂₁(iω), R₂₂(iω)]]` from
`\eqref{reseqn}`. -/
def satelliteResolventBlockCLM (p : SatelliteConstants) (ω : ℝ) :
    ℂ₂[SatelliteSpace p] →L[ℂ] ℂ₂[SatelliteSpace p] :=
  (satInlC p).comp ((satelliteRes11 p ω).comp (satFstC p) + (satelliteRes12 p ω).comp (satSndC p)) +
    (satInrC p).comp ((satelliteRes21 p ω).comp (satFstC p) + (satelliteRes22 p ω).comp (satSndC p))

private lemma beamObsOp_add_resolvent_boundarySolution (p : SatelliteConstants) (ω : ℝ)
    (f_b : ℂ₂[BeamSpace p]) (u : ℂ₂[ControlSpace])
    (hx_b : (beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I) f_b +
        (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u ∈
      (beamBCS p).sysOp.complexifyL2.domain) :
    let x_b := (beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I) f_b +
      (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
    let hre : x_b.ofLp.re ∈ (beamSysOp p).domain :=
      (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hx_b).1
    let him : x_b.ofLp.im ∈ (beamSysOp p).domain :=
      (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hx_b).2
    toLp 2 (⟨beamObsOp p ⟨x_b.ofLp.re, hre⟩, beamObsOp p ⟨x_b.ofLp.im, him⟩⟩ :
        Complexification ControlSpace) =
      beamClampedObsResolventCLM p ω f_b + (beamBCS p).transferCLM (imag_mem_beamBCS p ω) u := by
  intro x_b hre him
  let x₁ := (beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I) f_b
  let x₂ := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u
  have hx1_cl := LinearPMap.resolvent_mem_domain (imag_mem_beamBCS p ω) f_b
  have hx1_sys := (beamBCS p).clampedOp_complexifyL2_domain_le hx1_cl
  have hx2_sys := (beamBCS p).boundarySolutionCLM_mem_domain (imag_mem_beamBCS p ω) u
  have hx1_re : x₁.ofLp.re ∈ (beamSysOp p).domain :=
    (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hx1_sys).1
  have hx1_im : x₁.ofLp.im ∈ (beamSysOp p).domain :=
    (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hx1_sys).2
  have hx2_re : x₂.ofLp.re ∈ (beamSysOp p).domain :=
    (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hx2_sys).1
  have hx2_im : x₂.ofLp.im ∈ (beamSysOp p).domain :=
    (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp hx2_sys).2
  apply ofLp_injective 2; apply Complexification.ext
  · have hsum : (⟨x_b.ofLp.re, hre⟩ : (beamSysOp p).domain) =
        ⟨x₁.ofLp.re, hx1_re⟩ + ⟨x₂.ofLp.re, hx2_re⟩ := rfl
    rw [WithLp.ofLp_toLp]; dsimp only
    rw [hsum, map_add, WithLp.ofLp_add, Complexification.add_re,
      beamClampedObsResolventCLM_apply_re, BoundaryControlNode.transferCLM_apply,
      BoundaryControlNode.transferLinearMap_apply_re, beamBCS_obsOp_apply, beamBCS_obsOp_apply]
  · have hsum : (⟨x_b.ofLp.im, him⟩ : (beamSysOp p).domain) =
        ⟨x₁.ofLp.im, hx1_im⟩ + ⟨x₂.ofLp.im, hx2_im⟩ := rfl
    rw [WithLp.ofLp_toLp]; dsimp only
    rw [hsum, map_add, WithLp.ofLp_add, Complexification.add_im,
      beamClampedObsResolventCLM_apply_im, BoundaryControlNode.transferCLM_apply,
      BoundaryControlNode.transferLinearMap_apply_im, beamBCS_obsOp_apply, beamBCS_obsOp_apply]

private lemma beamObsOp_boundarySolutionCLM_re (p : SatelliteConstants) (ω : ℝ)
    (u : ℂ₂[ControlSpace]) :
    beamObsOp p ⟨((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u).ofLp.re,
      (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp
        ((beamBCS p).boundarySolutionCLM_mem_domain (imag_mem_beamBCS p ω) u)).1⟩ =
      ((beamBCS p).transferCLM (imag_mem_beamBCS p ω) u).ofLp.re := by
  rw [BoundaryControlNode.transferCLM_apply, BoundaryControlNode.transferLinearMap_apply_re,
    beamBCS_obsOp_apply]

private lemma beamObsOp_boundarySolutionCLM_im (p : SatelliteConstants) (ω : ℝ)
    (u : ℂ₂[ControlSpace]) :
    beamObsOp p ⟨((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω) u).ofLp.im,
      (beamBCS_mem_sysOp_domain_iff _).mp ((LinearPMap.mem_complexifyL2_domain _ _).mp
        ((beamBCS p).boundarySolutionCLM_mem_domain (imag_mem_beamBCS p ω) u)).2⟩ =
      ((beamBCS p).transferCLM (imag_mem_beamBCS p ω) u).ofLp.im := by
  rw [BoundaryControlNode.transferCLM_apply, BoundaryControlNode.transferLinearMap_apply_im,
    beamBCS_obsOp_apply]

private lemma mem_satelliteA_complexifyL2_domain_iff (p : SatelliteConstants)
    (x : ℂ₂[SatelliteSpace p]) :
    x ∈ (satelliteA p).complexifyL2.domain ↔
      ∃ hx : satFstC p x ∈ (beamBCS p).sysOp.complexifyL2.domain,
        (beamBCS p).bdryOp.complexifyL2
            ⟨satFstC p x, (beamBCS p).domain_le_complexifyL2 hx⟩ =
          (rigidBodyC p).complexifyL2 (satSndC p x) := by
  rw [LinearPMap.mem_complexifyL2_domain, mem_satelliteA_domain_iff, mem_satelliteA_domain_iff]
  constructor
  · rintro ⟨⟨hre_sys, hre_bd⟩, ⟨him_sys, him_bd⟩⟩
    have hre_fst : (satFstC p x).ofLp.re ∈ (beamSysOp p).domain := by
      rw [satFstC_re]; exact hre_sys
    have him_fst : (satFstC p x).ofLp.im ∈ (beamSysOp p).domain := by
      rw [satFstC_im]; exact him_sys
    have hxb : satFstC p x ∈ (beamBCS p).sysOp.complexifyL2.domain := by
      rw [LinearPMap.mem_complexifyL2_domain, beamBCS_mem_sysOp_domain_iff,
        beamBCS_mem_sysOp_domain_iff]
      exact ⟨hre_fst, him_fst⟩
    refine ⟨hxb, ofLp_injective 2 (Complexification.ext ?_ ?_)⟩
    · rw [LinearPMap.complexifyL2_apply_re, beamBCS_bdryOp_apply,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
        satSndC_re]
      have hsub : (⟨(satFstC p x).ofLp.re, beamSysOp_domain_le_beamBdryOp p hre_fst⟩ :
          (beamBdryOp p).domain) = ⟨x.ofLp.re.fst, beamSysOp_domain_le_beamBdryOp p hre_sys⟩ :=
        Subtype.ext (satFstC_re p x)
      rw [hsub]; exact hre_bd
    · rw [LinearPMap.complexifyL2_apply_im, beamBCS_bdryOp_apply,
        ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
        satSndC_im]
      have hsub : (⟨(satFstC p x).ofLp.im, beamSysOp_domain_le_beamBdryOp p him_fst⟩ :
          (beamBdryOp p).domain) = ⟨x.ofLp.im.fst, beamSysOp_domain_le_beamBdryOp p him_sys⟩ :=
        Subtype.ext (satFstC_im p x)
      rw [hsub]; exact him_bd
  · rintro ⟨hx, hbd⟩
    obtain ⟨hre_fst, him_fst⟩ := (LinearPMap.mem_complexifyL2_domain _ _).mp hx
    have hre_sys : x.ofLp.re.fst ∈ (beamSysOp p).domain := by
      rw [← satFstC_re p x]; exact (beamBCS_mem_sysOp_domain_iff _).mp hre_fst
    have him_sys : x.ofLp.im.fst ∈ (beamSysOp p).domain := by
      rw [← satFstC_im p x]; exact (beamBCS_mem_sysOp_domain_iff _).mp him_fst
    have hre_bd := congrArg (fun w ↦ w.ofLp.re) hbd
    have him_bd := congrArg (fun w ↦ w.ofLp.im) hbd
    rw [LinearPMap.complexifyL2_apply_re, beamBCS_bdryOp_apply,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
      satSndC_re] at hre_bd
    rw [LinearPMap.complexifyL2_apply_im, beamBCS_bdryOp_apply,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
      satSndC_im] at him_bd
    refine ⟨⟨hre_sys, ?_⟩, ⟨him_sys, ?_⟩⟩
    · exact (congrArg (beamBdryOp p) (Subtype.ext (satFstC_re p x).symm)).trans hre_bd
    · exact (congrArg (beamBdryOp p) (Subtype.ext (satFstC_im p x).symm)).trans him_bd

private lemma satelliteA_imag_right_inv (p : SatelliteConstants) (ω : ℝ)
    (f : ℂ₂[SatelliteSpace p]) :
    satelliteResolventBlockCLM p ω f ∈ (satelliteA p).complexifyL2.domain ∧
      ∀ hx : satelliteResolventBlockCLM p ω f ∈ (satelliteA p).complexifyL2.domain,
        ((ω : ℂ) * Complex.I) • satelliteResolventBlockCLM p ω f -
          (satelliteA p).complexifyL2 ⟨satelliteResolventBlockCLM p ω f, hx⟩ = f := by
  let R := satelliteResolventBlockCLM p ω
  let S := satelliteSchurInv p ω
  let R_b := (beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I)
  let D_b := (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)
  let C_bR_b := beamClampedObsResolventCLM p ω
  let P_b := (beamBCS p).transferCLM (imag_mem_beamBCS p ω)
  let B_cC := (rigidBodyB p).complexifyL2
  let C_cC := (rigidBodyC p).complexifyL2
  let f_b := satFstC p f
  let f_c := satSndC p f
  let x_c := S (f_c - B_cC (C_bR_b f_b))
  let x_b := R_b f_b + D_b (C_cC x_c)
  have hRf_fst : satFstC p (R f) = x_b := by
    change satFstC p (satInlC p (satelliteRes11 p ω f_b + satelliteRes12 p ω f_c) +
      satInrC p (satelliteRes21 p ω f_b + satelliteRes22 p ω f_c)) = x_b
    rw [map_add, satFstC_inlC, satFstC_inrC, add_zero]
    dsimp only [satelliteRes11, satelliteRes12, x_b, x_c]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hRf_snd : satSndC p (R f) = x_c := by
    change satSndC p (satInlC p (satelliteRes11 p ω f_b + satelliteRes12 p ω f_c) +
      satInrC p (satelliteRes21 p ω f_b + satelliteRes22 p ω f_c)) = x_c
    rw [map_add, satSndC_inlC, satSndC_inrC, zero_add]
    dsimp only [satelliteRes21, satelliteRes22, x_c]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hxb_dom_all : x_b ∈ (beamBCS p).sysOp.complexifyL2.domain :=
    (beamBCS p).sysOp.complexifyL2.domain.add_mem
      ((beamBCS p).clampedOp_complexifyL2_domain_le
        (LinearPMap.resolvent_mem_domain (imag_mem_beamBCS p ω) f_b))
      ((beamBCS p).boundarySolutionCLM_mem_domain (imag_mem_beamBCS p ω) (C_cC x_c))
  have hxb_eq : ((ω : ℂ) * Complex.I) • x_b -
        (beamBCS p).sysOp.complexifyL2 ⟨x_b, hxb_dom_all⟩ = f_b ∧
      (beamBCS p).bdryOp.complexifyL2
        ⟨x_b, (beamBCS p).domain_le_complexifyL2 hxb_dom_all⟩ = C_cC x_c :=
    ((beamBCS p).eq_resolvent_add_boundarySolutionCLM_iff (imag_mem_beamBCS p ω)
      ⟨x_b, hxb_dom_all⟩ f_b (C_cC x_c)).mpr rfl
  have hx_b_dom : satFstC p (R f) ∈ (beamBCS p).sysOp.complexifyL2.domain := by
    rw [hRf_fst]; exact hxb_dom_all
  have hbdry_Rf : (beamBCS p).bdryOp.complexifyL2
      ⟨satFstC p (R f), (beamBCS p).domain_le_complexifyL2 hx_b_dom⟩ = C_cC (satSndC p (R f)) := by
    have hsub1 : (⟨satFstC p (R f), (beamBCS p).domain_le_complexifyL2 hx_b_dom⟩ :
        (beamBCS p).bdryOp.complexifyL2.domain) =
        ⟨x_b, (beamBCS p).domain_le_complexifyL2 hxb_dom_all⟩ := Subtype.ext hRf_fst
    rw [hsub1, hRf_snd]
    exact hxb_eq.2
  have hmem : R f ∈ (satelliteA p).complexifyL2.domain :=
    (mem_satelliteA_complexifyL2_domain_iff p (R f)).mpr ⟨hx_b_dom, hbdry_Rf⟩
  refine ⟨hmem, fun hx ↦ ?_⟩
  obtain ⟨hre_d, him_d⟩ := (LinearPMap.mem_complexifyL2_domain _ _).mp hx
  have hobs_sum := beamObsOp_add_resolvent_boundarySolution p ω f_b (C_cC x_c) hxb_dom_all
  have hre_fst : (R f).ofLp.re.fst = x_b.ofLp.re := by rw [← satFstC_re p (R f), hRf_fst]
  have him_fst : (R f).ofLp.im.fst = x_b.ofLp.im := by rw [← satFstC_im p (R f), hRf_fst]
  have hre_obs : beamObsOp p ⟨(R f).ofLp.re.fst, ((mem_satelliteA_domain_iff _).mp hre_d).1⟩ =
      (C_bR_b f_b + P_b (C_cC x_c)).ofLp.re := by
    have h1 := congrArg (fun w : ℂ₂[ControlSpace] ↦ w.ofLp.re) hobs_sum
    rw [WithLp.ofLp_toLp] at h1
    dsimp only at h1
    rw [← h1]
    exact congrArg (beamObsOp p) (Subtype.ext hre_fst)
  have him_obs : beamObsOp p ⟨(R f).ofLp.im.fst, ((mem_satelliteA_domain_iff _).mp him_d).1⟩ =
      (C_bR_b f_b + P_b (C_cC x_c)).ofLp.im := by
    have h1 := congrArg (fun w : ℂ₂[ControlSpace] ↦ w.ofLp.im) hobs_sum
    rw [WithLp.ofLp_toLp] at h1
    dsimp only at h1
    rw [← h1]
    exact congrArg (beamObsOp p) (Subtype.ext him_fst)
  have hA_fst : satFstC p ((satelliteA p).complexifyL2 ⟨R f, hx⟩) =
      (beamBCS p).sysOp.complexifyL2 ⟨x_b, hxb_dom_all⟩ := by
    apply ofLp_injective 2; apply Complexification.ext
    · rw [satFstC_re, LinearPMap.complexifyL2_apply_re, satelliteA_apply_fst,
        LinearPMap.complexifyL2_apply_re, beamBCS_sysOp_apply]
      exact congrArg (beamSysOp p) (Subtype.ext hre_fst)
    · rw [satFstC_im, LinearPMap.complexifyL2_apply_im, satelliteA_apply_fst,
        LinearPMap.complexifyL2_apply_im, beamBCS_sysOp_apply]
      exact congrArg (beamSysOp p) (Subtype.ext him_fst)
  have hA_snd : satSndC p ((satelliteA p).complexifyL2 ⟨R f, hx⟩) =
      -(B_cC (C_bR_b f_b + P_b (C_cC x_c))) := by
    apply ofLp_injective 2; apply Complexification.ext
    · rw [satSndC_re, LinearPMap.complexifyL2_apply_re, satelliteA_apply_snd, hre_obs,
        WithLp.ofLp_neg, Complexification.neg_re, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re]
    · rw [satSndC_im, LinearPMap.complexifyL2_apply_im, satelliteA_apply_snd, him_obs,
        WithLp.ofLp_neg, Complexification.neg_im, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im]
  have hsch := congrArg (fun T : ℂ₂[RigidBodySpace p] →L[ℂ] _ ↦ T (f_c - B_cC (C_bR_b f_b)))
    (satelliteSchurInv_right_inv p ω)
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply] at hsch
  have h_eq_fst : satFstC p (((ω : ℂ) * Complex.I) • R f -
      (satelliteA p).complexifyL2 ⟨R f, hx⟩) = satFstC p f := by
    rw [map_sub, map_smul, hRf_fst, hA_fst]; exact hxb_eq.1
  have h_eq_snd : satSndC p (((ω : ℂ) * Complex.I) • R f -
      (satelliteA p).complexifyL2 ⟨R f, hx⟩) = satSndC p f := by
    rw [map_sub, map_smul, hRf_snd, hA_snd, sub_neg_eq_add, map_add]
    change ((ω : ℂ) * Complex.I) • x_c + (B_cC (C_bR_b f_b) + B_cC (P_b (C_cC x_c))) = f_c
    have hsch' : ((ω : ℂ) * Complex.I) • x_c + B_cC (P_b (C_cC x_c)) =
        f_c - B_cC (C_bR_b f_b) := hsch
    calc ((ω : ℂ) * Complex.I) • x_c + (B_cC (C_bR_b f_b) + B_cC (P_b (C_cC x_c)))
        = (((ω : ℂ) * Complex.I) • x_c + B_cC (P_b (C_cC x_c))) + B_cC (C_bR_b f_b) := by abel
      _ = (f_c - B_cC (C_bR_b f_b)) + B_cC (C_bR_b f_b) := by rw [hsch']
      _ = f_c := by abel
  have hmain := (satInlC_fst_add_inrC_snd p (((ω : ℂ) * Complex.I) • R f -
      (satelliteA p).complexifyL2 ⟨R f, hx⟩)).symm
  rw [h_eq_fst, h_eq_snd, satInlC_fst_add_inrC_snd] at hmain
  exact hmain

private lemma satelliteA_imag_ker (p : SatelliteConstants) (ω : ℝ)
    (x : (satelliteA p).complexifyL2.domain)
    (hx0 : ((ω : ℂ) * Complex.I) • (x : ℂ₂[SatelliteSpace p]) -
      (satelliteA p).complexifyL2 x = 0) :
    (x : ℂ₂[SatelliteSpace p]) = 0 := by
  obtain ⟨hx_bsys, hbdry_x⟩ := (mem_satelliteA_complexifyL2_domain_iff p x.1).mp x.2
  have hx_fst0 : ((ω : ℂ) * Complex.I) • satFstC p x.1 -
      (beamBCS p).sysOp.complexifyL2 ⟨satFstC p x.1, hx_bsys⟩ = 0 := by
    have h := congrArg (satFstC p) hx0
    rw [map_sub, map_smul, map_zero] at h
    have hAf : satFstC p ((satelliteA p).complexifyL2 x) =
        (beamBCS p).sysOp.complexifyL2 ⟨satFstC p x.1, hx_bsys⟩ := by
      apply ofLp_injective 2; apply Complexification.ext
      · rw [satFstC_re, LinearPMap.complexifyL2_apply_re, satelliteA_apply_fst,
          LinearPMap.complexifyL2_apply_re, beamBCS_sysOp_apply]
        exact congrArg (beamSysOp p) (Subtype.ext (satFstC_re p x.1).symm)
      · rw [satFstC_im, LinearPMap.complexifyL2_apply_im, satelliteA_apply_fst,
          LinearPMap.complexifyL2_apply_im, beamBCS_sysOp_apply]
        exact congrArg (beamSysOp p) (Subtype.ext (satFstC_im p x.1).symm)
    rwa [← hAf]
  have hxb_sol : satFstC p x.1 = (beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)
      ((rigidBodyC p).complexifyL2 (satSndC p x.1)) := by
    have hsol := ((beamBCS p).eq_resolvent_add_boundarySolutionCLM_iff (imag_mem_beamBCS p ω)
      ⟨satFstC p x.1, hx_bsys⟩ 0 ((rigidBodyC p).complexifyL2 (satSndC p x.1))).mp
      ⟨hx_fst0, hbdry_x⟩
    rwa [map_zero, zero_add] at hsol
  obtain ⟨hx_re_dom, hx_im_dom⟩ := (LinearPMap.mem_complexifyL2_domain _ _).mp x.2
  have hre_sol : x.1.ofLp.re.fst = ((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)
      ((rigidBodyC p).complexifyL2 (satSndC p x.1))).ofLp.re := by
    rw [← satFstC_re p x.1, hxb_sol]
  have him_sol : x.1.ofLp.im.fst = ((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)
      ((rigidBodyC p).complexifyL2 (satSndC p x.1))).ofLp.im := by
    rw [← satFstC_im p x.1, hxb_sol]
  have hre_obs : beamObsOp p ⟨x.1.ofLp.re.fst, ((mem_satelliteA_domain_iff _).mp hx_re_dom).1⟩ =
      ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)
        ((rigidBodyC p).complexifyL2 (satSndC p x.1))).ofLp.re := by
    rw [← beamObsOp_boundarySolutionCLM_re p ω ((rigidBodyC p).complexifyL2 (satSndC p x.1))]
    exact congrArg (beamObsOp p) (Subtype.ext hre_sol)
  have him_obs : beamObsOp p ⟨x.1.ofLp.im.fst, ((mem_satelliteA_domain_iff _).mp hx_im_dom).1⟩ =
      ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)
        ((rigidBodyC p).complexifyL2 (satSndC p x.1))).ofLp.im := by
    rw [← beamObsOp_boundarySolutionCLM_im p ω ((rigidBodyC p).complexifyL2 (satSndC p x.1))]
    exact congrArg (beamObsOp p) (Subtype.ext him_sol)
  have hAs : satSndC p ((satelliteA p).complexifyL2 x) =
      -((rigidBodyB p).complexifyL2 ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)
        ((rigidBodyC p).complexifyL2 (satSndC p x.1)))) := by
    apply ofLp_injective 2; apply Complexification.ext
    · rw [satSndC_re, LinearPMap.complexifyL2_apply_re, satelliteA_apply_snd, hre_obs,
        WithLp.ofLp_neg, Complexification.neg_re, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re]
    · rw [satSndC_im, LinearPMap.complexifyL2_apply_im, satelliteA_apply_snd, him_obs,
        WithLp.ofLp_neg, Complexification.neg_im, ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im]
  have hxc0 : ((ω : ℂ) * Complex.I) • satSndC p x.1 +
      (rigidBodyB p).complexifyL2 ((beamBCS p).transferCLM (imag_mem_beamBCS p ω)
        ((rigidBodyC p).complexifyL2 (satSndC p x.1))) = 0 := by
    have h := congrArg (satSndC p) hx0
    rw [map_sub, map_smul, map_zero, hAs, sub_neg_eq_add] at h
    exact h
  have hxc_zero : satSndC p x.1 = 0 := by
    have hL := congrArg (fun T : ℂ₂[RigidBodySpace p] →L[ℂ] _ ↦ T (satSndC p x.1))
      (satelliteSchurInv_left_inv p ω)
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hL
    rw [← hL, hxc0, map_zero]
  have hxb_zero : satFstC p x.1 = 0 := by rw [hxb_sol, hxc_zero, map_zero, map_zero]
  rw [← satInlC_fst_add_inrC_snd p x.1, hxb_zero, hxc_zero, map_zero, map_zero, add_zero]

/-- **Lemma 3.3**: `R(iω, A)` exists on `iℝ`, i.e.,
`satelliteResolventBlockCLM p ω` is the resolvent of `(satelliteA p).complexifyL2` at `iω`. -/
theorem satelliteA_imag_isResolventAt (p : SatelliteConstants) (ω : ℝ) :
    (satelliteA p).complexifyL2.IsResolventAt ((ω : ℂ) * Complex.I)
      (satelliteResolventBlockCLM p ω) :=
  { mem_domain := fun f ↦ (satelliteA_imag_right_inv p ω f).1
    smul_sub_apply := fun f ↦ (satelliteA_imag_right_inv p ω f).2 _
    apply_smul_sub := fun x ↦ by
      let f := ((ω : ℂ) * Complex.I) • (x : ℂ₂[SatelliteSpace p]) -
        (satelliteA p).complexifyL2 x
      let x' : (satelliteA p).complexifyL2.domain :=
        ⟨satelliteResolventBlockCLM p ω f, (satelliteA_imag_right_inv p ω f).1⟩
      have hdiff : ((ω : ℂ) * Complex.I) • (x' - x : ℂ₂[SatelliteSpace p]) -
          (satelliteA p).complexifyL2 (x' - x) = 0 := by
        rw [smul_sub, LinearPMap.map_sub, sub_sub_sub_comm,
          sub_eq_zero.mpr ((satelliteA_imag_right_inv p ω f).2 x'.2)]
      have hk : (x'.1 : ℂ₂[SatelliteSpace p]) - x.1 = 0 := satelliteA_imag_ker p ω (x' - x) hdiff
      simpa only [x', f] using sub_eq_zero.mp hk }

/-- Imaginary axis containment `iℝ ⊆ ρ(A)` (**Lemma 3.3**, ). -/
theorem satelliteA_imag_mem_resolventSet (p : SatelliteConstants) (ω : ℝ) :
    ((ω : ℂ) * Complex.I) ∈ (satelliteA p).complexifyL2.resolventSet :=
  (satelliteA_imag_isResolventAt p ω).mem_resolventSet

/-- Explicit block formula `\eqref{reseqn}`–`\eqref{subreseqn}` for `R(iω, A)`. -/
theorem satelliteA_resolvent_imag_eq (p : SatelliteConstants) (ω : ℝ) :
    (satelliteA p).complexifyL2.resolvent ((ω : ℂ) * Complex.I) =
      satelliteResolventBlockCLM p ω :=
  LinearPMap.resolvent_eq_of_isResolventAt (satelliteA_imag_isResolventAt p ω)

/-! ### 4. Theorem 3.1: Exponential Stability of the Satellite Model -/

private lemma satelliteA_imag_resolvent_high_freq_bound (p : SatelliteConstants) :
    ∃ Ω > 0, ∃ M₀ > 0, ∀ ω : ℝ, Ω ≤ |ω| →
      ‖(satelliteA p).complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤ M₀ := by
  obtain ⟨K_b, hKb, hRb_bd⟩ := exists_bound_resolvent_beamClampedOp p
  obtain ⟨C', hC', hDb_bd⟩ := beamBCS_boundarySolutionCLM_bound p
  obtain ⟨C'', hC'', hObs_bd⟩ := beamBCS_obs_resolvent_bound p
  obtain ⟨Ω, hΩ, K_S, hKS, hS_bd⟩ := satelliteSchurInv_high_freq_bound p
  set Ω₀ : ℝ := max Ω 1
  set B_n : ℝ := ‖(rigidBodyB p).complexifyL2‖
  set C_n : ℝ := ‖(rigidBodyC p).complexifyL2‖
  set M₁₁ : ℝ := K_b + 2 * C' * C_n * K_S * B_n * C''
  set M₁₂ : ℝ := 2 * C' * C_n * K_S
  set M₂₁ : ℝ := 2 * K_S * B_n * C''
  set M₂₂ : ℝ := K_S
  set M₀ : ℝ := (M₁₁ + M₁₂) + (M₂₁ + M₂₂)
  refine ⟨Ω₀, by positivity, M₀, by positivity, fun ω hω ↦ ?_⟩
  have hω_Ω : Ω ≤ |ω| := (le_max_left Ω 1).trans hω
  have hω_one : 1 ≤ |ω| := (le_max_right Ω 1).trans hω
  have hω_pos : 0 < |ω| := lt_of_lt_of_le zero_lt_one hω_one
  have hsqrt_div : Real.sqrt (|ω| + 1) / |ω| ≤ 2 := by
    have h1 : Real.sqrt (|ω| + 1) ≤ |ω| + 1 := by
      have hsq : |ω| + 1 ≤ (|ω| + 1) ^ 2 :=
        le_self_pow₀ (by linarith) two_ne_zero
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
    have h2 : |ω| + 1 ≤ 2 * |ω| := by linarith
    exact (div_le_div_of_nonneg_right (h1.trans h2) hω_pos.le).trans_eq (by
      field_simp [hω_pos.ne'])
  have hsq_div : (Real.sqrt (|ω| + 1) * Real.sqrt (|ω| + 1)) / |ω| ≤ 2 := by
    rw [Real.mul_self_sqrt (by positivity)]
    have h2 : |ω| + 1 ≤ 2 * |ω| := by linarith
    exact (div_le_div_of_nonneg_right h2 hω_pos.le).trans_eq (by field_simp [hω_pos.ne'])
  have hRb_le : ‖(beamBCS p).clampedOp.complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤ K_b := by
    rw [beamBCS_clampedOp]; exact hRb_bd ω
  have hDb_le : ‖(beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)‖ ≤
      C' * Real.sqrt (|ω| + 1) := hDb_bd ω
  have hObs_le : ‖beamClampedObsResolventCLM p ω‖ ≤ C'' * Real.sqrt (|ω| + 1) := hObs_bd ω
  have hS_le : ‖satelliteSchurInv p ω‖ ≤ K_S / |ω| := hS_bd ω hω_Ω
  have hR₁₁ : ‖satelliteRes11 p ω‖ ≤ M₁₁ := by
    refine (norm_sub_le _ _).trans (add_le_add hRb_le ?_)
    have h1 : ‖((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)).comp
        ((rigidBodyC p).complexifyL2.comp ((satelliteSchurInv p ω).comp
          ((rigidBodyB p).complexifyL2.comp (beamClampedObsResolventCLM p ω))))‖ ≤
        (C' * Real.sqrt (|ω| + 1)) * (C_n * ((K_S / |ω|) * (B_n * (C'' * Real.sqrt (|ω| + 1))))) :=
      (((beamBCS p).boundarySolutionCLM _).opNorm_comp_le _).trans (mul_le_mul hDb_le
        (((rigidBodyC p).complexifyL2.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (((satelliteSchurInv p ω).opNorm_comp_le _).trans
            (mul_le_mul hS_le (((rigidBodyB p).complexifyL2.opNorm_comp_le _).trans
              (mul_le_mul_of_nonneg_left hObs_le (ContinuousLinearMap.opNorm_nonneg _)))
              (ContinuousLinearMap.opNorm_nonneg _) (by positivity)))
            (ContinuousLinearMap.opNorm_nonneg _)))
        (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
    calc _ ≤ (C' * C_n * K_S * B_n * C'') *
            ((Real.sqrt (|ω| + 1) * Real.sqrt (|ω| + 1)) / |ω|) :=
          h1.trans_eq (by ring)
      _ ≤ (C' * C_n * K_S * B_n * C'') * 2 :=
          mul_le_mul_of_nonneg_left hsq_div (by positivity)
      _ = 2 * C' * C_n * K_S * B_n * C'' := by ring
  have hR₁₂ : ‖satelliteRes12 p ω‖ ≤ M₁₂ := by
    have h1 : ‖((beamBCS p).boundarySolutionCLM (imag_mem_beamBCS p ω)).comp
        ((rigidBodyC p).complexifyL2.comp (satelliteSchurInv p ω))‖ ≤
        (C' * Real.sqrt (|ω| + 1)) * (C_n * (K_S / |ω|)) :=
      (((beamBCS p).boundarySolutionCLM _).opNorm_comp_le _).trans (mul_le_mul hDb_le
        (((rigidBodyC p).complexifyL2.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left hS_le (ContinuousLinearMap.opNorm_nonneg _)))
        (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
    calc ‖satelliteRes12 p ω‖
        ≤ (C' * C_n * K_S) * (Real.sqrt (|ω| + 1) / |ω|) := h1.trans_eq (by ring)
      _ ≤ (C' * C_n * K_S) * 2 := mul_le_mul_of_nonneg_left hsqrt_div (by positivity)
      _ = M₁₂ := by dsimp only [M₁₂]; ring
  have hR₂₁ : ‖satelliteRes21 p ω‖ ≤ M₂₁ := by
    rw [satelliteRes21, norm_neg]
    have h1 : ‖(satelliteSchurInv p ω).comp
        ((rigidBodyB p).complexifyL2.comp (beamClampedObsResolventCLM p ω))‖ ≤
        (K_S / |ω|) * (B_n * (C'' * Real.sqrt (|ω| + 1))) :=
      ((satelliteSchurInv p ω).opNorm_comp_le _).trans (mul_le_mul hS_le
        (((rigidBodyB p).complexifyL2.opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left hObs_le (ContinuousLinearMap.opNorm_nonneg _)))
        (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
    calc _ ≤ (K_S * B_n * C'') * (Real.sqrt (|ω| + 1) / |ω|) := h1.trans_eq (by ring)
      _ ≤ (K_S * B_n * C'') * 2 := mul_le_mul_of_nonneg_left hsqrt_div (by positivity)
      _ = M₂₁ := by dsimp only [M₂₁]; ring
  have hR₂₂ : ‖satelliteRes22 p ω‖ ≤ M₂₂ :=
    hS_le.trans ((div_le_self hKS.le hω_one).trans_eq rfl)
  rw [satelliteA_resolvent_imag_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine ((satInlC p).opNorm_comp_le _).trans
      ((mul_le_mul (norm_satInlC_le_one p) ((norm_add_le _ _).trans (add_le_add
        (((satelliteRes11 p ω).opNorm_comp_le _).trans (mul_le_mul hR₁₁ (norm_satFstC_le_one p)
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)))
        (((satelliteRes12 p ω).opNorm_comp_le _).trans (mul_le_mul hR₁₂ (norm_satSndC_le_one p)
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)))))
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq (by ring))
  · refine ((satInrC p).opNorm_comp_le _).trans
      ((mul_le_mul (norm_satInrC_le_one p) ((norm_add_le _ _).trans (add_le_add
        (((satelliteRes21 p ω).opNorm_comp_le _).trans (mul_le_mul hR₂₁ (norm_satFstC_le_one p)
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)))
        (((satelliteRes22 p ω).opNorm_comp_le _).trans (mul_le_mul hR₂₂ (norm_satSndC_le_one p)
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)))))
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one).trans_eq (by ring))

/-- Uniform boundedness `sup_{ω ∈ ℝ} ‖R(iω, A)‖ < ∞` of the satellite resolvent along `iℝ`. -/
theorem satelliteA_imag_resolvent_bounded (p : SatelliteConstants) :
    ∃ M > 0, ∀ ω : ℝ, ‖(satelliteA p).complexifyL2.resolvent ((ω : ℂ) * Complex.I)‖ ≤ M := by
  obtain ⟨Ω, hΩ, M₀, hM₀, hhigh⟩ := satelliteA_imag_resolvent_high_freq_bound p
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((LinearPMap.analyticOnNhd_resolvent (satelliteA p).complexifyL2).continuousOn.comp
      (f := fun ω : ℝ ↦ (ω : ℂ) * Complex.I) (by fun_prop)
        fun ω _ ↦ satelliteA_imag_mem_resolventSet p ω).norm (s := Icc (-Ω) Ω))
  refine ⟨max C₀ M₀, lt_of_lt_of_le hM₀ (le_max_right _ _), fun ω ↦ ?_⟩
  by_cases hω : |ω| ≤ Ω
  · exact ((le_of_eq (Real.norm_of_nonneg (norm_nonneg _)).symm).trans
      (hC₀ ω (abs_le.mp hω))).trans (le_max_left _ _)
  · exact (hhigh ω (le_of_lt (not_le.mp hω))).trans (le_max_right _ _)

/-- **Theorem 3.1**: The coupled flexible satellite contraction semigroup `T(t)`
generated by `A = satelliteA p` is uniformly exponentially stable. -/
theorem satelliteSemigroup_isUniformlyExponentiallyStable (p : SatelliteConstants) :
    (satelliteSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  rw [contraction_isUniformlyExponentiallyStable_iff_resolvent_bounded_imag (satelliteSemigroup p),
    satelliteSemigroup_generator p]
  obtain ⟨M, _, hM⟩ := satelliteA_imag_resolvent_bounded p
  exact ⟨satelliteA_imag_mem_resolventSet p, M, hM⟩

/-! ### 5. Lemma 4.2: Satellite Transfer Operator and Bijectivity on `iℝ` -/

/-- Imaginary-axis transfer operator `P(iω) = C R(iω, A) B : ℂ₂[U] →L[ℂ] ℂ₂[Y]` of the coupled
satellite system. -/
def satelliteTransferCLM (p : SatelliteConstants) (ω : ℝ) :
    ℂ₂[ControlSpace] →L[ℂ] ℂ₂[ControlSpace] :=
  (satelliteC p).complexifyL2.comp
    (((satelliteA p).complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp (satelliteB p).complexifyL2)

theorem satelliteTransferCLM_def (p : SatelliteConstants) (ω : ℝ) :
    satelliteTransferCLM p ω = (satelliteC p).complexifyL2.comp
      (((satelliteA p).complexifyL2.resolvent ((ω : ℂ) * Complex.I)).comp
        (satelliteB p).complexifyL2) := by
  rfl

/-- **Lemma 4.2 (factorization)**: `P(iω) = C_c S(iω) B_c` for all `ω ∈ ℝ`. -/
theorem satelliteTransferCLM_eq_schur (p : SatelliteConstants) (ω : ℝ) :
    satelliteTransferCLM p ω =
      (rigidBodyC p).complexifyL2.comp
        ((satelliteSchurInv p ω).comp (rigidBodyB p).complexifyL2) := by
  ext u
  rw [satelliteTransferCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    satelliteA_resolvent_imag_eq, satB_complexifyL2_eq, satC_complexifyL2_eq]
  change (rigidBodyC p).complexifyL2 (satSndC p
      (satelliteResolventBlockCLM p ω (satInrC p ((rigidBodyB p).complexifyL2 u)))) =
    (rigidBodyC p).complexifyL2 (satelliteSchurInv p ω ((rigidBodyB p).complexifyL2 u))
  congr 1
  simp only [satelliteResolventBlockCLM, add_apply,
    ContinuousLinearMap.comp_apply, map_add, satSndC_inlC, satSndC_inrC, satFstC_inrC, map_zero,
    zero_add]
  rfl

/-- **Lemma 4.2 (nonsingularity)**: `P(iω) = C R(iω, A) B` is bijective for every `ω ∈ ℝ`. -/
theorem satelliteTransferCLM_bijective (p : SatelliteConstants) (ω : ℝ) :
    Function.Bijective (satelliteTransferCLM p ω) := by
  rw [satelliteTransferCLM_eq_schur]
  exact (rigidBodyC_complexifyL2_bijective p).comp
    ((satelliteSchurInv_bijective p ω).comp (rigidBodyB_complexifyL2_bijective p))

end Papers.arxiv_2204_03292
end
