module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.MaxwellianBGK
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2206_00572.Defs
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Continuous BGK Equation, Maxwellian Equilibrium, and Minimum Entropy (Section 2.1)

This module formalizes Section 2.1 (Eqs. `eq:bgk`, `eq:equil_mac`, `eq:entropy`) of Qian Huang,
Yihong Chen, and Wen-An Yong, *Discrete-velocity-direction models of BGK-type with minimum entropy:
I. Basic idea* (`arXiv:2206.00572v1`), under standard Lean axioms:

* `contElemMoment`, `contMacroState`, `contTemperature`, and `contMaxwellianAlpha`: the collision
  invariant vector `m(ξ) = (1, ξ, ‖ξ‖² / 2)`, conserved macroscopic vector `(ρ, ρ U, ρ E)`,
  temperature `θ = (2 E - ‖U‖²) / D`, and entropic multiplier `α_eq`.
* `globalMaxwellian_eq_maxwellian`, `exp_inner_contMaxwellianAlpha_eq_globalMaxwellian`, and
  `integral_globalMaxwellian_smul_contElemMoment_of_temperature`: equivalence with
  `KineticTransport.maxwellian` and moment reproduction (`eq:equil_mac`).
* `contKineticEntropy` and `contKineticEntropy_globalMaxwellian_le`: Gibbs minimum-entropy theorem
  for the continuous BGK Maxwellian (`eq:entropy`).
* `contBgkCollision`, `contBgkCollision_eq_zero_iff`, and
  `integral_contBgkCollision_mul_log_le_zero`: continuous BGK relaxation operator and $H$-theorem.
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory
open scoped InnerProductSpace

/-- Continuous elementary collision invariant vector `m(ξ) = (1, ξ, ‖ξ‖² / 2) ∈ ℝ^{D+2}`. -/
noncomputable def contElemMoment {D : ℕ} (ξ : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin (D + 2)) :=
  dvdmPack 1 ξ (‖ξ‖ ^ 2 / 2)

theorem contElemMoment_def {D : ℕ} (ξ : EuclideanSpace ℝ (Fin D)) :
    contElemMoment ξ = dvdmPack 1 ξ (‖ξ‖ ^ 2 / 2) := by rfl

/-- Head component of `contElemMoment`. -/
@[simp]
theorem dvdmHead_contElemMoment {D : ℕ} (ξ : EuclideanSpace ℝ (Fin D)) :
    dvdmHead (contElemMoment ξ) = 1 := by
  rw [contElemMoment_def, dvdmHead_dvdmPack]

/-- Middle vector component of `contElemMoment`. -/
@[simp]
theorem dvdmMid_contElemMoment {D : ℕ} (ξ : EuclideanSpace ℝ (Fin D)) :
    dvdmMid (contElemMoment ξ) = ξ := by
  rw [contElemMoment_def, dvdmMid_dvdmPack]

/-- Last scalar component of `contElemMoment`. -/
@[simp]
theorem dvdmLast_contElemMoment {D : ℕ} (ξ : EuclideanSpace ℝ (Fin D)) :
    dvdmLast (contElemMoment ξ) = ‖ξ‖ ^ 2 / 2 := by
  rw [contElemMoment_def, dvdmLast_dvdmPack]

/-- Inner product against `contElemMoment ξ`. -/
theorem inner_contElemMoment {D : ℕ} (α : EuclideanSpace ℝ (Fin (D + 2)))
    (ξ : EuclideanSpace ℝ (Fin D)) :
    ⟪α, contElemMoment ξ⟫_ℝ = dvdmHead α + ⟪dvdmMid α, ξ⟫_ℝ + dvdmLast α * (‖ξ‖ ^ 2 / 2) := by
  rw [inner_eq_dvdmHead_mid_last]; simp

/-- Macroscopic conserved fluid vector `(ρ, ρ • U, ρ * E) ∈ ℝ^{D+2}`. -/
noncomputable def contMacroState {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (E : ℝ) :
    EuclideanSpace ℝ (Fin (D + 2)) :=
  dvdmPack ρ (ρ • U) (ρ * E)

theorem contMacroState_def {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (E : ℝ) :
    contMacroState ρ U E = dvdmPack ρ (ρ • U) (ρ * E) := by rfl

/-- Head component of `contMacroState`. -/
@[simp]
theorem dvdmHead_contMacroState {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (E : ℝ) :
    dvdmHead (contMacroState ρ U E) = ρ := by
  rw [contMacroState_def, dvdmHead_dvdmPack]

/-- Middle vector component of `contMacroState`. -/
@[simp]
theorem dvdmMid_contMacroState {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (E : ℝ) :
    dvdmMid (contMacroState ρ U E) = ρ • U := by
  rw [contMacroState_def, dvdmMid_dvdmPack]

/-- Last scalar component of `contMacroState`. -/
@[simp]
theorem dvdmLast_contMacroState {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (E : ℝ) :
    dvdmLast (contMacroState ρ U E) = ρ * E := by
  rw [contMacroState_def, dvdmLast_dvdmPack]

/-- Macroscopic temperature `θ = (2 E - ‖U‖²) / D` associated with bulk velocity `U` and specific
total energy `E`. -/
noncomputable def contTemperature (D : ℕ) (U : EuclideanSpace ℝ (Fin D)) (E : ℝ) : ℝ :=
  (2 * E - ‖U‖ ^ 2) / (D : ℝ)

theorem contTemperature_def (D : ℕ) (U : EuclideanSpace ℝ (Fin D)) (E : ℝ) :
    contTemperature D U E = (2 * E - ‖U‖ ^ 2) / (D : ℝ) := by rfl

/-- Positivity of `contTemperature D U E` when `0 < D` and `‖U‖² < 2 E`. -/
theorem contTemperature_pos {D : ℕ} (hD : 0 < D) {U : EuclideanSpace ℝ (Fin D)} {E : ℝ}
    (hE : ‖U‖ ^ 2 < 2 * E) : 0 < contTemperature D U E := by
  rw [contTemperature_def]
  exact div_pos (sub_pos.mpr hE) (Nat.cast_pos.mpr hD)

/-- Continuous Maxwellian entropic multiplier `α_eq ∈ ℝ^{D+2}` associated with density `ρ`, bulk
velocity `U`, and temperature `θ`. -/
noncomputable def contMaxwellianAlpha {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin (D + 2)) :=
  dvdmPack (Real.log (ρ / (2 * Real.pi * θ) ^ ((D : ℝ) / 2)) - ‖U‖ ^ 2 / (2 * θ))
    (θ⁻¹ • U) (-θ⁻¹)

theorem contMaxwellianAlpha_def {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (θ : ℝ) :
    contMaxwellianAlpha ρ U θ =
      dvdmPack (Real.log (ρ / (2 * Real.pi * θ) ^ ((D : ℝ) / 2)) - ‖U‖ ^ 2 / (2 * θ))
        (θ⁻¹ • U) (-θ⁻¹) := by rfl

/-- Head component of `contMaxwellianAlpha`. -/
@[simp]
theorem dvdmHead_contMaxwellianAlpha {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (θ : ℝ) :
    dvdmHead (contMaxwellianAlpha ρ U θ) =
      Real.log (ρ / (2 * Real.pi * θ) ^ ((D : ℝ) / 2)) - ‖U‖ ^ 2 / (2 * θ) := by
  rw [contMaxwellianAlpha_def, dvdmHead_dvdmPack]

/-- Middle vector component of `contMaxwellianAlpha`. -/
@[simp]
theorem dvdmMid_contMaxwellianAlpha {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (θ : ℝ) :
    dvdmMid (contMaxwellianAlpha ρ U θ) = θ⁻¹ • U := by
  rw [contMaxwellianAlpha_def, dvdmMid_dvdmPack]

/-- Last scalar component of `contMaxwellianAlpha`. -/
@[simp]
theorem dvdmLast_contMaxwellianAlpha {D : ℕ} (ρ : ℝ) (U : EuclideanSpace ℝ (Fin D)) (θ : ℝ) :
    dvdmLast (contMaxwellianAlpha ρ U θ) = -θ⁻¹ := by
  rw [contMaxwellianAlpha_def, dvdmLast_dvdmPack]

/-- `MeasureTheory.globalMaxwellian` coincides with `KineticTransport.maxwellian` for `0 ≤ θ`. -/
theorem globalMaxwellian_eq_maxwellian {D : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (ρ : ℝ)
    (U : EuclideanSpace ℝ (Fin D)) :
    MeasureTheory.globalMaxwellian ρ U θ = KineticTransport.maxwellian D ρ U θ := by
  ext ξ
  rw [MeasureTheory.globalMaxwellian_apply, KineticTransport.maxwellian_apply,
    neg_div, Real.rpow_neg (by positivity)]
  ring

/-- Exponential representation `exp ⟪α_eq, m(ξ)⟫ = globalMaxwellian ρ U θ ξ` for `0 < ρ` and
`0 < θ`. -/
theorem exp_inner_contMaxwellianAlpha_eq_globalMaxwellian {D : ℕ} {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ) (U ξ : EuclideanSpace ℝ (Fin D)) :
    Real.exp ⟪contMaxwellianAlpha ρ U θ, contElemMoment ξ⟫_ℝ =
      MeasureTheory.globalMaxwellian ρ U θ ξ := by
  rw [globalMaxwellian_eq_maxwellian hθ.le, KineticTransport.maxwellian_apply]
  have hc_pos : 0 < 2 * Real.pi * θ := by positivity
  have hpow_pos : 0 < (2 * Real.pi * θ) ^ ((D : ℝ) / 2) := Real.rpow_pos_of_pos hc_pos _
  have harg_pos : 0 < ρ / (2 * Real.pi * θ) ^ ((D : ℝ) / 2) := div_pos hρ hpow_pos
  have hquad :
      Real.log (ρ / (2 * Real.pi * θ) ^ ((D : ℝ) / 2)) - ‖U‖ ^ 2 / (2 * θ) +
          ⟪θ⁻¹ • U, ξ⟫_ℝ + -θ⁻¹ * (‖ξ‖ ^ 2 / 2) =
        Real.log (ρ / (2 * Real.pi * θ) ^ ((D : ℝ) / 2)) + (-‖ξ - U‖ ^ 2 / (2 * θ)) := by
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, norm_sub_sq_real]
    have hθ_ne : θ ≠ 0 := hθ.ne'
    field_simp
    ring
  rw [inner_contElemMoment, dvdmHead_contMaxwellianAlpha, dvdmMid_contMaxwellianAlpha,
    dvdmLast_contMaxwellianAlpha, hquad, Real.exp_add, Real.exp_log harg_pos]

/-- Integrability of `globalMaxwellian ρ U θ` for `0 < θ`. -/
theorem integrable_globalMaxwellian {D : ℕ} {θ : ℝ} (ρ : ℝ) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin D)) :
    Integrable (MeasureTheory.globalMaxwellian ρ U θ) := by
  rw [globalMaxwellian_eq_maxwellian hθ.le]
  exact KineticTransport.integrable_maxwellian D ρ U hθ

/-- Integrability of the Maxwellian moment integrand `ξ ↦ globalMaxwellian ρ U θ ξ • m(ξ)` for
`0 < θ`. -/
theorem integrable_globalMaxwellian_smul_contElemMoment {D : ℕ} {θ : ℝ} (ρ : ℝ) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin D) ↦
      MeasureTheory.globalMaxwellian ρ U θ ξ • contElemMoment ξ) := by
  rw [globalMaxwellian_eq_maxwellian hθ.le]
  have h0 : Integrable (KineticTransport.maxwellian D ρ U θ) :=
    KineticTransport.integrable_maxwellian D ρ U hθ
  have h1 : Integrable (fun ξ ↦ KineticTransport.maxwellian D ρ U θ ξ • ξ) :=
    KineticTransport.integrable_smul_maxwellian D ρ U hθ
  have h2 : Integrable (fun ξ ↦ (‖ξ‖ ^ 2 / 2) * KineticTransport.maxwellian D ρ U θ ξ) :=
    ((KineticTransport.integrable_norm_sq_mul_maxwellian D ρ U hθ).div_const 2).congr
      (Filter.Eventually.of_forall fun ξ ↦ by ring)
  have hprod : Integrable (fun ξ ↦
      (KineticTransport.maxwellian D ρ U θ ξ,
        KineticTransport.maxwellian D ρ U θ ξ • ξ,
        (‖ξ‖ ^ 2 / 2) * KineticTransport.maxwellian D ρ U θ ξ)) :=
    h0.prodMk (h1.prodMk h2)
  have hcomp := (dvdmSplitCLE D).symm.toContinuousLinearMap.integrable_comp hprod
  refine hcomp.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [contElemMoment_def, mul_comm]

/-- Moment integral of `globalMaxwellian ρ U θ` for `0 < θ`. -/
theorem integral_globalMaxwellian_smul_contElemMoment {D : ℕ} {θ : ℝ} (ρ : ℝ) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin D)) :
    (∫ ξ : EuclideanSpace ℝ (Fin D),
        MeasureTheory.globalMaxwellian ρ U θ ξ • contElemMoment ξ) =
      contMacroState ρ U ((‖U‖ ^ 2 + (D : ℝ) * θ) / 2) := by
  rw [globalMaxwellian_eq_maxwellian hθ.le]
  have h0 : Integrable (KineticTransport.maxwellian D ρ U θ) :=
    KineticTransport.integrable_maxwellian D ρ U hθ
  have h1 : Integrable (fun ξ ↦ KineticTransport.maxwellian D ρ U θ ξ • ξ) :=
    KineticTransport.integrable_smul_maxwellian D ρ U hθ
  have h2 : Integrable (fun ξ ↦ (‖ξ‖ ^ 2 / 2) * KineticTransport.maxwellian D ρ U θ ξ) :=
    ((KineticTransport.integrable_norm_sq_mul_maxwellian D ρ U hθ).div_const 2).congr
      (Filter.Eventually.of_forall fun ξ ↦ by ring)
  have hprod : Integrable (fun ξ ↦
      (KineticTransport.maxwellian D ρ U θ ξ,
        KineticTransport.maxwellian D ρ U θ ξ • ξ,
        (‖ξ‖ ^ 2 / 2) * KineticTransport.maxwellian D ρ U θ ξ)) :=
    h0.prodMk (h1.prodMk h2)
  have heq :
      (fun ξ : EuclideanSpace ℝ (Fin D) ↦
        KineticTransport.maxwellian D ρ U θ ξ • contElemMoment ξ) =
      fun ξ ↦ (dvdmSplitCLE D).symm.toContinuousLinearMap
        (KineticTransport.maxwellian D ρ U θ ξ,
          KineticTransport.maxwellian D ρ U θ ξ • ξ,
          (‖ξ‖ ^ 2 / 2) * KineticTransport.maxwellian D ρ U θ ξ) := by
    ext ξ
    simp [contElemMoment_def, mul_comm]
  rw [heq, (dvdmSplitCLE D).symm.toContinuousLinearMap.integral_comp_comm hprod]
  rw [integral_pair h0 (h1.prodMk h2), integral_pair h1 h2]
  simp only [ContinuousLinearEquiv.coe_coe, dvdmSplitCLE_symm_apply]
  rw [KineticTransport.integral_maxwellian D ρ U hθ,
    KineticTransport.integral_smul_maxwellian D ρ U hθ]
  have h2eq :
      (∫ ξ, (‖ξ‖ ^ 2 / 2) * KineticTransport.maxwellian D ρ U θ ξ) =
        ρ * ((‖U‖ ^ 2 + (D : ℝ) * θ) / 2) := by
    have hdiv :
        (fun ξ : EuclideanSpace ℝ (Fin D) ↦
          (‖ξ‖ ^ 2 / 2) * KineticTransport.maxwellian D ρ U θ ξ) =
        fun ξ ↦ (‖ξ‖ ^ 2 * KineticTransport.maxwellian D ρ U θ ξ) / 2 := by
      ext ξ; ring
    rw [hdiv, integral_div,
      KineticTransport.integral_norm_sq_mul_maxwellian D ρ U hθ, mul_div_assoc]
  rw [h2eq, contMacroState_def]

/-- Continuous Maxwellian moment reproduction (Eq. `eq:equil_mac`) for `0 < D` and
`θ = contTemperature D U E > 0`. -/
theorem integral_globalMaxwellian_smul_contElemMoment_of_temperature {D : ℕ} (hD : 0 < D)
    {ρ E : ℝ} (U : EuclideanSpace ℝ (Fin D)) (hθ : 0 < contTemperature D U E) :
    (∫ ξ : EuclideanSpace ℝ (Fin D),
        MeasureTheory.globalMaxwellian ρ U (contTemperature D U E) ξ • contElemMoment ξ) =
      contMacroState ρ U E := by
  rw [integral_globalMaxwellian_smul_contElemMoment ρ hθ U]
  have hE : (‖U‖ ^ 2 + (D : ℝ) * contTemperature D U E) / 2 = E := by
    rw [contTemperature_def]
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    field_simp
    ring
  rw [hE]

/-- Continuous kinetic entropy functional `H[f] = ∫ (f log f - f)` (Eq. `eq:entropy`). -/
noncomputable def contKineticEntropy {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin D), (f ξ * Real.log (f ξ) - f ξ)

theorem contKineticEntropy_def {D : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    contKineticEntropy f = ∫ ξ : EuclideanSpace ℝ (Fin D), (f ξ * Real.log (f ξ) - f ξ) := by rfl

/-- Integrability of `ξ ↦ M ξ * log (M ξ) - M ξ` for `M = globalMaxwellian ρ U θ` with
`0 < ρ` and `0 < θ`. -/
theorem integrable_globalMaxwellian_mul_log_sub {D : ℕ} {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (U : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin D) ↦
      MeasureTheory.globalMaxwellian ρ U θ ξ *
          Real.log (MeasureTheory.globalMaxwellian ρ U θ ξ) -
        MeasureTheory.globalMaxwellian ρ U θ ξ) := by
  rw [globalMaxwellian_eq_maxwellian hθ.le]
  let c₀ : ℝ :=
    Real.log (ρ / (2 * Real.pi * θ) ^ ((D : ℝ) / 2)) - ‖U‖ ^ 2 / (2 * θ) - 1
  let c₁ : EuclideanSpace ℝ (Fin D) := θ⁻¹ • U
  let c₂ : ℝ := (2 * θ)⁻¹
  have heq :
      (fun ξ : EuclideanSpace ℝ (Fin D) ↦
        KineticTransport.maxwellian D ρ U θ ξ *
            Real.log (KineticTransport.maxwellian D ρ U θ ξ) -
          KineticTransport.maxwellian D ρ U θ ξ) =
      fun ξ ↦ c₀ * KineticTransport.maxwellian D ρ U θ ξ +
        ⟪c₁, KineticTransport.maxwellian D ρ U θ ξ • ξ⟫_ℝ -
        c₂ * (‖ξ‖ ^ 2 * KineticTransport.maxwellian D ρ U θ ξ) := by
    ext ξ
    rw [KineticTransport.log_maxwellian_eq D hρ U hθ ξ]
    dsimp only [c₀, c₁, c₂]
    simp_rw [real_inner_smul_right, real_inner_smul_left]
    rw [real_inner_comm U ξ]
    ring
  rw [heq]
  have h0 : Integrable (fun ξ ↦ c₀ * KineticTransport.maxwellian D ρ U θ ξ) :=
    (KineticTransport.integrable_maxwellian D ρ U hθ).const_mul c₀
  have h1 : Integrable (fun ξ ↦ ⟪c₁, KineticTransport.maxwellian D ρ U θ ξ • ξ⟫_ℝ) :=
    (innerSL ℝ c₁).integrable_comp (KineticTransport.integrable_smul_maxwellian D ρ U hθ)
  have h2 : Integrable (fun ξ ↦ c₂ * (‖ξ‖ ^ 2 * KineticTransport.maxwellian D ρ U θ ξ)) :=
    (KineticTransport.integrable_norm_sq_mul_maxwellian D ρ U hθ).const_mul c₂
  exact (h0.add h1).sub h2

/-- **Continuous Gibbs minimum entropy (Section 2.1, Eq. `eq:entropy`)**:
For `0 < D`, `0 < ρ`, `θ = contTemperature D U E > 0`, and any nonnegative distribution `f` with the
same moments `∫ f ξ • m(ξ) = (ρ, ρU, ρE)` and integrable entropy and moment difference,
`H[M] ≤ H[f]` with equality iff `f =ᵐ[volume] M`. -/
theorem contKineticEntropy_globalMaxwellian_le {D : ℕ} (hD : 0 < D) {ρ E : ℝ} (hρ : 0 < ρ)
    (U : EuclideanSpace ℝ (Fin D)) (hθ : 0 < contTemperature D U E)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf_nonneg : ∀ ξ, 0 ≤ f ξ)
    (hf_ent : Integrable (fun ξ ↦ f ξ * Real.log (f ξ) - f ξ))
    (hf_mom : Integrable (fun ξ ↦ f ξ • contElemMoment ξ))
    (h_eq : (∫ ξ, f ξ • contElemMoment ξ) = contMacroState ρ U E) :
    contKineticEntropy (MeasureTheory.globalMaxwellian ρ U (contTemperature D U E)) ≤
        contKineticEntropy f ∧
      (contKineticEntropy (MeasureTheory.globalMaxwellian ρ U (contTemperature D U E)) =
          contKineticEntropy f ↔
        f =ᵐ[volume] MeasureTheory.globalMaxwellian ρ U (contTemperature D U E)) := by
  let θ := contTemperature D U E
  let M := MeasureTheory.globalMaxwellian ρ U θ
  let α := contMaxwellianAlpha ρ U θ
  have hM_pos : ∀ ξ, 0 < M ξ := fun ξ ↦ by
    rw [show M ξ = KineticTransport.maxwellian D ρ U θ ξ by
      rw [← globalMaxwellian_eq_maxwellian hθ.le]]
    exact KineticTransport.maxwellian_pos D hρ U hθ ξ
  have hM_ent : Integrable (fun ξ ↦ M ξ * Real.log (M ξ) - M ξ) :=
    integrable_globalMaxwellian_mul_log_sub hρ hθ U
  have hM_mom : Integrable (fun ξ ↦ M ξ • contElemMoment ξ) :=
    integrable_globalMaxwellian_smul_contElemMoment ρ hθ U
  have hdiff_mom : Integrable (fun ξ ↦ (f ξ - M ξ) • contElemMoment ξ) :=
    (hf_mom.sub hM_mom).congr (Filter.Eventually.of_forall fun ξ ↦ (sub_smul _ _ _).symm)
  have hlin_int : Integrable (fun ξ ↦ Real.log (M ξ) * (f ξ - M ξ)) := by
    have hlog : ∀ ξ, Real.log (M ξ) * (f ξ - M ξ) =
        ⟪α, (f ξ - M ξ) • contElemMoment ξ⟫_ℝ := by
      intro ξ
      dsimp only [M, α, θ]
      rw [← exp_inner_contMaxwellianAlpha_eq_globalMaxwellian hρ hθ U ξ, Real.log_exp,
        inner_smul_right, mul_comm]
    simp_rw [hlog]
    exact (innerSL ℝ α).integrable_comp hdiff_mom
  have hlin_zero : (∫ ξ, Real.log (M ξ) * (f ξ - M ξ)) = 0 := by
    have hlog : (fun ξ ↦ Real.log (M ξ) * (f ξ - M ξ)) =
        fun ξ ↦ (innerSL ℝ α) ((f ξ - M ξ) • contElemMoment ξ) := by
      ext ξ
      dsimp only [M, α, θ]
      rw [← exp_inner_contMaxwellianAlpha_eq_globalMaxwellian hρ hθ U ξ, Real.log_exp,
        innerSL_apply_apply, inner_smul_right, mul_comm]
    rw [hlog, (innerSL ℝ α).integral_comp_comm hdiff_mom]
    have hsub : (∫ ξ, (f ξ - M ξ) • contElemMoment ξ) = 0 := by
      have heq_sub : (fun ξ ↦ (f ξ - M ξ) • contElemMoment ξ) =
          fun ξ ↦ f ξ • contElemMoment ξ - M ξ • contElemMoment ξ :=
        funext fun ξ ↦ sub_smul _ _ _
      rw [heq_sub, integral_sub hf_mom hM_mom, h_eq,
        integral_globalMaxwellian_smul_contElemMoment_of_temperature hD U hθ, sub_self]
    rw [hsub, map_zero]
  have hbreg_int : Integrable (fun ξ ↦ dvdmBregmanTerm (f ξ) (M ξ)) :=
    (hf_ent.sub (hM_ent.add hlin_int)).congr
      (Filter.Eventually.of_forall fun ξ ↦ by simp [dvdmBregmanTerm_apply])
  have hbreg_nonneg : ∀ ξ, 0 ≤ dvdmBregmanTerm (f ξ) (M ξ) :=
    fun ξ ↦ dvdmBregmanTerm_nonneg (hf_nonneg ξ) (hM_pos ξ)
  have hbreg_integral :
      (∫ ξ, dvdmBregmanTerm (f ξ) (M ξ)) = contKineticEntropy f - contKineticEntropy M := by
    have hsub : (fun ξ ↦ dvdmBregmanTerm (f ξ) (M ξ)) =
        fun ξ ↦ (f ξ * Real.log (f ξ) - f ξ) -
          ((M ξ * Real.log (M ξ) - M ξ) + Real.log (M ξ) * (f ξ - M ξ)) := by
      ext ξ; simp [dvdmBregmanTerm_apply]
    have hint2 : Integrable
        (fun ξ ↦ (M ξ * Real.log (M ξ) - M ξ) + Real.log (M ξ) * (f ξ - M ξ)) :=
      hM_ent.add hlin_int
    rw [hsub, integral_sub hf_ent hint2, integral_add hM_ent hlin_int, hlin_zero,
      add_zero, contKineticEntropy_def, contKineticEntropy_def]
  have hle : contKineticEntropy M ≤ contKineticEntropy f := by
    have hpos : 0 ≤ ∫ ξ, dvdmBregmanTerm (f ξ) (M ξ) := integral_nonneg hbreg_nonneg
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have h0 : (∫ ξ, dvdmBregmanTerm (f ξ) (M ξ)) = 0 := by linarith
    have hae : (fun ξ ↦ dvdmBregmanTerm (f ξ) (M ξ)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hbreg_nonneg hbreg_int).mp h0
    filter_upwards [hae] with ξ hξ
    exact (dvdmBregmanTerm_eq_zero_iff (hf_nonneg ξ) (hM_pos ξ)).mp hξ
  · intro hae
    have heq_ent : contKineticEntropy f = contKineticEntropy M := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with ξ hξ
      rw [hξ]
    exact heq_ent.symm

/-- Continuous BGK relaxation operator `(1 / τ) (E[f] - f)` (Eq. `eq:bgk`), expressed via
`KineticTransport.bgkOperator D 1 τ f`. -/
noncomputable def contBgkCollision {D : ℕ} (τ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    EuclideanSpace ℝ (Fin D) → ℝ :=
  KineticTransport.bgkOperator D 1 τ f

theorem contBgkCollision_def {D : ℕ} (τ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    contBgkCollision τ f = KineticTransport.bgkOperator D 1 τ f := by rfl

/-- Pointwise evaluation of the continuous BGK collision term `(1 / τ) (E[f](ξ) - f(ξ))`. -/
@[simp, grind =]
theorem contBgkCollision_apply {D : ℕ} (τ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin D)) :
    contBgkCollision τ f ξ =
      (1 / τ) * (KineticTransport.associatedMaxwellian D f ξ - f ξ) := by
  rfl

/-- For `τ ≠ 0`, `contBgkCollision τ f = 0` iff `f` equals its associated Maxwellian. -/
theorem contBgkCollision_eq_zero_iff {D : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    contBgkCollision τ f = 0 ↔ f = KineticTransport.associatedMaxwellian D f :=
  KineticTransport.bgkOperator_eq_zero_iff one_ne_zero hτ f

/-- Continuous BGK entropy dissipation: `∫ Q_BGK(f)(ξ) log (f ξ) ≤ 0` for `0 < τ`. -/
theorem integral_contBgkCollision_mul_log_le_zero {D : ℕ} (hD : 0 < D) {τ : ℝ} (hτ : 0 < τ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ : 0 < KineticTransport.velDensity f)
    (hθ : 0 < KineticTransport.velTemperature D f) (hf_pos : ∀ ξ, 0 < f ξ)
    (hf : Integrable f) (hvf : Integrable (fun ξ ↦ f ξ • ξ))
    (hv2f : Integrable (fun ξ ↦ ‖ξ‖ ^ 2 * f ξ))
    (hMlog : Integrable (fun ξ ↦ KineticTransport.associatedMaxwellian D f ξ * Real.log (f ξ)))
    (hflog : Integrable (fun ξ ↦ f ξ * Real.log (f ξ))) :
    (∫ ξ, contBgkCollision τ f ξ * Real.log (f ξ)) ≤ 0 :=
  KineticTransport.integral_bgkOperator_mul_log_le_zero zero_le_one hτ hD hρ hθ hf_pos hf hvf
    hv2f hMlog hflog

end Papers.arxiv_2206_00572
