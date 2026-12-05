module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Sharma, Shilpa Sood, "Impact of
   Radiation and Slip Conditions on MHD Flow of Nanofluid Past an Exponentially Stretched
   Surface", arXiv:2211.04028, https://arxiv.org/abs/2211.04028. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04028.BoundaryLayerPDE
public import Papers.arxiv_2211_04028.BlockSolver

import Mathlib.Tactic.FinCases

/-!
# Formalization Notes Witnesses and Repairs for Sharma and Sood (`arXiv:2211.04028`)

Formalizes all ten compiled-source discrepancies in `Second_Paper.tex` (`arXiv:2211.04028`)
under standard Lean axioms, proving strict inequalities and equation failures on genuine
physical and discrete solutions satisfying every standing paper assumption.

## Main declarations

* Forchheimer (`Fr` vs `2 L F`): `errataPorousConfig`, `errataPorousConfig_isPositive`,
  `effectiveODEParams_Fr_eq_four_mul_paperForchheimer`, `errataPorousConfig_forchheimer_ne`.
* Magnetic (`ρ_f` vs `ρ_{nf}`): `paperMagnetic_ne_effectiveODEParams_M`,
  `swcntKerosene_magnetic_erratum`.
* Radiation: `effectiveODEParams_Cθ_sub_eq_paperRadiationCoeff_mul`,
  `swcntKerosene_radiation_erratum`.
* Reynolds number: `swcntKerosene_reynolds_erratum`.
* `bvp4c` energy equation: `inv_add_radiation_lt`, `swcntKerosene_bvp4c_erratum`.
* Keller-box first-order and slip BC: `swcntKerosene_keller_first_order_erratum`.
* Keller-box FD momentum: `tendsto_paperKellerMomentumFD_div_h`, `swcntKerosene_keller_fd_erratum`.
* Newton coefficients and residuals: `paperNewtonD5`, `paperNewtonE1`, `paperNewtonE2`,
  `paperNewtonE5`, `paperNewtonE7`, `paperNewtonR4`, `paperNewtonR5`,
  `concreteBlock_newton_coeffs_erratum`.
* Zero-increment BCs and `[D_1]`: `satisfiesLinearizedKellerBC_of_zeroIncrement`,
  `concreteBlock_zeroIncrementBC_no_solution`, `concreteBlock_paperBlockD1_erratum`.
* Block LU recursion: `errataThreeCellGrid`, `errataThreeCellState`,
  `errataThreeCell_blockLU_recursion_erratum`.

## Source correspondence

* Section 2 and Section 2.2: `Fr`, `M`, `R`, `Re_x`, skin-friction, and Nusselt scalings.
* Section 3.1: five-component `bvp4c` energy equation.
* Section 3.2.1--3.2.4: Keller-box first-order system, slip BC, FD momentum, Newton entries,
  zero-increment BCs, `[D_1]`, and block LU recursion.

## Formalization Notes

All ten items are proved against `Second_Paper.tex` on
non-degenerate physical configurations, exact ODE solutions, and Keller-box Newton grids.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix
open PaperLib.Matrix

noncomputable section

namespace Papers.arxiv_2211_04028

/-! ### Shared Helpers -/

private lemma exactExpF_derivs {p : ODEParams} {c : ℝ} (hc : c ≠ 0)
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    rayDeriv (exactExpF p c) η = (1 / (1 + p.A1 * p.lam * c)) * Real.exp (-c * η) ∧
    rayDeriv2 (exactExpF p c) η = -(c / (1 + p.A1 * p.lam * c)) * Real.exp (-c * η) ∧
    rayDeriv3 (exactExpF p c) η = (c ^ 2 / (1 + p.A1 * p.lam * c)) * Real.exp (-c * η) := by
  let a : ℝ := 1 / (c * (1 + p.A1 * p.lam * c))
  have hd_lin : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul (-c)
  have hd_aux : ∀ k x : ℝ, HasDerivWithinAt (fun t ↦ k * Real.exp (-c * t))
      (-k * c * Real.exp (-c * x)) (Set.Ici 0) x := fun k x ↦
    (((hd_lin x).exp.const_mul k).congr_deriv (by ring)).hasDerivWithinAt
  have hd1 : ∀ x : ℝ, HasDerivWithinAt (exactExpF p c)
      ((1 / (1 + p.A1 * p.lam * c)) * Real.exp (-c * x)) (Set.Ici 0) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ p.S + a * (1 - Real.exp (-c * t)))
        ((1 / (1 + p.A1 * p.lam * c)) * Real.exp (-c * x)) x :=
      ((((hd_lin x).exp.const_sub 1).const_mul a).const_add p.S).congr_deriv
        (by dsimp only [a]; field_simp [hc])
    rw [show (fun t ↦ p.S + a * (1 - Real.exp (-c * t))) = exactExpF p c from
      funext fun t ↦ (exactExpF_def p c ▸ rfl)] at h1
    exact h1.hasDerivWithinAt
  have hr1 : ∀ x ∈ Set.Ici (0 : ℝ), rayDeriv (exactExpF p c) x =
      (1 / (1 + p.A1 * p.lam * c)) * Real.exp (-c * x) :=
    fun x hx ↦ rayDeriv_eq_of_hasDerivWithinAt hx (hd1 x)
  have hr2 : ∀ x ∈ Set.Ici (0 : ℝ), rayDeriv2 (exactExpF p c) x =
      -(c / (1 + p.A1 * p.lam * c)) * Real.exp (-c * x) := fun x hx ↦ by
    rw [rayDeriv2_apply]; exact rayDeriv_eq_of_hasDerivWithinAt hx
      (((hd_aux (1 / (1 + p.A1 * p.lam * c)) x).congr_deriv (by ring)).congr hr1 (hr1 x hx))
  have hd3 : HasDerivWithinAt (rayDeriv2 (exactExpF p c))
      ((c ^ 2 / (1 + p.A1 * p.lam * c)) * Real.exp (-c * η)) (Set.Ici 0) η :=
    ((hd_aux (-(c / (1 + p.A1 * p.lam * c))) η).congr_deriv (by ring)).congr hr2 (hr2 η hη)
  exact ⟨hr1 η hη, hr2 η hη, by rw [rayDeriv3_apply]; exact rayDeriv_eq_of_hasDerivWithinAt hη hd3⟩

private lemma exactExpTheta_derivs {p : ODEParams} {c : ℝ} {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    rayDeriv (exactExpTheta p c) η = -(c / (1 + p.del * c)) * Real.exp (-c * η) ∧
    rayDeriv2 (exactExpTheta p c) η = (c ^ 2 / (1 + p.del * c)) * Real.exp (-c * η) := by
  let B : ℝ := 1 / (1 + p.del * c)
  have hd_lin : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul (-c)
  have hd1 : ∀ x : ℝ, HasDerivWithinAt (exactExpTheta p c)
      (-(c / (1 + p.del * c)) * Real.exp (-c * x)) (Set.Ici 0) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ B * Real.exp (-c * t))
        (-(c / (1 + p.del * c)) * Real.exp (-c * x)) x :=
      ((hd_lin x).exp.const_mul B).congr_deriv (by dsimp only [B]; ring)
    rw [show (fun t ↦ B * Real.exp (-c * t)) = exactExpTheta p c from
      funext fun t ↦ (exactExpTheta_def p c ▸ rfl)] at h1
    exact h1.hasDerivWithinAt
  have hr1 : ∀ x ∈ Set.Ici (0 : ℝ), rayDeriv (exactExpTheta p c) x =
      -(c / (1 + p.del * c)) * Real.exp (-c * x) :=
    fun x hx ↦ rayDeriv_eq_of_hasDerivWithinAt hx (hd1 x)
  have hd2 : HasDerivWithinAt (rayDeriv (exactExpTheta p c))
      ((c ^ 2 / (1 + p.del * c)) * Real.exp (-c * η)) (Set.Ici 0) η :=
    ((((hd_lin η).exp.const_mul (-(c / (1 + p.del * c)))).congr_deriv
      (by ring)).hasDerivWithinAt).congr hr1 (hr1 η hη)
  exact ⟨hr1 η hη, by rw [rayDeriv2_apply]; exact rayDeriv_eq_of_hasDerivWithinAt hη hd2⟩

private lemma swcntKerosene_A1_bounds :
    1 < viscDensityRatioA1 keroseneOilPr21 swcntSpec 0.05 ∧
      viscDensityRatioA1 keroseneOilPr21 swcntSpec 0.05 < 2 := by
  have hsub : (0 : ℝ) < 1 - 0.05 := by norm_num
  have hpow_pos : 0 < (1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hsub _
  have hpow_gt : (1 / 2 : ℝ) < (1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) := by
    have h3 : (1 - 0.05 : ℝ) ^ (3 : ℝ) ≤ (1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hsub (by norm_num) (by norm_num)
    rw [show (1 - 0.05 : ℝ) ^ (3 : ℝ) = (1 - 0.05 : ℝ) ^ (3 : ℕ) by norm_cast] at h3
    linarith [show (1 / 2 : ℝ) < (1 - 0.05 : ℝ) ^ (3 : ℕ) by norm_num]
  have hsq : ((1 - 0.05 : ℝ) ^ (5 / 2 : ℝ)) ^ 2 = (1 - 0.05 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsub.le]; norm_num
  let r : ℝ := 1 - 0.05 + 0.05 * (2600 / 783)
  have hr_gt : 1 < r := by dsimp only [r]; norm_num
  have hden_pos : 0 < (1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) * r := mul_pos hpow_pos (by linarith)
  have hden_sq_lt1 : ((1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) * r) ^ 2 < 1 := by
    rw [mul_pow, hsq]; dsimp only [r]; norm_num
  have hden_lt1 : (1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) * r < 1 := by nlinarith
  have hden_gt_half : (1 / 2 : ℝ) < (1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) * r := by nlinarith
  rw [viscDensityRatioA1_def, keroseneOilPr21_ρf, swcntSpec_ρs]
  change 1 < 1 / ((1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) * r) ∧ 1 / ((1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) * r) < 2
  exact ⟨one_lt_one_div hden_pos hden_lt1, (div_lt_iff₀ hden_pos).mpr (by linarith)⟩

/-! ### 1. Forchheimer Parameter (`Fr` vs `2 L F`) -/

/-- Positive boundary-layer configuration with unit permeability `K₁ = 1` and
`F = c_b / (√K₁ L) = 1` witnessing the `Fr` scaling discrepancy. -/
def errataPorousConfig : BoundaryLayerConfig where
  base := keroseneOilPr21; cnt := swcntSpec; φ := 0.05; L := 1; U0 := 1; B0 := 1; σ := 1
  K1 := fun _ ↦ 1; cb := 1; F := 1; σStar := 1; kStar := 1; TInf := 1; T0 := 1; V0 := 1
  N1 := 1; D1 := 1
/-- Definitional unfolding of `errataPorousConfig`. -/
theorem errataPorousConfig_def : errataPorousConfig = {
    base := keroseneOilPr21, cnt := swcntSpec, φ := 0.05, L := 1, U0 := 1, B0 := 1, σ := 1,
    K1 := fun _ ↦ 1, cb := 1, F := 1, σStar := 1, kStar := 1, TInf := 1, T0 := 1, V0 := 1,
    N1 := 1, D1 := 1 } := rfl
/-- Verification that `errataPorousConfig` satisfies all standing positivity requirements. -/
theorem errataPorousConfig_isPositive : IsPositiveBoundaryConfig errataPorousConfig := by
  rw [isPositiveBoundaryConfig_iff, errataPorousConfig_def]
  exact ⟨isPositiveFluid_keroseneOilPr21, isPositiveNanoparticle_swcntSpec,
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun _ ↦ by norm_num⟩

/-- Under `F = c_b / (√(K₁ x) L)`, `2 L F = 4 * paperForchheimer cfg x` and strictly differs
from `paperForchheimer cfg x` whenever `c_b ≠ 0`. -/
theorem effectiveODEParams_Fr_eq_four_mul_paperForchheimer {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) (Kval x : ℝ)
    (hF : cfg.F = cfg.cb / (Real.sqrt (cfg.K1 x) * cfg.L)) :
    (effectiveODEParams cfg Kval).Fr = 4 * paperForchheimer cfg x ∧
      (cfg.cb ≠ 0 → paperForchheimer cfg x ≠ (effectiveODEParams cfg Kval).Fr) := by
  have hK1 : 0 < Real.sqrt (cfg.K1 x) := Real.sqrt_pos.mpr (hcfg.K1_pos x)
  have hL : 0 < cfg.L := hcfg.L_pos
  have hFr : (effectiveODEParams cfg Kval).Fr = 4 * paperForchheimer cfg x := by
    rw [effectiveODEParams_Fr, paperForchheimer_def, hF]; field_simp [hK1.ne', hL.ne']; ring
  refine ⟨hFr, fun hcb heq ↦ ?_⟩
  rw [hFr] at heq; have hp0 : paperForchheimer cfg x = 0 := by linarith
  rw [paperForchheimer_def, div_eq_zero_iff] at hp0; exact hcb (hp0.resolve_right (by positivity))

/-- Concrete witness on `errataPorousConfig` at `x = 0`: `paperForchheimer = 1 / 2 ≠ 2 = Fr`. -/
theorem errataPorousConfig_forchheimer_ne (Kval : ℝ) :
    paperForchheimer errataPorousConfig 0 = 1 / 2 ∧
      (effectiveODEParams errataPorousConfig Kval).Fr = 2 ∧
      paperForchheimer errataPorousConfig 0 ≠ (effectiveODEParams errataPorousConfig Kval).Fr := by
  have hF : errataPorousConfig.F = errataPorousConfig.cb /
      (Real.sqrt (errataPorousConfig.K1 0) * errataPorousConfig.L) := by
    rw [errataPorousConfig_def]; norm_num
  have hrel := effectiveODEParams_Fr_eq_four_mul_paperForchheimer errataPorousConfig_isPositive
    Kval 0 hF
  have hp : paperForchheimer errataPorousConfig 0 = 1 / 2 := by
    rw [paperForchheimer_def, errataPorousConfig_def]; norm_num
  exact ⟨hp, by linarith [hrel.1], hrel.2 (by rw [errataPorousConfig_def]; norm_num)⟩

/-! ### 2. Magnetic Parameter (`M` with `ρ_f` vs `ρ_{nf}`) -/

/-- Whenever `0 < φ`, `ρ_f ≠ ρ_s`, `σ ≠ 0`, and `B_0 ≠ 0`, `paperMagnetic` strictly differs from
`(effectiveODEParams cfg Kval).M`. -/
theorem paperMagnetic_ne_effectiveODEParams_M {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) (hφ : 0 < cfg.φ) (hρ : cfg.base.ρf ≠ cfg.cnt.ρs)
    (hσ : cfg.σ ≠ 0) (hB0 : cfg.B0 ≠ 0) (Kval : ℝ) :
    paperMagnetic cfg ≠ (effectiveODEParams cfg Kval).M := by
  rw [paperMagnetic_def, effectiveODEParams_M]; intro heq
  have hρf := hcfg.base_pos.ρf_pos; have hρnf := hcfg.rhoNF_pos
  have hU0 := hcfg.U0_pos; have hL := hcfg.L_pos
  have hρeq : cfg.base.ρf = nanoDensity cfg.base cfg.cnt cfg.φ := by
    field_simp [hρf.ne', hρnf.ne', hU0.ne'] at heq; exact heq.symm
  rw [nanoDensity_def] at hρeq
  have hdiff : cfg.φ * (cfg.cnt.ρs - cfg.base.ρf) = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).elim (fun h ↦ hφ.ne' h) (fun h ↦ hρ (sub_eq_zero.mp h).symm)

/-- Instantiation on `swcntKeroseneConfig` and `swcntKerosenePDE_sol`: replacing `p.M` by
`paperMagnetic swcntKeroseneConfig` makes the reduced momentum residual nonzero at `η = 0`. -/
theorem swcntKerosene_magnetic_erratum :
    let Kval := 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 * 1 / (1 * 1)
    let p := effectiveODEParams swcntKeroseneConfig Kval
    let pMag : ODEParams := { p with M := paperMagnetic swcntKeroseneConfig }
    paperMagnetic swcntKeroseneConfig ≠ p.M ∧
      momentumODEResidual pMag (exactExpF p 2) 0 ≠ 0 := by
  intro Kval p pMag
  have hcfg := swcntKeroseneConfig_isPositive
  have hne : paperMagnetic swcntKeroseneConfig ≠ p.M :=
    paperMagnetic_ne_effectiveODEParams_M hcfg (by rw [swcntKeroseneConfig_def]; norm_num)
      (by rw [swcntKeroseneConfig_def, keroseneOilPr21_ρf, swcntSpec_ρs]; norm_num)
      (by rw [swcntKeroseneConfig_def]; norm_num) (by rw [swcntKeroseneConfig_def]; norm_num) Kval
  refine ⟨hne, fun hzero ↦ ?_⟩
  have hres0 := (swcntKerosenePDE_sol).1.1.momentumODEResidual_eq_zero self_mem_Ici
  have hlam : 0 ≤ p.lam := by rw [effectiveODEParams_lam, swcntKeroseneConfig_def]; positivity
  have hf'pos : 0 < rayDeriv (exactExpF p 2) 0 := exactExpF_rayDeriv_pos
    (by rw [effectiveODEParams_A1]; exact hcfg.A1_pos) hlam two_pos 0 self_mem_Ici
  have hdiff : momentumODEResidual pMag (exactExpF p 2) 0 -
      momentumODEResidual p (exactExpF p 2) 0 =
      (p.M - paperMagnetic swcntKeroseneConfig) * rayDeriv (exactExpF p 2) 0 := by
    simp only [momentumODEResidual_apply, pMag]; ring
  rw [hzero, hres0, sub_zero] at hdiff
  exact (mul_eq_zero.mp hdiff.symm).elim (fun h ↦ hne (sub_eq_zero.mp h).symm) hf'pos.ne'

/-! ### 3. Radiation Coefficient (`(4/3) R` vs `16 σ^* T_∞^3 / (3 k^* ν_f (ρ C_p)_{nf})`) -/

/-- Exact ratio relating the radiation term in `effectiveODEParams.Cθ` to `paperRadiationCoeff`. -/
theorem effectiveODEParams_Cθ_sub_eq_paperRadiationCoeff_mul {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) (Kval x : ℝ) :
    (effectiveODEParams cfg Kval).Cθ -
        energyDiffusivityCoeff cfg.base cfg.cnt (basePrandtl cfg.base) cfg.φ =
      paperRadiationCoeff cfg x * (nanoThermalConductivity cfg.base cfg.cnt cfg.φ /
          (baseKinematicViscosity cfg.base * nanoHeatCapacity cfg.base cfg.cnt cfg.φ)) := by
  have hk := (nanoThermalConductivity_pos hcfg.base_pos hcfg.cnt_pos hcfg.φ_mem).ne'
  rw [effectiveODEParams_Cθ, rosselandFluxCoeff_def, paperRadiationCoeff_def]
  field_simp [hk, hcfg.nuF_pos.ne', hcfg.heatCapNF_pos.ne', hcfg.kStar_pos.ne']; ring

/-- Instantiation on `swcntKeroseneConfig` and `swcntKerosenePDE_sol`: replacing the radiation
contribution in `p.Cθ` by `paperRadiationCoeff swcntKeroseneConfig 0` breaks `Cθ` and makes the
reduced energy ODE residual nonzero at `η = 0`. -/
theorem swcntKerosene_radiation_erratum :
    let Kval := 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 * 1 / (1 * 1)
    let p := effectiveODEParams swcntKeroseneConfig Kval
    let E0 := energyDiffusivityCoeff swcntKeroseneConfig.base swcntKeroseneConfig.cnt
      (basePrandtl swcntKeroseneConfig.base) swcntKeroseneConfig.φ
    let pRad : ODEParams := { p with Cθ := E0 + paperRadiationCoeff swcntKeroseneConfig 0 }
    paperRadiationCoeff swcntKeroseneConfig 0 ≠ p.Cθ - E0 ∧
      energyODEResidual pRad (exactExpF p 2) (exactExpTheta p 2) 0 ≠ 0 := by
  intro Kval p E0 pRad
  have hcfg := swcntKeroseneConfig_isPositive
  have hrel := effectiveODEParams_Cθ_sub_eq_paperRadiationCoeff_mul hcfg Kval 0
  have hσ := hcfg.2.2.2.2.2.2.1; have hT := hcfg.2.2.2.2.2.2.2.1; have hk := hcfg.kStar_pos
  have hknf := nanoThermalConductivity_pos hcfg.base_pos hcfg.cnt_pos hcfg.φ_mem
  have hrad_pos : 0 < paperRadiationCoeff swcntKeroseneConfig 0 := by
    rw [paperRadiationCoeff_def]; positivity
  have hratio_lt : nanoThermalConductivity swcntKeroseneConfig.base swcntKeroseneConfig.cnt
      swcntKeroseneConfig.φ / (baseKinematicViscosity swcntKeroseneConfig.base *
        nanoHeatCapacity swcntKeroseneConfig.base swcntKeroseneConfig.cnt swcntKeroseneConfig.φ)
      < 1 := by
    rw [swcntKeroseneConfig_def]; dsimp only []
    have hk_lt : nanoThermalConductivity keroseneOilPr21 swcntSpec 0.05 < 1 / 4 := by
      rw [nanoThermalConductivity_def, nanoThermalConductivityDenom_def, keroseneOilPr21_kf,
        swcntSpec_ks]; norm_num
    have hν_gt : 1 / 1000000 < baseKinematicViscosity keroseneOilPr21 := by
      rw [baseKinematicViscosity_def, keroseneOilPr21_μf, keroseneOilPr21_ρf]; norm_num
    have hcp_gt : 1000000 < nanoHeatCapacity keroseneOilPr21 swcntSpec 0.05 := by
      rw [nanoHeatCapacity_def, keroseneOilPr21_ρf, keroseneOilPr21_cpF, swcntSpec_ρs,
        swcntSpec_cpS]; norm_num
    have hden_gt : 1 < baseKinematicViscosity keroseneOilPr21 *
        nanoHeatCapacity keroseneOilPr21 swcntSpec 0.05 := by nlinarith
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hne : paperRadiationCoeff swcntKeroseneConfig 0 ≠ p.Cθ - E0 := by
    dsimp only [p, E0]; rw [hrel]; intro heq; nlinarith
  refine ⟨hne, fun hzero ↦ ?_⟩
  have hres0 := (swcntKerosenePDE_sol).1.2.energyODEResidual_eq_zero self_mem_Ici
  have hdel_pos : 0 ≤ p.del := by rw [effectiveODEParams_del, swcntKeroseneConfig_def]; positivity
  have hθ2_pos : 0 < rayDeriv2 (exactExpTheta p 2) 0 := by
    rw [(exactExpTheta_derivs (p := p) (c := 2) self_mem_Ici).2, mul_zero, Real.exp_zero, mul_one]
    exact div_pos (by norm_num) (by linarith)
  have hdiff : energyODEResidual pRad (exactExpF p 2) (exactExpTheta p 2) 0 -
      energyODEResidual p (exactExpF p 2) (exactExpTheta p 2) 0 =
      (pRad.Cθ - p.Cθ) * rayDeriv2 (exactExpTheta p 2) 0 := by
    simp only [energyODEResidual_apply, pRad]; ring
  rw [hzero, hres0, sub_zero] at hdiff
  rcases mul_eq_zero.mp hdiff.symm with hC | hθ2
  · have : pRad.Cθ = p.Cθ := sub_eq_zero.mp hC; dsimp only [pRad] at this; exact hne (by linarith)
  · exact hθ2_pos.ne' hθ2

/-! ### 4. Local Reynolds Number (`Re_x = U_w / ν_f`) -/

/-- Instantiation on `swcntKeroseneConfig` and `swcntKerosenePDE_sol` at `x = 3`:
`paperReynolds` omits both `2 L` and `x`, violating both the reduced skin-friction and Nusselt
identities. -/
theorem swcntKerosene_reynolds_erratum :
    let Kval := 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 * 1 / (1 * 1)
    let p := effectiveODEParams swcntKeroseneConfig Kval
    paperReynolds swcntKeroseneConfig 3 ≠ reynoldsSheet swcntKeroseneConfig 3 ∧
    paperReynolds swcntKeroseneConfig 3 ≠ reynoldsLocalX swcntKeroseneConfig 3 ∧
    Real.sqrt (paperReynolds swcntKeroseneConfig 3) *
        skinFrictionCoeff swcntKeroseneConfig (similarityU swcntKeroseneConfig (exactExpF p 2)) 3 ≠
      (1 / (1 - swcntKeroseneConfig.φ) ^ (5 / 2 : ℝ)) * rayDeriv2 (exactExpF p 2) 0 ∧
    (Real.sqrt (paperReynolds swcntKeroseneConfig 3))⁻¹ *
        localNusseltNumber swcntKeroseneConfig
          (similarityTemp swcntKeroseneConfig (exactExpTheta p 2)) 3 ≠
      -(nanoThermalConductivity swcntKeroseneConfig.base swcntKeroseneConfig.cnt
          swcntKeroseneConfig.φ / swcntKeroseneConfig.base.kf) *
        Real.sqrt (3 / (2 * swcntKeroseneConfig.L)) * rayDeriv (exactExpTheta p 2) 0 := by
  intro Kval p
  have hcfg := swcntKeroseneConfig_isPositive; have hode := (swcntKerosenePDE_sol).1
  have hν_pos := hcfg.nuF_pos
  have hpr_pos : 0 < paperReynolds swcntKeroseneConfig 3 := by
    rw [paperReynolds_def]; exact div_pos (stretchingVelocity_pos hcfg 3) hν_pos
  have h_sheet_gt : paperReynolds swcntKeroseneConfig 3 < reynoldsSheet swcntKeroseneConfig 3 := by
    rw [paperReynolds_def, reynoldsSheet_def, show swcntKeroseneConfig.L = 1 by
      rw [swcntKeroseneConfig_def]]
    exact div_lt_div_of_pos_right (by linarith [stretchingVelocity_pos hcfg 3]) hν_pos
  have h_loc_gt : paperReynolds swcntKeroseneConfig 3 < reynoldsLocalX swcntKeroseneConfig 3 := by
    rw [paperReynolds_def, reynoldsLocalX_def]
    exact div_lt_div_of_pos_right (by linarith [stretchingVelocity_pos hcfg 3]) hν_pos
  have hdel : 0 ≤ p.del := by rw [effectiveODEParams_del, swcntKeroseneConfig_def]; positivity
  have hf2_ne : rayDeriv2 (exactExpF p 2) 0 ≠ 0 := by
    have hA1 : 0 < p.A1 := by rw [effectiveODEParams_A1]; exact hcfg.A1_pos
    have hlam : 0 ≤ p.lam := by rw [effectiveODEParams_lam, swcntKeroseneConfig_def]; positivity
    rw [(exactExpF_derivs (p := p) (c := 2) two_ne_zero self_mem_Ici).2.1,
      mul_zero, Real.exp_zero, mul_one]
    exact neg_ne_zero.mpr (div_pos two_pos (by positivity)).ne'
  have hθ1_ne : rayDeriv (exactExpTheta p 2) 0 ≠ 0 := by
    rw [(exactExpTheta_derivs (p := p) (c := 2) self_mem_Ici).1, mul_zero, Real.exp_zero, mul_one]
    exact neg_ne_zero.mpr (div_pos two_pos (by positivity)).ne'
  have hsf := sqrt_reynolds_skinFriction_eq hcfg 3 (hode.1.hasDerivWithinAt_rayDeriv self_mem_Ici)
  have hnu := inv_sqrt_reynolds_nusselt_eq hcfg (by norm_num : (0 : ℝ) < 3)
    (hode.2.hasDerivWithinAt_theta self_mem_Ici)
  have hsf_rhs_ne : (1 / (1 - swcntKeroseneConfig.φ) ^ (5 / 2 : ℝ)) *
      rayDeriv2 (exactExpF p 2) 0 ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr hcfg.φ_mem.2) _).ne') hf2_ne
  have hnu_rhs_ne : -(nanoThermalConductivity swcntKeroseneConfig.base swcntKeroseneConfig.cnt
      swcntKeroseneConfig.φ / swcntKeroseneConfig.base.kf) *
      Real.sqrt (3 / (2 * swcntKeroseneConfig.L)) * rayDeriv (exactExpTheta p 2) 0 ≠ 0 := by
    have hk := (nanoThermalConductivity_pos hcfg.base_pos hcfg.cnt_pos hcfg.φ_mem).ne'
    have hrt : Real.sqrt (3 / (2 * swcntKeroseneConfig.L)) ≠ 0 :=
      (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos two_pos hcfg.L_pos))).ne'
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hk hcfg.base_pos.kf_pos.ne')) hrt)
      hθ1_ne
  refine ⟨h_sheet_gt.ne, h_loc_gt.ne, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [← hsf] at heq
    have hcf_ne : skinFrictionCoeff swcntKeroseneConfig
        (similarityU swcntKeroseneConfig (exactExpF p 2)) 3 ≠ 0 :=
      fun h0 ↦ by rw [h0, mul_zero] at hsf; exact hsf_rhs_ne hsf.symm
    exact (Real.sqrt_lt_sqrt hpr_pos.le h_sheet_gt).ne (mul_right_cancel₀ hcf_ne heq)
  · rw [← hnu] at heq
    have hnu_ne : localNusseltNumber swcntKeroseneConfig
        (similarityTemp swcntKeroseneConfig (exactExpTheta p 2)) 3 ≠ 0 :=
      fun h0 ↦ by rw [h0, mul_zero] at hnu; exact hnu_rhs_ne hnu.symm
    exact (Real.sqrt_lt_sqrt hpr_pos.le h_loc_gt).ne (inv_inj.mp (mul_right_cancel₀ hnu_ne heq))

/-! ### 5. First-Order `bvp4c` Energy Equation (`paperBvp4cThetaSecond`) -/

/-- Strict arithmetic inequality showing the printed `bvp4c` energy factor `1 / E₀ + (3 / 4) r`
always exceeds the exact reciprocal `1 / (E₀ + (4 / 3) r)` when `0 < E₀` and `0 < r`. -/
theorem inv_add_radiation_lt {E0 r : ℝ} (hE0 : 0 < E0) (hr : 0 < r) :
    1 / (E0 + (4 / 3 : ℝ) * r) < 1 / E0 + (3 / 4 : ℝ) * r := by
  have h1 : 1 / (E0 + (4 / 3 : ℝ) * r) < 1 / E0 := one_div_lt_one_div_of_lt hE0 (by linarith)
  linarith

/-- Instantiation on `swcntKerosenePDE_sol`: `bvp4cVectorField p h0 4` equals `θ''(0)`, while
`paperBvp4cThetaSecond` strictly exceeds `θ''(0)` under both effective and printed radiation
parameters. -/
theorem swcntKerosene_bvp4c_erratum :
    let Kval := 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 * 1 / (1 * 1)
    let p := effectiveODEParams swcntKeroseneConfig Kval
    let f := exactExpF p 2; let θ := exactExpTheta p 2
    let h0 : Fin 5 → ℝ := ![f 0, rayDeriv f 0, rayDeriv2 f 0, θ 0, rayDeriv θ 0]
    let pr := basePrandtl swcntKeroseneConfig.base
    let kRatio := nanoThermalConductivity swcntKeroseneConfig.base swcntKeroseneConfig.cnt
      swcntKeroseneConfig.φ / swcntKeroseneConfig.base.kf
    let rhoCpRatio := nanoHeatCapacity swcntKeroseneConfig.base swcntKeroseneConfig.cnt
      swcntKeroseneConfig.φ / (swcntKeroseneConfig.base.ρf * swcntKeroseneConfig.base.cpF)
    let rEff := (3 / 4 : ℝ) * (rosselandFluxCoeff swcntKeroseneConfig.σStar
      swcntKeroseneConfig.kStar swcntKeroseneConfig.TInf /
      (baseKinematicViscosity swcntKeroseneConfig.base *
        nanoHeatCapacity swcntKeroseneConfig.base swcntKeroseneConfig.cnt swcntKeroseneConfig.φ))
    let rPaper := 4 * swcntKeroseneConfig.σStar * swcntKeroseneConfig.TInf ^ 3 /
      (nanoThermalConductivity swcntKeroseneConfig.base swcntKeroseneConfig.cnt
        swcntKeroseneConfig.φ * swcntKeroseneConfig.kStar)
    bvp4cVectorField p h0 4 = rayDeriv2 θ 0 ∧
      rayDeriv2 θ 0 < paperBvp4cThetaSecond pr kRatio rhoCpRatio rEff (h0 0) (h0 1) (h0 3) (h0 4) ∧
      rayDeriv2 θ 0 <
        paperBvp4cThetaSecond pr kRatio rhoCpRatio rPaper (h0 0) (h0 1) (h0 3) (h0 4) := by
  intro Kval p f θ h0 pr kRatio rhoCpRatio rEff rPaper
  have hcfg := swcntKeroseneConfig_isPositive; have hode := (swcntKerosenePDE_sol).1
  have hσ := hcfg.2.2.2.2.2.2.1; have hT := hcfg.2.2.2.2.2.2.2.1
  have hk := hcfg.kStar_pos; have hν := hcfg.nuF_pos; have hcp := hcfg.heatCapNF_pos
  have hknf := nanoThermalConductivity_pos hcfg.base_pos hcfg.cnt_pos hcfg.φ_mem
  have hE0_pos := energyDiffusivityCoeff_pos hcfg.base_pos hcfg.cnt_pos
    (basePrandtl_pos hcfg.base_pos) hcfg.φ_mem
  have hCθ_pos : 0 < p.Cθ := by
    rw [effectiveODEParams_Cθ]
    have hrad : 0 < rosselandFluxCoeff swcntKeroseneConfig.σStar swcntKeroseneConfig.kStar
        swcntKeroseneConfig.TInf / (baseKinematicViscosity swcntKeroseneConfig.base *
          nanoHeatCapacity swcntKeroseneConfig.base swcntKeroseneConfig.cnt
          swcntKeroseneConfig.φ) := by rw [rosselandFluxCoeff_def]; positivity
    exact add_pos hE0_pos hrad
  have hres := hode.2.energyODEResidual_eq_zero self_mem_Ici
  rw [energyODEResidual_apply] at hres
  change p.Cθ * rayDeriv2 θ 0 - rayDeriv f 0 * θ 0 + f 0 * rayDeriv θ 0 = 0 at hres
  have h0eq : h0 1 * h0 3 - h0 0 * h0 4 = p.Cθ * rayDeriv2 θ 0 := by
    simp only [h0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hb4 : bvp4cVectorField p h0 4 = rayDeriv2 θ 0 := by
    rw [bvp4cVectorField_apply_four, h0eq, ← mul_assoc, one_div_mul_cancel hCθ_pos.ne', one_mul]
  have hdel_pos : 0 ≤ p.del := by rw [effectiveODEParams_del, swcntKeroseneConfig_def]; positivity
  have hθ2_pos : 0 < rayDeriv2 θ 0 := by
    dsimp only [θ]; rw [(exactExpTheta_derivs (p := p) (c := 2) self_mem_Ici).2, mul_zero,
      Real.exp_zero, mul_one]; exact div_pos (by norm_num) (by linarith)
  have hpr_eq : pr * (rhoCpRatio / kRatio) = 1 / energyDiffusivityCoeff swcntKeroseneConfig.base
      swcntKeroseneConfig.cnt pr swcntKeroseneConfig.φ := by
    rw [energyDiffusivityCoeff_def]; dsimp only [kRatio, rhoCpRatio]
    have hρcp_ne := mul_ne_zero hcfg.base_pos.ρf_pos.ne' hcfg.base_pos.cpF_pos.ne'
    field_simp [(basePrandtl_pos hcfg.base_pos).ne', hcfg.base_pos.kf_pos.ne', hknf.ne', hcp.ne',
      hρcp_ne]
  have hCθ_eq : p.Cθ = energyDiffusivityCoeff swcntKeroseneConfig.base swcntKeroseneConfig.cnt pr
      swcntKeroseneConfig.φ + (4 / 3 : ℝ) * rEff := by
    rw [effectiveODEParams_Cθ]; dsimp only [pr, rEff]; ring
  have hrEff_pos : 0 < rEff := by dsimp only [rEff]; rw [rosselandFluxCoeff_def]; positivity
  have hrPaper_pos : 0 < rPaper := by dsimp only [rPaper]; positivity
  have hprod_eq : ∀ r : ℝ,
      paperBvp4cThetaSecond pr kRatio rhoCpRatio r (h0 0) (h0 1) (h0 3) (h0 4) =
      (1 / energyDiffusivityCoeff swcntKeroseneConfig.base swcntKeroseneConfig.cnt pr
          swcntKeroseneConfig.φ + (3 / 4 : ℝ) * r) * (p.Cθ * rayDeriv2 θ 0) := fun r ↦ by
    rw [paperBvp4cThetaSecond_apply, hpr_eq, h0eq]
  have hlt_eff : 1 < (1 / energyDiffusivityCoeff swcntKeroseneConfig.base swcntKeroseneConfig.cnt pr
      swcntKeroseneConfig.φ + (3 / 4 : ℝ) * rEff) * p.Cθ := by
    have h1 := inv_add_radiation_lt hE0_pos hrEff_pos
    rw [← hCθ_eq, one_div] at h1; exact (inv_lt_iff_one_lt_mul₀ hCθ_pos).mp h1
  have hlt_paper : 1 < (1 / energyDiffusivityCoeff swcntKeroseneConfig.base swcntKeroseneConfig.cnt
      pr swcntKeroseneConfig.φ + (3 / 4 : ℝ) * rPaper) * p.Cθ := by
    have h1 : 1 / p.Cθ < 1 / energyDiffusivityCoeff swcntKeroseneConfig.base swcntKeroseneConfig.cnt
        pr swcntKeroseneConfig.φ := by
      rw [hCθ_eq]; exact one_div_lt_one_div_of_lt hE0_pos (by linarith)
    exact (inv_lt_iff_one_lt_mul₀ hCθ_pos).mp (by rw [← one_div]; linarith)
  refine ⟨hb4, ?_, ?_⟩
  · rw [hprod_eq rEff, ← mul_assoc]; nlinarith [hlt_eff, hθ2_pos]
  · rw [hprod_eq rPaper, ← mul_assoc]; nlinarith [hlt_paper, hθ2_pos]

/-! ### 6. Keller-Box First-Order Momentum Equation and Slip Boundary Condition -/

/-- Instantiation on `swcntKerosenePDE_sol`: `A₁ ≠ 1`, `0 < λ`, and `f''(0) < 0 < f'(0)`, so both
`paperKellerMomentumFirstOrder` and `paperKellerSlipBC` fail on the first-order solution. -/
theorem swcntKerosene_keller_first_order_erratum :
    let Kval := 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 * 1 / (1 * 1)
    let p := effectiveODEParams swcntKeroseneConfig Kval
    let f := exactExpF p 2; let θ := exactExpTheta p 2
    IsKellerFirstOrderSol p f (rayDeriv f) (rayDeriv2 f) θ (rayDeriv θ) ∧
      p.A1 ≠ 1 ∧ 0 < p.lam ∧ rayDeriv2 f 0 < 0 ∧ 0 < rayDeriv f 0 ∧
      paperKellerMomentumFirstOrder p (f 0) (rayDeriv f 0) (rayDeriv2 f 0) (rayDeriv3 f 0) ≠ 0 ∧
      rayDeriv f 0 ≠ paperKellerSlipBC p (rayDeriv2 f 0) := by
  intro Kval p f θ
  have hcfg := swcntKeroseneConfig_isPositive; have hode := (swcntKerosenePDE_sol).1
  have hk := (isReducedODEBVPSol_iff_isKellerFirstOrderSol p f θ).mp hode
  have hA1_gt : 1 < p.A1 := by
    rw [effectiveODEParams_A1, swcntKeroseneConfig_def]; exact swcntKerosene_A1_bounds.1
  have hlam_pos : 0 < p.lam := by
    rw [effectiveODEParams_lam, swcntKeroseneConfig_def]
    have hν := baseKinematicViscosity_pos isPositiveFluid_keroseneOilPr21; dsimp only []; positivity
  have hden_pos : 0 < 1 + p.A1 * p.lam * 2 := by nlinarith [hA1_gt, hlam_pos]
  have hf_der := exactExpF_derivs (p := p) (c := 2) two_ne_zero self_mem_Ici
  have hf'_pos : 0 < rayDeriv f 0 := by
    dsimp only [f]; rw [hf_der.1, mul_zero, Real.exp_zero, mul_one]; exact div_pos one_pos hden_pos
  have hf''_neg : rayDeriv2 f 0 < 0 := by
    dsimp only [f]; rw [hf_der.2.1, mul_zero, Real.exp_zero, mul_one]
    exact neg_neg_iff_pos.mpr (div_pos two_pos hden_pos)
  have hM_pos : 0 < p.M := by
    rw [effectiveODEParams_M, swcntKeroseneConfig_def]
    have hρ := hcfg.rhoNF_pos; rw [swcntKeroseneConfig_def] at hρ; dsimp only [] at hρ ⊢; positivity
  have hmom0 := hk.momentum_eq_zero self_mem_Ici
  rw [← hk.rayDeriv3_f_eq_rayDeriv_n self_mem_Ici] at hmom0
  have hmom_paper : paperKellerMomentumFirstOrder p (f 0) (rayDeriv f 0) (rayDeriv2 f 0)
      (rayDeriv3 f 0) = p.M * (rayDeriv f 0 - rayDeriv2 f 0) := by
    rw [paperKellerMomentumFirstOrder_apply]; linarith [hmom0]
  have hslip_diff : rayDeriv f 0 - paperKellerSlipBC p (rayDeriv2 f 0) =
      (p.A1 - 1) * p.lam * rayDeriv2 f 0 := by rw [paperKellerSlipBC_apply, hk.m_zero]; ring
  refine ⟨hk, hA1_gt.ne', hlam_pos, hf''_neg, hf'_pos, ?_, ?_⟩
  · rw [hmom_paper]; exact mul_ne_zero hM_pos.ne' (by linarith)
  · intro heq; rw [heq, sub_self] at hslip_diff
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hA1_gt.ne') hlam_pos.ne') hf''_neg.ne
      hslip_diff.symm

/-! ### 7. Keller-Box Finite-Difference Momentum Equation (`paperKellerMomentumFD`) -/

private lemma fd_diff_neg_aux {A1 M u e : ℝ} (hA1 : 1 < A1) (hu0 : 0 < u) (hu1 : u < 1)
    (hM : M < 1 / 100) (he0 : 0 < e) (he1 : e < 1 / 4) : u * ((A1 / 783 ^ 2 - A1) * 2 * (1 - e)
      + (1 / 4) * u * (1 + e) ^ 2 + (3 / 2) * M * (1 + e)) < 0 := by
  have h1 : (A1 / 783 ^ 2 - A1) * 2 * (1 - e) < -1 := by
    have hp : A1 / 783 ^ 2 - A1 < -(1 - 1 / 783 ^ 2) := by nlinarith
    nlinarith
  have h2 : (1 / 4) * u * (1 + e) ^ 2 < 2 / 5 := by nlinarith
  have h3 : (3 / 2) * M * (1 + e) < 1 / 20 := by nlinarith
  exact mul_neg_of_pos_of_neg hu0 (by linarith)

private lemma fd_val_neg_aux {A1 K M u e fsum : ℝ} (hA1 : A1 < 2) (hK : 0 < K) (hM : M < 1 / 100)
    (hu0 : 0 < u) (he0 : 0 < e) (he1 : e < 1 / 4) (hf : 1 / 2 < fsum) :
    u * ((A1 / 783 ^ 2) * 2 * (1 - e) - (1 / 2) * fsum * (1 + e) - (K / 2) * (1 + e) +
      M * (1 + e)) < 0 := by
  have ht1 : (A1 / 783 ^ 2) * 2 * (1 - e) < 1 / 1000 := by nlinarith
  have ht2 : (1 / 4 : ℝ) < (1 / 2) * fsum * (1 + e) := by nlinarith
  have ht3 : 0 < (K / 2) * (1 + e) := by positivity
  have ht4 : M * (1 + e) < 1 / 50 := by nlinarith
  exact mul_neg_of_pos_of_neg hu0 (by linarith)

private lemma swcntKerosene_S_gt :
    let Kval := 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 * 1 / (1 * 1)
    let p := effectiveODEParams swcntKeroseneConfig Kval
    1 < p.A1 → 1 / (1 + p.A1 * p.lam * 2) < 1 → p.M < 1 / 100 → 1 / 4 < p.S := by
  intro Kval p hA1 hu1 hM
  have hrt : 0 < Real.sqrt (baseKinematicViscosity keroseneOilPr21 / 2) := Real.sqrt_pos.mpr
    (div_pos (baseKinematicViscosity_pos isPositiveFluid_keroseneOilPr21) two_pos)
  have hS_eq : p.S = p.A1 * 2 - (1 / (1 + p.A1 * p.lam * 2)) / 2 - (p.K + p.M) / 2 := by
    rw [effectiveODEParams_S, effectiveODEParams_A1, effectiveODEParams_K, effectiveODEParams_M,
      effectiveODEParams_lam, swcntKeroseneConfig_def, swcntKeroseneV0_def]; dsimp only []
    rw [show (1 * baseKinematicViscosity keroseneOilPr21 / (2 * 1) : ℝ) =
        baseKinematicViscosity keroseneOilPr21 / 2 by ring,
      show Kval = 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 by
        dsimp only [Kval]; ring,
      show (2 * 1 * 1 ^ 2 * 1 / (nanoDensity keroseneOilPr21 swcntSpec 0.05 * 1) : ℝ) =
        2 / nanoDensity keroseneOilPr21 swcntSpec 0.05 by ring, mul_div_cancel_right₀ _ hrt.ne']
    field_simp
  have hK_lt : p.K < 1 / 50 := by
    rw [effectiveODEParams_K]; dsimp only [Kval]
    rw [nanoKinematicViscosity_def, nanoDynamicViscosity_def, keroseneOilPr21_μf]
    have hpow_gt : (1 / 2 : ℝ) < (1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) := by
      have h3 : (1 - 0.05 : ℝ) ^ (3 : ℝ) ≤ (1 - 0.05 : ℝ) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      rw [show (1 - 0.05 : ℝ) ^ (3 : ℝ) = (1 - 0.05 : ℝ) ^ (3 : ℕ) by norm_cast] at h3
      linarith [show (1 / 2 : ℝ) < (1 - 0.05 : ℝ) ^ (3 : ℕ) by norm_num]
    have hρ : (783 : ℝ) < nanoDensity keroseneOilPr21 swcntSpec 0.05 := by
      rw [nanoDensity_def, keroseneOilPr21_ρf, swcntSpec_ρs]; norm_num
    have hd := div_lt_div₀ (div_lt_div_of_pos_left (a := (21 * 0.145 / 2090 : ℝ))
      (by norm_num) (by norm_num) hpow_gt) hρ.le (by positivity) (by norm_num)
    linarith [show ((21 * 0.145 / 2090 : ℝ) / (1 / 2)) / 783 < 1 / 100 by norm_num]
  linarith

/-- General asymptotic non-consistency of `paperKellerMomentumFD`: along a shrinking single-cell
grid of width `h → 0+`, `paperKellerMomentumFD / h` converges to a residual mismatch that need
not vanish even on exact classical solutions. -/
theorem tendsto_paperKellerMomentumFD_div_h {p : ODEParams} {ρf : ℝ} {f θ : ℝ → ℝ}
    (hf : IsReducedMomentumSol p f) :
    Tendsto (fun h : ℝ ↦ if hh : 0 < h then
        paperKellerMomentumFD p ρf (⟨fun _ ↦ h, fun _ ↦ hh⟩ : KellerGrid 1)
          (sampleKellerState (⟨fun _ ↦ h, fun _ ↦ hh⟩ : KellerGrid 1) f θ) 0 / h else 0)
      (𝓝[>] 0) (𝓝 ((p.A1 / ρf ^ 2 - p.A1) * rayDeriv3 f 0 - p.Fr * rayDeriv f 0 ^ 2 -
        p.M * (rayDeriv2 f 0 - rayDeriv f 0))) := by
  have hf_t := (hf.continuousOn_f 0 self_mem_Ici).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hm_t := (hf.continuousOn_rayDeriv 0 self_mem_Ici).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hn_t := (hf.continuousOn_rayDeriv2 0 self_mem_Ici).tendsto.mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1
    ((hf.hasDerivWithinAt_rayDeriv2 self_mem_Ici).mono Ioi_subset_Ici_self)
  have hlim_comb : Tendsto (fun h : ℝ ↦ (p.A1 / ρf ^ 2) * slope (rayDeriv2 f) 0 h +
      (1 / 4 : ℝ) * (f h + f 0) * (rayDeriv2 f h + rayDeriv2 f 0) -
      (1 / 2 : ℝ) * (rayDeriv f h + rayDeriv f 0) ^ 2 - (p.K / 2) * (rayDeriv f h + rayDeriv f 0) -
      (p.Fr / 2) * (rayDeriv f h + rayDeriv f 0) ^ 2 - (p.M / 2) * (rayDeriv2 f h + rayDeriv2 f 0))
      (𝓝[>] 0) (𝓝 ((p.A1 / ρf ^ 2) * rayDeriv3 f 0 +
      (1 / 4 : ℝ) * (f 0 + f 0) * (rayDeriv2 f 0 + rayDeriv2 f 0) -
      (1 / 2 : ℝ) * (rayDeriv f 0 + rayDeriv f 0) ^ 2 - (p.K / 2) * (rayDeriv f 0 + rayDeriv f 0) -
      (p.Fr / 2) * (rayDeriv f 0 + rayDeriv f 0) ^ 2 -
      (p.M / 2) * (rayDeriv2 f 0 + rayDeriv2 f 0))) :=
    (((((hslope.const_mul _).add (((hf_t.add tendsto_const_nhds).const_mul _).mul
      (hn_t.add tendsto_const_nhds))).sub (((hm_t.add tendsto_const_nhds).pow 2).const_mul _)).sub
      ((hm_t.add tendsto_const_nhds).const_mul _)).sub
      (((hm_t.add tendsto_const_nhds).pow 2).const_mul _)).sub
      ((hn_t.add tendsto_const_nhds).const_mul _)
  have hres0 := hf.momentumODEResidual_eq_zero self_mem_Ici
  rw [momentumODEResidual_apply] at hres0
  rw [show (p.A1 / ρf ^ 2) * rayDeriv3 f 0 + (1 / 4 : ℝ) * (f 0 + f 0) * (rayDeriv2 f 0 +
      rayDeriv2 f 0) - (1 / 2 : ℝ) * (rayDeriv f 0 + rayDeriv f 0) ^ 2 -
      (p.K / 2) * (rayDeriv f 0 + rayDeriv f 0) - (p.Fr / 2) * (rayDeriv f 0 + rayDeriv f 0) ^ 2 -
      (p.M / 2) * (rayDeriv2 f 0 + rayDeriv2 f 0) = (p.A1 / ρf ^ 2 - p.A1) * rayDeriv3 f 0 -
      p.Fr * rayDeriv f 0 ^ 2 - p.M * (rayDeriv2 f 0 - rayDeriv f 0) by linarith] at hlim_comb
  refine hlim_comb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_mem : h ∈ Set.Ioi (0 : ℝ) := hh
  have hif : (if hh : 0 < h then paperKellerMomentumFD p ρf (⟨fun _ ↦ h, fun _ ↦ hh⟩ :
      KellerGrid 1) (sampleKellerState (⟨fun _ ↦ h, fun _ ↦ hh⟩ : KellerGrid 1) f θ) 0 / h
      else 0) = paperKellerMomentumFD p ρf (⟨fun _ ↦ h, fun _ ↦ hh_mem⟩ : KellerGrid 1)
        (sampleKellerState (⟨fun _ ↦ h, fun _ ↦ hh_mem⟩ : KellerGrid 1) f θ) 0 / h := by
    split_ifs <;> [rfl; contradiction]
  rw [hif, paperKellerMomentumFD_apply]
  have hn0 : (⟨fun _ ↦ h, fun _ ↦ hh_mem⟩ : KellerGrid 1).node (0 : Fin 1).castSucc = 0 :=
    KellerGrid.node_zero _
  have hn1 : (⟨fun _ ↦ h, fun _ ↦ hh_mem⟩ : KellerGrid 1).node (0 : Fin 1).succ = h := by
    rw [KellerGrid.node_succ, Fin.castSucc_zero, KellerGrid.node_zero, zero_add]
  simp only [kF_apply, kM_apply, kN_apply, sampleKellerState_apply_zero,
    sampleKellerState_apply_one, sampleKellerState_apply_two, hn0, hn1, slope_def_field, sub_zero]
  field_simp [hh_mem.ne']; ring

/-- Instantiation on `swcntKerosenePDE_sol`: at step `h = 1`, `paperKellerMomentumFD` differs
strictly from `kellerCellResidual ... 0 3` and `0`, and as `h → 0+`, `paperKellerMomentumFD / h`
converges to a strictly nonzero limit. -/
theorem swcntKerosene_keller_fd_erratum :
    let Kval := 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 * 1 / (1 * 1)
    let p := effectiveODEParams swcntKeroseneConfig Kval
    let f := exactExpF p 2; let θ := exactExpTheta p 2
    let g1 : KellerGrid 1 := ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    let L := (p.A1 / swcntKeroseneConfig.base.ρf ^ 2 - p.A1) * rayDeriv3 f 0 -
      p.Fr * rayDeriv f 0 ^ 2 - p.M * (rayDeriv2 f 0 - rayDeriv f 0)
    paperKellerMomentumFD p swcntKeroseneConfig.base.ρf g1 (sampleKellerState g1 f θ) 0 ≠
        kellerCellResidual p g1 (sampleKellerState g1 f θ) 0 3 ∧
      paperKellerMomentumFD p swcntKeroseneConfig.base.ρf g1 (sampleKellerState g1 f θ) 0 ≠ 0 ∧
      Tendsto (fun h : ℝ ↦ if hh : 0 < h then
          paperKellerMomentumFD p swcntKeroseneConfig.base.ρf
            (⟨fun _ ↦ h, fun _ ↦ hh⟩ : KellerGrid 1)
            (sampleKellerState (⟨fun _ ↦ h, fun _ ↦ hh⟩ : KellerGrid 1) f θ) 0 / h
        else 0) (𝓝[>] 0) (𝓝 L) ∧ L ≠ 0 := by
  intro Kval p f θ g1 L
  have hode := (swcntKerosenePDE_sol).1
  have hA1_bounds : 1 < p.A1 ∧ p.A1 < 2 := by
    rw [effectiveODEParams_A1, swcntKeroseneConfig_def]; exact swcntKerosene_A1_bounds
  have hlam_pos : 0 < p.lam := by
    rw [effectiveODEParams_lam, swcntKeroseneConfig_def]
    have hν := baseKinematicViscosity_pos isPositiveFluid_keroseneOilPr21; dsimp only []; positivity
  have hden_pos : 0 < 1 + p.A1 * p.lam * 2 := by nlinarith [hA1_bounds.1, hlam_pos]
  let u : ℝ := 1 / (1 + p.A1 * p.lam * 2)
  have hu_pos : 0 < u := div_pos one_pos hden_pos
  have hu_lt1 : u < 1 := (div_lt_one hden_pos).mpr (by nlinarith [hA1_bounds.1, hlam_pos])
  have hd0 := exactExpF_derivs (p := p) (c := 2) two_ne_zero self_mem_Ici
  have hd1 := exactExpF_derivs (p := p) (c := 2) two_ne_zero (zero_le_one : (1 : ℝ) ∈ Set.Ici 0)
  have hρf_eq : swcntKeroseneConfig.base.ρf = 783 := by
    rw [swcntKeroseneConfig_def, keroseneOilPr21_ρf]
  have hFr_eq : p.Fr = -1 := by rw [effectiveODEParams_Fr, swcntKeroseneConfig_def]; norm_num
  have hM_bounds : 0 < p.M ∧ p.M < 1 / 100 := by
    rw [effectiveODEParams_M, swcntKeroseneConfig_def]; dsimp only []
    have hρ : (783 : ℝ) < nanoDensity keroseneOilPr21 swcntSpec 0.05 := by
      rw [nanoDensity_def, keroseneOilPr21_ρf, swcntSpec_ρs]; norm_num
    exact ⟨div_pos (by norm_num) (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩
  have hK_pos : 0 < p.K := by
    rw [effectiveODEParams_K]
    have hν := nanoKinematicViscosity_pos isPositiveFluid_keroseneOilPr21
      isPositiveNanoparticle_swcntSpec (⟨by norm_num, by norm_num⟩ : (0.05 : ℝ) ∈ Set.Ico 0 1)
    dsimp only [Kval]; positivity
  let e : ℝ := Real.exp (-2)
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt : e < 1 / 4 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have h2 : (4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    dsimp only [e]; rw [Real.exp_neg 2, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  have hm0 : rayDeriv f 0 = u := by dsimp only [f]; rw [hd0.1, mul_zero, Real.exp_zero, mul_one]
  have hm1 : rayDeriv f 1 = u * e := by dsimp only [f]; rw [hd1.1, mul_one]
  have hn0' : rayDeriv2 f 0 = -2 * u := by
    dsimp only [f]; rw [hd0.2.1, mul_zero, Real.exp_zero, mul_one]; dsimp only [u]; ring
  have hn1' : rayDeriv2 f 1 = -2 * u * e := by
    dsimp only [f]; rw [hd1.2.1, mul_one]; dsimp only [u, e]; ring
  have hL_neg : L < 0 := by
    have h3 : rayDeriv3 f 0 = 4 * u := by
      dsimp only [f]; rw [hd0.2.2, mul_zero, Real.exp_zero, mul_one]; dsimp only [u]; ring
    dsimp only [L]; rw [h3, hm0, hn0', hρf_eq, hFr_eq]
    rw [show (p.A1 / 783 ^ 2 - p.A1) * (4 * u) - (-1) * u ^ 2 - p.M * (-2 * u - u) =
        u * ((p.A1 / 783 ^ 2 - p.A1) * 4 + u + 3 * p.M) by ring]
    exact mul_neg_of_pos_of_neg hu_pos (by nlinarith [hA1_bounds.1, hu_lt1, hM_bounds.2])
  have hn0 : g1.node (0 : Fin 1).castSucc = 0 := KellerGrid.node_zero g1
  have hn1 : g1.node (0 : Fin 1).succ = 1 := by
    rw [KellerGrid.node_succ, Fin.castSucc_zero, KellerGrid.node_zero, zero_add]
  have hdiff_neg : paperKellerMomentumFD p swcntKeroseneConfig.base.ρf g1
      (sampleKellerState g1 f θ) 0 -
      kellerCellResidual p g1 (sampleKellerState g1 f θ) 0 3 < 0 := by
    rw [paperKellerMomentumFD_apply, kellerCellResidual_apply_three]
    simp only [kF_apply, kM_apply, kN_apply, sampleKellerState_apply_zero,
      sampleKellerState_apply_one, sampleKellerState_apply_two, hn0, hn1, show g1.h 0 = 1 from rfl]
    rw [hm0, hm1, hn0', hn1', hρf_eq, hFr_eq]
    have hfac : ∀ A1 M K fs u' e' : ℝ, (A1 / 783 ^ 2) * (-2 * u' * e' - -2 * u') +
        (1 / 4) * fs * (-2 * u' * e' + -2 * u') - 2 * (1 / 4) * (u' * e' + u') ^ 2 -
        K * (1 / 2) * (u' * e' + u') - (-1) * (1 / 2) * (u' * e' + u') ^ 2 -
        M * (1 / 2) * (-2 * u' * e' + -2 * u') - (A1 * (-2 * u' * e' - -2 * u') +
        (1 / 4) * fs * (-2 * u' * e' + -2 * u') - 2 * (1 / 4) * (u' * e' + u') ^ 2 -
        K * (1 / 2) * (u' * e' + u') - (-1) * (1 / 4) * (u' * e' + u') ^ 2 -
        M * (1 / 2) * (u' * e' + u')) = u' * ((A1 / 783 ^ 2 - A1) * 2 * (1 - e') +
        (1 / 4) * u' * (1 + e') ^ 2 + (3 / 2) * M * (1 + e')) := fun _ _ _ _ _ _ ↦ by ring
    rw [hfac]; exact fd_diff_neg_aux hA1_bounds.1 hu_pos hu_lt1 hM_bounds.2 he_pos he_lt
  have hfd_neg : paperKellerMomentumFD p swcntKeroseneConfig.base.ρf g1
      (sampleKellerState g1 f θ) 0 < 0 := by
    rw [paperKellerMomentumFD_apply]
    simp only [kF_apply, kM_apply, kN_apply, sampleKellerState_apply_zero,
      sampleKellerState_apply_one, sampleKellerState_apply_two, hn0, hn1, show g1.h 0 = 1 from rfl]
    rw [hm0, hm1, hn0', hn1', hρf_eq, hFr_eq]
    have hS_gt : 1 / 4 < p.S := swcntKerosene_S_gt hA1_bounds.1 hu_lt1 hM_bounds.2
    have hsum_f : 1 / 2 < f 1 + f 0 := by
      have hf0_eq : f 0 = p.S := hode.1.f_zero
      have hf1_eq : f 1 = p.S + (u / 2) * (1 - e) := by
        dsimp only [f]; rw [exactExpF_def]; dsimp only; rw [mul_one]; dsimp only [u, e]; field_simp
      rw [hf0_eq, hf1_eq]; nlinarith [hS_gt, hu_pos, he_lt]
    have hfac : ∀ A1 K M u' e' fs : ℝ, (A1 / 783 ^ 2) * (-2 * u' * e' - -2 * u') +
        (1 / 4) * fs * (-2 * u' * e' + -2 * u') - 2 * (1 / 4) * (u' * e' + u') ^ 2 -
        K * (1 / 2) * (u' * e' + u') - (-1) * (1 / 2) * (u' * e' + u') ^ 2 -
        M * (1 / 2) * (-2 * u' * e' + -2 * u') = u' * ((A1 / 783 ^ 2) * 2 * (1 - e') -
        (1 / 2) * fs * (1 + e') - (K / 2) * (1 + e') + M * (1 + e')) := fun _ _ _ _ _ _ ↦ by ring
    rw [hfac]; exact fd_val_neg_aux hA1_bounds.2 hK_pos hM_bounds.2 hu_pos he_pos he_lt hsum_f
  exact ⟨hdiff_neg.ne ∘ sub_eq_zero.mpr, hfd_neg.ne, tendsto_paperKellerMomentumFD_div_h hode.1,
    hL_neg.ne⟩

/-! ### 8. Keller-Box Newton Linearization Coefficients and Residuals -/

/-- Literal momentum Newton coefficient `(d_5)_j` printed in Section 3.2.3. -/
def paperNewtonD5 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  (2 + p.Fr) * g.h j * ((kM w j.succ + kM w j.castSucc) / 2) - (p.K + p.M) * (g.h j / 2)
/-- Definitional unfolding of `paperNewtonD5`. -/
theorem paperNewtonD5_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : paperNewtonD5 p g w j = (2 + p.Fr) * g.h j *
      ((kM w j.succ + kM w j.castSucc) / 2) - (p.K + p.M) * (g.h j / 2) := rfl
/-- Pointwise evaluation of `paperNewtonD5`. -/
@[simp, grind =] theorem paperNewtonD5_apply (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) : paperNewtonD5 p g w j = (2 + p.Fr) * g.h j *
      ((kM w j.succ + kM w j.castSucc) / 2) - (p.K + p.M) * (g.h j / 2) := rfl
/-- Literal energy Newton coefficient `(e_1)_j` printed with an inverted outer minus sign. -/
def paperNewtonE1 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  -(p.Cθ + (g.h j / 2) * ((kF w j.succ + kF w j.castSucc) / 2))
/-- Definitional unfolding of `paperNewtonE1`. -/
theorem paperNewtonE1_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : paperNewtonE1 p g w j =
      -(p.Cθ + (g.h j / 2) * ((kF w j.succ + kF w j.castSucc) / 2)) := rfl
/-- Pointwise evaluation of `paperNewtonE1`. -/
@[simp, grind =] theorem paperNewtonE1_apply (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) : paperNewtonE1 p g w j =
      -(p.Cθ + (g.h j / 2) * ((kF w j.succ + kF w j.castSucc) / 2)) := rfl
/-- Literal energy Newton coefficient `(e_2)_j` printed using `paperNewtonE1`. -/
def paperNewtonE2 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  paperNewtonE1 p g w j - 2 * p.Cθ
/-- Definitional unfolding of `paperNewtonE2`. -/
theorem paperNewtonE2_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : paperNewtonE2 p g w j = paperNewtonE1 p g w j - 2 * p.Cθ := rfl
/-- Pointwise evaluation of `paperNewtonE2`. -/
@[simp, grind =] theorem paperNewtonE2_apply (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) :
    paperNewtonE2 p g w j = paperNewtonE1 p g w j - 2 * p.Cθ := rfl
/-- Literal energy Newton coefficient `(e_5)_j` printed with an extra `h_j` and positive sign. -/
def paperNewtonE5 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  (g.h j / 2) * g.h j * ((kTheta w j.succ + kTheta w j.castSucc) / 2)
/-- Definitional unfolding of `paperNewtonE5`. -/
theorem paperNewtonE5_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    paperNewtonE5 g w j = (g.h j / 2) * g.h j * ((kTheta w j.succ + kTheta w j.castSucc) / 2) :=
  rfl
/-- Pointwise evaluation of `paperNewtonE5`. -/
@[simp, grind =] theorem paperNewtonE5_apply {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : paperNewtonE5 g w j =
      (g.h j / 2) * g.h j * ((kTheta w j.succ + kTheta w j.castSucc) / 2) := rfl
/-- Literal energy Newton coefficient `(e_7)_j` printed with a positive sign. -/
def paperNewtonE7 {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  (g.h j / 2) * ((kM w j.succ + kM w j.castSucc) / 2)
/-- Definitional unfolding of `paperNewtonE7`. -/
theorem paperNewtonE7_def {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) :
    paperNewtonE7 g w j = (g.h j / 2) * ((kM w j.succ + kM w j.castSucc) / 2) := rfl
/-- Pointwise evaluation of `paperNewtonE7`. -/
@[simp, grind =] theorem paperNewtonE7_apply {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : paperNewtonE7 g w j = (g.h j / 2) * ((kM w j.succ + kM w j.castSucc) / 2) := rfl
/-- Literal momentum Newton right-hand side `(R_4)_j` printed with `(1/A₁)(o_{j-1} - o_j)` and
`- h_j (fm)_{j-1/2}`. -/
def paperNewtonR4 (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J) (j : Fin J) : ℝ :=
  (1 / p.A1) * (kO w j.castSucc - kO w j.succ) - g.h j * (((kF w j.succ + kF w j.castSucc) / 2) *
    ((kM w j.succ + kM w j.castSucc) / 2)) + g.h j * (2 + p.Fr) *
    ((kM w j.succ + kM w j.castSucc) / 2) ^ 2 + g.h j * (p.K + p.M) *
    ((kM w j.succ + kM w j.castSucc) / 2)
/-- Definitional unfolding of `paperNewtonR4`. -/
theorem paperNewtonR4_def (p : ODEParams) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : paperNewtonR4 p g w j = (1 / p.A1) * (kO w j.castSucc - kO w j.succ) -
      g.h j * (((kF w j.succ + kF w j.castSucc) / 2) * ((kM w j.succ + kM w j.castSucc) / 2)) +
      g.h j * (2 + p.Fr) * ((kM w j.succ + kM w j.castSucc) / 2) ^ 2 +
      g.h j * (p.K + p.M) * ((kM w j.succ + kM w j.castSucc) / 2) := rfl
/-- Pointwise evaluation of `paperNewtonR4`. -/
@[simp, grind =] theorem paperNewtonR4_apply (p : ODEParams) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) : paperNewtonR4 p g w j = (1 / p.A1) *
      (kO w j.castSucc - kO w j.succ) - g.h j * (((kF w j.succ + kF w j.castSucc) / 2) *
      ((kM w j.succ + kM w j.castSucc) / 2)) + g.h j * (2 + p.Fr) *
      ((kM w j.succ + kM w j.castSucc) / 2) ^ 2 + g.h j * (p.K + p.M) *
      ((kM w j.succ + kM w j.castSucc) / 2) := rfl
/-- Literal energy Newton right-hand side `(R_5)_j` printed with `-h_j (m θ)_{j-1/2}` and inverted
diffusivity-radiation coefficient. -/
def paperNewtonR5 (pr kRatio rhoCpRatio r : ℝ) {J : ℕ} (g : KellerGrid J) (w : KellerState J)
    (j : Fin J) : ℝ := -(pr * (rhoCpRatio / kRatio) + (3 / 4 : ℝ) * r) *
  (kO w j.succ - kO w j.castSucc) - g.h j * (((kM w j.succ + kM w j.castSucc) / 2) *
  ((kTheta w j.succ + kTheta w j.castSucc) / 2)) - g.h j * (((kF w j.succ + kF w j.castSucc) / 2) *
  ((kO w j.succ + kO w j.castSucc) / 2))
/-- Definitional unfolding of `paperNewtonR5`. -/
theorem paperNewtonR5_def (pr kRatio rhoCpRatio r : ℝ) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) : paperNewtonR5 pr kRatio rhoCpRatio r g w j =
      -(pr * (rhoCpRatio / kRatio) + (3 / 4 : ℝ) * r) * (kO w j.succ - kO w j.castSucc) -
        g.h j * (((kM w j.succ + kM w j.castSucc) / 2) *
          ((kTheta w j.succ + kTheta w j.castSucc) / 2)) -
        g.h j * (((kF w j.succ + kF w j.castSucc) / 2) *
          ((kO w j.succ + kO w j.castSucc) / 2)) := rfl
/-- Pointwise evaluation of `paperNewtonR5`. -/
@[simp, grind =] theorem paperNewtonR5_apply (pr kRatio rhoCpRatio r : ℝ) {J : ℕ} (g : KellerGrid J)
    (w : KellerState J) (j : Fin J) : paperNewtonR5 pr kRatio rhoCpRatio r g w j =
      -(pr * (rhoCpRatio / kRatio) + (3 / 4 : ℝ) * r) * (kO w j.succ - kO w j.castSucc) -
        g.h j * (((kM w j.succ + kM w j.castSucc) / 2) *
          ((kTheta w j.succ + kTheta w j.castSucc) / 2)) -
        g.h j * (((kF w j.succ + kF w j.castSucc) / 2) *
          ((kO w j.succ + kO w j.castSucc) / 2)) := rfl

private lemma concreteBlockParams_eq : concreteBlockParams = ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ := rfl
private lemma concreteBlockGrid_h (j : Fin 2) : concreteBlockGrid.h j = 1 := rfl
private lemma concreteBlockState_eq :
    concreteBlockState = ![![1, 1, 0, 1, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0]] := rfl

/-- Verification on `(concreteBlockParams, concreteBlockGrid, concreteBlockState)` at `j = 0`:
every literal Newton coefficient and residual disagrees with the exact Fréchet Jacobian and
residual. -/
theorem concreteBlock_newton_coeffs_erratum :
    let p := concreteBlockParams; let g := concreteBlockGrid; let w := concreteBlockState
    paperNewtonD5 p g w 0 ≠ newtonD5 p g w 0 ∧ paperNewtonE1 p g w 0 ≠ newtonE1 p g w 0 ∧
      paperNewtonE2 p g w 0 ≠ newtonE2 p g w 0 ∧ paperNewtonE5 g w 0 ≠ newtonE5 g w 0 ∧
      paperNewtonE7 g w 0 ≠ newtonE7 g w 0 ∧
      paperNewtonR4 p g w 0 ≠ -kellerCellResidual p g w 0 3 ∧
      ∀ pr kRatio rhoCpRatio r : ℝ,
        paperNewtonR5 pr kRatio rhoCpRatio r g w 0 ≠ -kellerCellResidual p g w 0 4 := by
  intro p g w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun pr kRatio rhoCpRatio r ↦ ?_⟩ <;>
    simp only [paperNewtonD5_apply, newtonD5_def, paperNewtonE1_apply, newtonE1_def,
      paperNewtonE2_apply, newtonE2_def, paperNewtonE5_apply, newtonE5_def, paperNewtonE7_apply,
      newtonE7_def, paperNewtonR4_apply, paperNewtonR5_apply, kellerCellResidual_apply_three,
      kellerCellResidual_apply_four, p, g, w, concreteBlockParams_eq, concreteBlockGrid_h,
      concreteBlockState_eq, kF_apply, kM_apply, kN_apply, kTheta_apply, kO_apply,
      Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val] <;> norm_num

/-! ### 9. Homogeneous Linearized Slip BCs and `[D_1]` -/

/-- Every increment satisfying `paperKellerZeroIncrementBC` automatically satisfies
`SatisfiesLinearizedKellerBC p`. -/
theorem satisfiesLinearizedKellerBC_of_zeroIncrement (p : ODEParams) {J : ℕ} {δ : KellerState J}
    (hδ : paperKellerZeroIncrementBC δ) : SatisfiesLinearizedKellerBC p δ := by
  rw [paperKellerZeroIncrementBC_iff] at hδ; rw [satisfiesLinearizedKellerBC_iff]
  rcases hδ with ⟨hf0, hm0, hn0, hθ0, ho0, hml, hθl⟩
  exact ⟨hf0, by rw [hm0, hn0, mul_zero], by rw [hθ0, ho0, mul_zero], hml, hθl⟩

/-- On `(concreteBlockParams, concreteBlockGrid, concreteBlockState)`, the seven-condition
zero-increment boundary specification renders the Newton linear system overdetermined with no
solution. -/
theorem concreteBlock_zeroIncrementBC_no_solution :
    let p := concreteBlockParams; let g := concreteBlockGrid; let w := concreteBlockState
    ¬ ∃ δ' : KellerState 2, paperKellerZeroIncrementBC δ' ∧
      ∀ k : Fin 2, kellerCellLinearMap p g w k δ' = -kellerCellResidual p g w k := by
  intro p g w ⟨δ', hzero, hlin⟩
  rw [paperKellerZeroIncrementBC_iff] at hzero
  rcases hzero with ⟨_, hm0, hn0, _, _, hm2, _⟩
  simp only [kM_apply, kN_apply, show (Fin.last 2 : Fin 3) = 2 from rfl] at hm0 hn0 hm2
  have hc01 := congr_fun (hlin 0) 1; have hc03 := congr_fun (hlin 0) 3
  have hc11 := congr_fun (hlin 1) 1; have hc13 := congr_fun (hlin 1) 3
  simp only [kellerCellLinearMap_apply_one, kellerCellLinearMap_apply_three,
    kellerCellResidual_apply_one, kellerCellResidual_apply_three, Pi.neg_apply, newtonD1_def,
    newtonD2_def, newtonD3_def, newtonD4_def, newtonD5_def, newtonD6_def, kF_apply, kM_apply,
    kN_apply, Fin.succ_zero_eq_one, Fin.castSucc_zero, show (1 : Fin 2).succ = 2 from rfl,
    show (1 : Fin 2).castSucc = 1 from rfl, p, g, w, concreteBlockParams_eq, concreteBlockGrid_h,
    concreteBlockState_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hm0, hn0, hm2] at hc01 hc03 hc11 hc13
  linarith

/-- On `(concreteBlockParams, concreteBlockGrid, concreteBlockState)`: `paperBlockD1` differs
from `kellerBlockD ... 0`, replacing `kellerBlockD ... 0` by `paperBlockD1` breaks the matrix-vector
equation for the unique Newton step `δ`, and no solution `v` of the `paperBlockD1` system unpacks
to a Newton step solving `kellerCellLinearMap`. -/
theorem concreteBlock_paperBlockD1_erratum :
    let p := concreteBlockParams; let g := concreteBlockGrid; let w := concreteBlockState
    let δ := unpackKellerDelta p
      (kellerBlockSolve p g w (packKellerRHS fun j ↦ -kellerCellResidual p g w j))
    let paperTridiag := blockTridiag
      (Fin.cases (paperBlockD1 p g w) (fun j ↦ kellerBlockD p g w j.succ))
      (kellerBlockE p g w) (kellerBlockF p g w)
    let rhs := packKellerRHS fun j ↦ -kellerCellResidual p g w j
    paperBlockD1 p g w ≠ kellerBlockD p g w 0 ∧ paperTridiag *ᵥ packKellerDelta δ ≠ rhs ∧
      ¬ ∃ v : (Σ _ : Fin 2, Fin 5) → ℝ, paperTridiag *ᵥ v = rhs ∧
        ∀ k : Fin 2, kellerCellLinearMap p g w k (unpackKellerDelta p v) =
          -kellerCellResidual p g w k := by
  intro p g w δ paperTridiag rhs
  have hwit := concreteBlockWitness
  have h_no : ∀ v : (Σ _ : Fin 2, Fin 5) → ℝ, paperTridiag *ᵥ v = rhs →
      (∀ k : Fin 2, kellerCellLinearMap p g w k (unpackKellerDelta p v) =
        -kellerCellResidual p g w k) → False := by
    intro v hv hlin
    let δ' := unpackKellerDelta p v
    have hbc' := satisfiesLinearizedKellerBC_unpackKellerDelta p v
    have hmv_true := (kellerCellLinearMap_eq_iff_blockTridiag p g w δ'
      (fun j ↦ -kellerCellResidual p g w j) hbc').mp hlin
    rw [packKellerDelta_unpackKellerDelta] at hmv_true
    have hrow1 : (paperTridiag *ᵥ v) ⟨0, 1⟩ = (kellerBlockTridiag p g w *ᵥ v) ⟨0, 1⟩ := by
      rw [hv, hmv_true]
    have hrow2 : (paperTridiag *ᵥ v) ⟨0, 2⟩ = (kellerBlockTridiag p g w *ᵥ v) ⟨0, 2⟩ := by
      rw [hv, hmv_true]
    rw [show paperTridiag = blockTridiag (Fin.cases (paperBlockD1 p g w)
        (fun j ↦ kellerBlockD p g w j.succ)) (kellerBlockE p g w) (kellerBlockF p g w) from rfl,
      kellerBlockTridiag_def, blockTridiag_mulVec_zero, blockTridiag_mulVec_zero,
      show Fin.cases (paperBlockD1 p g w) (fun j ↦ kellerBlockD p g w j.succ) 0 =
        paperBlockD1 p g w from rfl] at hrow1 hrow2
    have h1_sub : (paperBlockD1 p g w *ᵥ fun y ↦ v ⟨0, y⟩) 1 =
        (kellerBlockD p g w 0 *ᵥ fun y ↦ v ⟨0, y⟩) 1 := by linarith
    have h2_sub : (paperBlockD1 p g w *ᵥ fun y ↦ v ⟨0, y⟩) 2 =
        (kellerBlockD p g w 0 *ᵥ fun y ↦ v ⟨0, y⟩) 2 := by linarith
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, paperBlockD1_apply, kellerBlockD_apply,
      Fin.cases_zero, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      p, g, concreteBlockParams_eq, concreteBlockGrid_h] at h1_sub h2_sub
    have hv00 : v ⟨0, 0⟩ = 0 := by linarith
    have hv01 : v ⟨0, 1⟩ = 0 := by linarith
    rw [satisfiesLinearizedKellerBC_iff] at hbc'
    have hzero : paperKellerZeroIncrementBC δ' := by
      rw [paperKellerZeroIncrementBC_iff]
      have hn0 : kN δ' 0 = 0 := by
        dsimp only [δ']; rw [kN_apply, unpackKellerDelta_zero]; exact hv00
      have ho0 : kO δ' 0 = 0 := by
        dsimp only [δ']; rw [kO_apply, unpackKellerDelta_zero]; exact hv01
      exact ⟨hbc'.1, by rw [hbc'.2.1, hn0, mul_zero], hn0,
        by rw [hbc'.2.2.1, ho0, mul_zero], ho0, hbc'.2.2.2.1, hbc'.2.2.2.2⟩
    exact concreteBlock_zeroIncrementBC_no_solution ⟨δ', hzero, hlin⟩
  refine ⟨hwit.2.2.2.2.2.2.2.2.1, ?_, fun ⟨v, hv, hlin⟩ ↦ h_no v hv hlin⟩
  intro heq
  have hδ_lin := hwit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change ∀ k : Fin 2, kellerCellLinearMap p g w k δ = -kellerCellResidual p g w k at hδ_lin
  rw [← unpackKellerDelta_packKellerDelta p δ hwit.2.2.2.2.2.2.2.2.2.2.2.1] at hδ_lin
  exact h_no (packKellerDelta δ) heq hδ_lin

/-! ### 10. Block LU Recursion `[D_j][Γ_j] = [F_j]` vs `[α_j][Γ_j] = [F_j]` -/

/-- Uniform `3`-cell computational grid (`h = 1`) for the block LU recursion witness (`j = 1`). -/
def errataThreeCellGrid : KellerGrid 3 where h := fun _ ↦ 1; h_pos := fun _ ↦ zero_lt_one
/-- Definitional unfolding of `errataThreeCellGrid`. -/
theorem errataThreeCellGrid_def : errataThreeCellGrid = ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩ := rfl
/-- Initial discrete state on `errataThreeCellGrid` satisfying `SatisfiesKellerBC`. -/
def errataThreeCellState : KellerState 3 :=
  ![![1, 1, 0, 1, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0]]
/-- Definitional unfolding of `errataThreeCellState`. -/
theorem errataThreeCellState_def : errataThreeCellState =
    ![![1, 1, 0, 1, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0]] := rfl

private lemma errataThreeCellGrid_h (j : Fin 3) : errataThreeCellGrid.h j = 1 := rfl

private def errataAlpha0Inv : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![0, -(2 / 5 : ℝ), 0, -(2 / 15 : ℝ), 0],
  ![0, (2 / 105 : ℝ), -(4 / 7 : ℝ), (2 / 315 : ℝ), -(4 / 21 : ℝ)],
  ![1, -(1 / 5 : ℝ), 0, -(1 / 15 : ℝ), 0], ![0, -(4 / 5 : ℝ), 0, (2 / 5 : ℝ), 0],
  ![0, -(2 / 35 : ℝ), -(2 / 7 : ℝ), -(2 / 105 : ℝ), (4 / 7 : ℝ)]]

private def errataAlpha1Inv : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![0, -(15 / 38 : ℝ), 0, -(5 / 38 : ℝ), 0],
  ![0, (16 / 513 : ℝ), -(7 / 9 : ℝ), (16 / 1539 : ℝ), -(7 / 27 : ℝ)],
  ![1, -(31 / 76 : ℝ), 0, -(31 / 228 : ℝ), 0], ![0, -(1 / 2 : ℝ), 0, (1 / 2 : ℝ), 0],
  ![0, -(8 / 513 : ℝ), -(1 / 9 : ℝ), -(8 / 1539 : ℝ), (17 / 27 : ℝ)]]

private lemma errata_newton_vals :
    let p := concreteBlockParams; let g := errataThreeCellGrid; let w := errataThreeCellState
    newtonD1 p g w 0 = 3 / 2 ∧ newtonD2 p g w 0 = -(1 / 2 : ℝ) ∧ newtonD3 g w 0 = 0 ∧
    newtonD5 p g w 0 = -(5 / 2 : ℝ) ∧ newtonE1 p g w 0 = 3 / 2 ∧
    newtonE2 p g w 0 = -(1 / 2 : ℝ) ∧ newtonE3 g w 0 = 0 ∧ newtonE5 g w 0 = -(1 / 4 : ℝ) ∧
    newtonE7 g w 0 = -(1 / 4 : ℝ) ∧ newtonD1 p g w 1 = 3 / 2 ∧
    newtonD2 p g w 1 = -(1 / 2 : ℝ) ∧ newtonD3 g w 1 = 0 ∧ newtonD5 p g w 1 = -1 ∧
    newtonE1 p g w 1 = 3 / 2 ∧ newtonE2 p g w 1 = -(1 / 2 : ℝ) ∧ newtonE3 g w 1 = 0 ∧
    newtonE5 g w 1 = 0 ∧ newtonE7 g w 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [newtonD1_def, newtonD2_def, newtonD3_def, newtonD5_def, newtonE1_def, newtonE2_def,
      newtonE3_def, newtonE5_def, newtonE7_def, concreteBlockParams_eq, errataThreeCellGrid_h,
      errataThreeCellState_def, kF_apply, kM_apply, kN_apply, kTheta_apply, kO_apply,
      Fin.succ_zero_eq_one, Fin.castSucc_zero, show (1 : Fin 3).succ = 2 from rfl,
      show (1 : Fin 3).castSucc = 1 from rfl, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

/-- On the `3`-cell (`m = 2`) system `(concreteBlockParams, errataThreeCellGrid,
errataThreeCellState)`, the discrete BCs hold, the Schur pivots `α₀` and `α₁` are invertible,
`α₁ Γ₁ = F₁` holds, and the printed recursion `[D₁][Γ₁] = [F₁]` fails at entry `(0, 0)` with
`-73 / 114 ≠ -1 / 2`. -/
theorem errataThreeCell_blockLU_recursion_erratum :
    let p := concreteBlockParams; let g := errataThreeCellGrid; let w := errataThreeCellState
    SatisfiesKellerBC p w ∧ IsUnit (kellerAlpha p g w 0) ∧ IsUnit (kellerAlpha p g w 1) ∧
      kellerAlpha p g w (1 : Fin 3) * kellerGamma p g w (1 : Fin 2) = kellerBlockF p g w 1 ∧
      (kellerBlockD p g w (1 : Fin 3) * kellerGamma p g w (1 : Fin 2)) 0 0 = -(73 / 114 : ℝ) ∧
      kellerBlockF p g w (1 : Fin 2) 0 0 = -(1 / 2 : ℝ) ∧
      kellerBlockD p g w (1 : Fin 3) * kellerGamma p g w (1 : Fin 2) ≠
        kellerBlockF p g w (1 : Fin 2) := by
  intro p g w
  rcases errata_newton_vals with
    ⟨hd1_0, hd2_0, hd3_0, hd5_0, he1_0, he2_0, he3_0, he5_0, he7_0,
     hd1_1, hd2_1, hd3_1, hd5_1, he1_1, he2_1, he3_1, he5_1, he7_1⟩
  have hbc : SatisfiesKellerBC p w := by
    rw [satisfiesKellerBC_iff]; simp only [p, w, concreteBlockParams_eq, errataThreeCellState_def,
      kF_apply, kM_apply, kN_apply, kTheta_apply, kO_apply, Fin.last, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hD0 : kellerBlockD p g w 0 = Matrix.of ![
      ![-(1 / 2 : ℝ), 0, 1, 0, 0], ![-(3 / 2 : ℝ), 0, 0, -(1 / 2 : ℝ), 0],
      ![0, -(3 / 2 : ℝ), 0, 0, -(1 / 2 : ℝ)], ![-3, 0, 0, 3 / 2, 0],
      ![-(1 / 4 : ℝ), -(3 / 4 : ℝ), 0, 0, 3 / 2]] := by
    rw [kellerBlockD_zero, newtonD6_def, newtonE6_def, newtonE8_def, hd1_0, hd2_0, hd3_0, hd5_0,
      he1_0, he2_0, he3_0, he5_0, he7_0, show p.A1 = 1 from rfl, show p.lam = 1 from rfl,
      show p.del = 1 from rfl, errataThreeCellGrid_h]; norm_num
  have h0mul : kellerAlpha p g w 0 * errataAlpha0Inv = 1 := by
    rw [kellerAlpha_zero, hD0]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, errataAlpha0Inv] <;> norm_num
  have h0unit : IsUnit (kellerAlpha p g w 0) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h0mul, Matrix.det_one]))
  have hD1 : kellerBlockD p g w (0 : Fin 2).succ = Matrix.of ![
      ![-(1 / 2 : ℝ), 0, 1, 0, 0], ![-1, 0, 0, -(1 / 2 : ℝ), 0],
      ![0, -1, 0, 0, -(1 / 2 : ℝ)], ![-1, 0, 0, 3 / 2, 0], ![0, 0, 0, 0, 3 / 2]] := by
    rw [kellerBlockD_succ, show (0 : Fin 2).succ = 1 from rfl, newtonD6_def, newtonE6_def,
      newtonE8_def, hd1_1, hd3_1, hd5_1, he1_1, he3_1, he5_1, he7_1, errataThreeCellGrid_h]
  have hE0 : kellerBlockE p g w 0 = Matrix.of ![
      ![0, 0, -1, 0, 0], ![0, 0, 0, -(1 / 2 : ℝ), 0], ![0, 0, 0, 0, -(1 / 2 : ℝ)],
      ![0, 0, 0, -(1 / 2 : ℝ), 0], ![0, 0, 0, 0, -(1 / 2 : ℝ)]] := by
    rw [kellerBlockE_zero, newtonD4_def, newtonE4_def, hd2_1, hd3_1, he2_1, he3_1,
      errataThreeCellGrid_h]
  have hF0 : kellerBlockF p g w 0 = Matrix.of ![
      ![-(1 / 2 : ℝ), 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
      ![-(5 / 2 : ℝ), 0, 0, 0, 0], ![-(1 / 4 : ℝ), -(1 / 4 : ℝ), 0, 0, 0]] := by
    rw [kellerBlockF_zero, hd5_0, he5_0, he7_0, errataThreeCellGrid_h]
  have hG0 : kellerGamma p g w 0 = Matrix.of ![
      ![-(1 / 15 : ℝ), 0, 0, 0, 0], ![16 / 315, -(11 / 21 : ℝ), 0, 0, 0],
      ![-(8 / 15 : ℝ), 0, 0, 0, 0], ![-(9 / 5 : ℝ), 0, 0, 0, 0],
      ![-(16 / 105 : ℝ), -(3 / 7 : ℝ), 0, 0, 0]] := by
    rw [kellerGamma_def, Fin.castSucc_zero, Matrix.inv_eq_right_inv h0mul, hF0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, errataAlpha0Inv] <;> norm_num
  have hA1 : kellerAlpha p g w (0 : Fin 2).succ = Matrix.of ![
      ![-(31 / 30 : ℝ), 0, 1, 0, 0], ![-(19 / 10 : ℝ), 0, 0, -(1 / 2 : ℝ), 0],
      ![-(8 / 105 : ℝ), -(17 / 14 : ℝ), 0, 0, -(1 / 2 : ℝ)], ![-(19 / 10 : ℝ), 0, 0, 3 / 2, 0],
      ![-(8 / 105 : ℝ), -(3 / 14 : ℝ), 0, 0, 3 / 2]] := by
    rw [kellerAlpha_succ, kellerBeta_def, hD1, hE0, hG0]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have h1mul : kellerAlpha p g w 1 * errataAlpha1Inv = 1 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hA1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, errataAlpha1Inv] <;> norm_num
  have h1unit : IsUnit (kellerAlpha p g w 1) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h1mul, Matrix.det_one]))
  have hF1 : kellerBlockF p g w (1 : Fin 2) = Matrix.of ![
      ![-(1 / 2 : ℝ), 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
      ![-1, 0, 0, 0, 0], ![0, 0, 0, 0, 0]] := by
    rw [kellerBlockF_def, show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
      hd5_1, he5_1, he7_1, errataThreeCellGrid_h]
  have hG1 : kellerGamma p g w (1 : Fin 2) = Matrix.of ![
      ![-(5 / 19 : ℝ), 0, 0, 0, 0], ![32 / 1539, -(7 / 9 : ℝ), 0, 0, 0],
      ![-(44 / 57 : ℝ), 0, 0, 0, 0], ![-1, 0, 0, 0, 0],
      ![-(16 / 1539 : ℝ), -(1 / 9 : ℝ), 0, 0, 0]] := by
    rw [kellerGamma_def, show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
      Matrix.inv_eq_right_inv h1mul, hF1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, errataAlpha1Inv] <;> norm_num
  have hDG00 : (kellerBlockD p g w (1 : Fin 3) * kellerGamma p g w (1 : Fin 2)) 0 0 =
      -(73 / 114 : ℝ) := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, hD1, hG1]
    simp [Matrix.mul_apply, Fin.sum_univ_five]; norm_num
  have hF00 : kellerBlockF p g w (1 : Fin 2) 0 0 = -(1 / 2 : ℝ) := by rw [hF1]; norm_num
  refine ⟨hbc, h0unit, h1unit, kellerAlpha_mul_kellerGamma p g w 1 h1unit, hDG00, hF00, ?_⟩
  intro heq; have h00 := congr_fun (congr_fun heq 0) 0; rw [hDG00, hF00] at h00; norm_num at h00

end Papers.arxiv_2211_04028

end
