module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojiang Zhang, Peng Song, Yi Shi, Min
   Tang, "A fully asymptotic preserving decomposed multi-group method for the
   frequency-dependent radiative transfer equations", arXiv:2211.16695 (v1),
   https://arxiv.org/abs/2211.16695, DOI: https://doi.org/10.1016/j.jcp.2023.112368. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16695.MomentCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Decomposed Multi-Group Frequency Reconstruction (`arXiv:2211.16695v1`, Sec. 4.1)

Formalizes Section 4.1 of Zhang, Song, Shi, and Tang (`arXiv:2211.16695v1`):
- Exact zero-integral properties of `slopeRho` and `slopeFlux` (L989--1000);
- Exact group conservation `∫_{I_g} I(Ω, ν) dν = I_g(Ω)` and angular average `<I(ν)>` (L1002);
- Exact group absorption, scattering, and decomposed collision operator identities (eqs. 4.6--4.7);
- Weight specializations: piecewise constant (`ω₁ = ω₂ = 1`), Rosseland temperature-derivative
  weights, and Planck weights (`planckMeanAbsorb`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2211_16695

open MeasureTheory Set Filter KineticTransport
open scoped InnerProductSpace

/-! ### 1. Frequency reconstruction and exact collision operator (Sec. 4.1, L940--1063) -/

private lemma groupInt_weight_eq_width {G : ℕ} (grid : FreqGrid G) (g : Fin G) {ω : ℝ → ℝ}
    (hω : (grid.width g)⁻¹ * grid.groupInt g ω = 1) : grid.groupInt g ω = grid.width g := by
  have hw := (grid.width_pos g).ne'
  calc grid.groupInt g ω = grid.width g * ((grid.width g)⁻¹ * grid.groupInt g ω) := by
        field_simp [hw]
    _ = grid.width g := by rw [hω, mul_one]

/-- Exact zero-integral property of `slopeRho` under normalized `ω₂` and `∫_{I_g} B dν = B_g`. -/
theorem groupInt_slopeRho_eq_zero {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ω₂ B : ℝ → ℝ} {B_g : ℝ}
    (hω₂ : (grid.width g)⁻¹ * grid.groupInt g ω₂ = 1)
    (hω₂_int : IntervalIntegrable ω₂ volume (grid.lo g) (grid.hi g))
    (hB_int : IntervalIntegrable B volume (grid.lo g) (grid.hi g))
    (hB_eq : grid.groupInt g B = B_g) :
    grid.groupInt g (slopeRho grid g ω₂ B B_g) = 0 := by
  rw [grid.groupInt_congr g fun ν _ ↦ slopeRho_def grid g ω₂ B B_g ν,
    grid.groupInt_sub g (hB_int.const_mul _) (hω₂_int.mul_const _),
    grid.groupInt_const_mul, grid.groupInt_mul_const, hB_eq,
    groupInt_weight_eq_width grid g hω₂, sub_self]

/-- Exact zero-integral property of `slopeFlux`. -/
theorem groupInt_slopeFlux_eq_zero {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {L_a L_s : ℝ} {σ_a σ_s dB_dT : ℝ → ℝ} {R_g : Space3} {Ω : Sphere3}
    (hd_int : IntervalIntegrable (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)
      volume (grid.lo g) (grid.hi g))
    (hd_ne : grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ) ≠ 0) :
    grid.groupInt g (slopeFlux grid g L_a L_s σ_a σ_s dB_dT R_g Ω) = 0 := by
  let D := grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)
  let c := grid.width g * ⟪Ω.1, R_g⟫_ℝ / D
  rw [grid.groupInt_congr (f₂ := fun ν ↦ c * ((1 / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν) -
      ⟪Ω.1, R_g⟫_ℝ) g (fun ν _ ↦ by rw [slopeFlux_def]; dsimp only [c, D]; ring),
    grid.groupInt_sub g (hd_int.const_mul c) intervalIntegrable_const,
    grid.groupInt_const_mul, grid.groupInt_const]
  change c * D - grid.width g * ⟪Ω.1, R_g⟫_ℝ = 0
  rw [div_mul_cancel₀ _ hd_ne, sub_self]

/-- Exact group conservation of `reconstructedIntensity` (L1002): `∫_{I_g} I(Ω, ν) dν = I_g(Ω)`. -/
theorem groupInt_reconstructedIntensity {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ω₁ ω₂ : ℝ → ℝ} {L_a L_s : ℝ} {σ_a σ_s B dB_dT : ℝ → ℝ}
    {B_g ρ_g : ℝ} {R_g : Space3} {Q_g : Sphere3 → ℝ} {I_g : Sphere3 → ℝ} {Ω : Sphere3}
    (hI : I_g Ω = ρ_g + ⟪Ω.1, R_g⟫_ℝ + Q_g Ω)
    (hω₁ : (grid.width g)⁻¹ * grid.groupInt g ω₁ = 1)
    (hω₂ : (grid.width g)⁻¹ * grid.groupInt g ω₂ = 1)
    (hω₁_int : IntervalIntegrable ω₁ volume (grid.lo g) (grid.hi g))
    (hω₂_int : IntervalIntegrable ω₂ volume (grid.lo g) (grid.hi g))
    (hB_int : IntervalIntegrable B volume (grid.lo g) (grid.hi g))
    (hB_eq : grid.groupInt g B = B_g)
    (hd_int : IntervalIntegrable (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)
      volume (grid.lo g) (grid.hi g))
    (hd_ne : grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ) ≠ 0) :
    grid.groupInt g
      (reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω) =
      I_g Ω := by
  have hw := (grid.width_pos g).ne'
  have hsρ_int : IntervalIntegrable (slopeRho grid g ω₂ B B_g) volume (grid.lo g) (grid.hi g) := by
    rw [show slopeRho grid g ω₂ B B_g = fun ν ↦ grid.width g * B ν - ω₂ ν * B_g from
      funext (slopeRho_def grid g ω₂ B B_g)]
    exact (hB_int.const_mul _).sub (hω₂_int.mul_const _)
  have hsF_int : IntervalIntegrable (slopeFlux grid g L_a L_s σ_a σ_s dB_dT R_g Ω)
      volume (grid.lo g) (grid.hi g) := by
    rw [show slopeFlux grid g L_a L_s σ_a σ_s dB_dT R_g Ω = fun ν ↦
      (grid.width g * ⟪Ω.1, R_g⟫_ℝ / grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) *
        dB_dT μ)) * ((1 / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν) - ⟪Ω.1, R_g⟫_ℝ from
      funext fun ν ↦ by rw [slopeFlux_def]; ring]
    exact (hd_int.const_mul _).sub intervalIntegrable_const
  have hcongr : grid.groupInt g
      (reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω) =
      (grid.width g)⁻¹ * grid.groupInt g (fun ν ↦
        (ω₁ ν * ρ_g + (⟪Ω.1, R_g⟫_ℝ + Q_g Ω)) +
          (slopeRho grid g ω₂ B B_g ν + slopeFlux grid g L_a L_s σ_a σ_s dB_dT R_g Ω ν)) := by
    rw [← grid.groupInt_const_mul]
    exact grid.groupInt_congr g fun ν _ ↦ by rw [reconstructedIntensity_def]; ring
  rw [hcongr,
    grid.groupInt_add g ((hω₁_int.mul_const _).add intervalIntegrable_const) (hsρ_int.add hsF_int),
    grid.groupInt_add g (hω₁_int.mul_const _) intervalIntegrable_const,
    grid.groupInt_add g hsρ_int hsF_int, grid.groupInt_mul_const, grid.groupInt_const,
    groupInt_slopeRho_eq_zero grid g hω₂ hω₂_int hB_int hB_eq,
    groupInt_slopeFlux_eq_zero grid g hd_int hd_ne,
    groupInt_weight_eq_width grid g hω₁, add_zero, add_zero, hI]
  field_simp [hw]; ring

/-- Angular average of the reconstructed intensity (L1002): `⟨Ω·R_g⟩ = 0`, `⟨Q_g⟩ = 0`. -/
theorem angAvg_reconstructedIntensity {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ω₁ ω₂ : ℝ → ℝ} {L_a L_s : ℝ} {σ_a σ_s B dB_dT : ℝ → ℝ}
    {B_g ρ_g : ℝ} {R_g : Space3} {Q_g : Sphere3 → ℝ}
    (hQ_int : Integrable Q_g (sphereMeasure 3)) (hQ_avg : angAvg Q_g = 0) (ν : ℝ) :
    angAvg (fun Ω ↦
      reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω ν) =
      (grid.width g)⁻¹ * (ω₁ ν * ρ_g + slopeRho grid g ω₂ B B_g ν) := by
  let a := ω₁ ν * ρ_g + slopeRho grid g ω₂ B B_g ν
  let c := (grid.width g / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν /
    grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)
  have hinner : Integrable (fun Ω : Sphere3 ↦ c * ⟪Ω.1, R_g⟫_ℝ) (sphereMeasure 3) :=
    (integrable_sphere_inner R_g).const_mul c
  have hQR : Integrable (fun Ω : Sphere3 ↦ Q_g Ω + c * ⟪Ω.1, R_g⟫_ℝ) (sphereMeasure 3) :=
    hQ_int.add hinner
  rw [show (fun Ω : Sphere3 ↦ reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT
        B_g ρ_g R_g Q_g Ω ν) = fun Ω ↦ (grid.width g)⁻¹ * (a + (Q_g Ω + c * ⟪Ω.1, R_g⟫_ℝ)) from
      funext fun Ω ↦ by rw [reconstructedIntensity_def, slopeFlux_def]; dsimp only [a, c]; ring,
    angAvg_const_mul, angAvg_add (f := fun _ ↦ a) (integrable_const a) hQR,
    angAvg_add hQ_int hinner, angAvg_const, angAvg_const_mul, angAvg_inner,
    hQ_avg, mul_zero, add_zero, add_zero]

/-- Exact group absorption integral evaluation (L1009--1015). -/
theorem groupInt_absorb_reconstructedIntensity {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ω₁ ω₂ : ℝ → ℝ} {L_a L_s : ℝ} {σ_a σ_s B dB_dT : ℝ → ℝ}
    {B_g ρ_g : ℝ} {R_g : Space3} {Q_g : Sphere3 → ℝ} (Ω : Sphere3)
    (hσa : IntervalIntegrable σ_a volume (grid.lo g) (grid.hi g))
    (hω₁σa : IntervalIntegrable (fun ν ↦ ω₁ ν * σ_a ν) volume (grid.lo g) (grid.hi g))
    (hω₂σa : IntervalIntegrable (fun ν ↦ ω₂ ν * σ_a ν) volume (grid.lo g) (grid.hi g))
    (hKa : IntervalIntegrable (fun ν ↦ (σ_a ν / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν)
      volume (grid.lo g) (grid.hi g)) :
    grid.groupInt g (fun ν ↦ σ_a ν *
      (B ν - reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω ν)) =
      weightedAbsorb grid g ω₂ σ_a * B_g - weightedAbsorb grid g ω₁ σ_a * ρ_g -
        piecewiseMean grid g σ_a * Q_g Ω -
        (grid.groupInt g (fun ν ↦ (σ_a ν / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν) /
          grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)) *
          ⟪Ω.1, R_g⟫_ℝ := by
  have hw := (grid.width_pos g).ne'
  let D := grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)
  rw [grid.groupInt_congr (f₂ := fun ν ↦ (((grid.width g)⁻¹ * B_g) * (ω₂ ν * σ_a ν) -
        ((grid.width g)⁻¹ * ρ_g) * (ω₁ ν * σ_a ν)) -
      (((grid.width g)⁻¹ * Q_g Ω) * σ_a ν +
        (⟪Ω.1, R_g⟫_ℝ / D) * ((σ_a ν / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν))) g (fun ν _ ↦ by
      rw [reconstructedIntensity_def, slopeRho_def, slopeFlux_def]; dsimp only [D]
      field_simp [hw]; ring),
    grid.groupInt_sub g ((hω₂σa.const_mul _).sub (hω₁σa.const_mul _))
      ((hσa.const_mul _).add (hKa.const_mul _)),
    grid.groupInt_sub g (hω₂σa.const_mul _) (hω₁σa.const_mul _),
    grid.groupInt_add g (hσa.const_mul _) (hKa.const_mul _),
    grid.groupInt_const_mul, grid.groupInt_const_mul, grid.groupInt_const_mul,
    grid.groupInt_const_mul, weightedAbsorb_def, weightedAbsorb_def, piecewiseMean_def]
  dsimp only [D]; ring

/-- Exact group scattering integral evaluation (L1018--1023). -/
theorem groupInt_scatter_reconstructedIntensity {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ω₁ ω₂ : ℝ → ℝ} {L_a L_s : ℝ} {σ_a σ_s B dB_dT : ℝ → ℝ}
    {B_g ρ_g : ℝ} {R_g : Space3} {Q_g : Sphere3 → ℝ} (Ω : Sphere3)
    (hQ_int : Integrable Q_g (sphereMeasure 3)) (hQ_avg : angAvg Q_g = 0)
    (hσs : IntervalIntegrable σ_s volume (grid.lo g) (grid.hi g))
    (hKs : IntervalIntegrable (fun ν ↦ (σ_s ν / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν)
      volume (grid.lo g) (grid.hi g)) :
    grid.groupInt g (fun ν ↦ σ_s ν *
      (angAvg (fun Ω' ↦
        reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω' ν) -
       reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω ν)) =
      -(piecewiseMean grid g σ_s * Q_g Ω) -
        (grid.groupInt g (fun ν ↦ (σ_s ν / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν) /
          grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)) *
          ⟪Ω.1, R_g⟫_ℝ := by
  have hw := (grid.width_pos g).ne'
  let D := grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)
  rw [grid.groupInt_congr (f₂ := fun ν ↦ -((grid.width g)⁻¹ * Q_g Ω) * σ_s ν -
      (⟪Ω.1, R_g⟫_ℝ / D) * ((σ_s ν / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν)) g (fun ν _ ↦ by
      rw [angAvg_reconstructedIntensity grid g hQ_int hQ_avg ν,
        reconstructedIntensity_def, slopeFlux_def]
      dsimp only [D]; field_simp [hw]; ring),
    grid.groupInt_sub g (hσs.const_mul _) (hKs.const_mul _),
    grid.groupInt_const_mul, grid.groupInt_const_mul, piecewiseMean_def]
  dsimp only [D]; ring

/-- Exact decomposed collision operator identity (eqs. 4.6a--4.7, L1028--1039). -/
theorem decomposed_collision_operator_eq {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ω₁ ω₂ : ℝ → ℝ} {L_a L_s T : ℝ} {σ_a σ_s B : ℝ → ℝ}
    {B_g ρ_g : ℝ} {R_g : Space3} {Q_g : Sphere3 → ℝ} (Ω : Sphere3)
    (hT : 0 < T) (hL : L_a + L_s ≠ 0)
    (hden : ∀ ν ∈ uIcc (grid.lo g) (grid.hi g), L_a * σ_a ν + L_s * σ_s ν ≠ 0)
    (hQ_int : Integrable Q_g (sphereMeasure 3)) (hQ_avg : angAvg Q_g = 0)
    (hσa : IntervalIntegrable σ_a volume (grid.lo g) (grid.hi g))
    (hσs : IntervalIntegrable σ_s volume (grid.lo g) (grid.hi g))
    (hω₁σa : IntervalIntegrable (fun ν ↦ ω₁ ν * σ_a ν) volume (grid.lo g) (grid.hi g))
    (hω₂σa : IntervalIntegrable (fun ν ↦ ω₂ ν * σ_a ν) volume (grid.lo g) (grid.hi g))
    (hKa : IntervalIntegrable (fun ν ↦ (σ_a ν / (L_a * σ_a ν + L_s * σ_s ν)) *
      dimensionlessPlanckDerivT ν T) volume (grid.lo g) (grid.hi g))
    (hKs : IntervalIntegrable (fun ν ↦ (σ_s ν / (L_a * σ_a ν + L_s * σ_s ν)) *
      dimensionlessPlanckDerivT ν T) volume (grid.lo g) (grid.hi g)) :
    L_a * grid.groupInt g (fun ν ↦ σ_a ν *
      (B ν - reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B
        (fun μ ↦ dimensionlessPlanckDerivT μ T) B_g ρ_g R_g Q_g Ω ν)) +
    L_s * grid.groupInt g (fun ν ↦ σ_s ν *
      (angAvg (fun Ω' ↦ reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B
        (fun μ ↦ dimensionlessPlanckDerivT μ T) B_g ρ_g R_g Q_g Ω' ν) -
       reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B
        (fun μ ↦ dimensionlessPlanckDerivT μ T) B_g ρ_g R_g Q_g Ω ν)) =
      L_a * weightedAbsorb grid g ω₂ σ_a * B_g - L_a * weightedAbsorb grid g ω₁ σ_a * ρ_g -
        (L_a + L_s) * decomposedTotalOpacity grid g L_a L_s σ_a σ_s T * ⟪Ω.1, R_g⟫_ℝ -
        (L_a * piecewiseMean grid g σ_a + L_s * piecewiseMean grid g σ_s) * Q_g Ω := by
  rw [groupInt_absorb_reconstructedIntensity grid g Ω hσa hω₁σa hω₂σa hKa,
    groupInt_scatter_reconstructedIntensity grid g Ω hQ_int hQ_avg hσs hKs]
  have hsum_num : L_a * grid.groupInt g (fun ν ↦ (σ_a ν / (L_a * σ_a ν + L_s * σ_s ν)) *
      dimensionlessPlanckDerivT ν T) + L_s * grid.groupInt g (fun ν ↦
      (σ_s ν / (L_a * σ_a ν + L_s * σ_s ν)) * dimensionlessPlanckDerivT ν T) =
      grid.groupPlanckDerivT g T := by
    rw [← grid.groupInt_const_mul, ← grid.groupInt_const_mul,
      ← grid.groupInt_add g (hKa.const_mul L_a) (hKs.const_mul L_s), FreqGrid.groupPlanckDerivT_def]
    exact grid.groupInt_congr g fun ν hν ↦ by have hd := hden ν hν; field_simp [hd]
  have hσt : (L_a + L_s) * decomposedTotalOpacity grid g L_a L_s σ_a σ_s T =
      grid.groupPlanckDerivT g T / grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) *
        dimensionlessPlanckDerivT μ T) := by
    rw [decomposedTotalOpacity_def]; field_simp [hL, (grid.groupPlanckDerivT_pos g hT).ne']
  rw [hσt, ← hsum_num]; ring

/-- Integrating the absorption collision term over `S²` recovers eq. (4.6b). -/
theorem sphereIntegral_absorb_reconstructedIntensity {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    {ω₁ ω₂ : ℝ → ℝ} {L_a L_s : ℝ} {σ_a σ_s B dB_dT : ℝ → ℝ}
    {B_g ρ_g : ℝ} {R_g : Space3} {Q_g : Sphere3 → ℝ}
    (hQ_int : Integrable Q_g (sphereMeasure 3)) (hQ_avg : angAvg Q_g = 0)
    (hσa : IntervalIntegrable σ_a volume (grid.lo g) (grid.hi g))
    (hω₁σa : IntervalIntegrable (fun ν ↦ ω₁ ν * σ_a ν) volume (grid.lo g) (grid.hi g))
    (hω₂σa : IntervalIntegrable (fun ν ↦ ω₂ ν * σ_a ν) volume (grid.lo g) (grid.hi g))
    (hKa : IntervalIntegrable (fun ν ↦ (σ_a ν / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν)
      volume (grid.lo g) (grid.hi g)) :
    ∫ Ω, L_a * grid.groupInt g (fun ν ↦ σ_a ν *
      (reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω ν - B ν))
      ∂sphereMeasure 3 =
      4 * Real.pi * L_a *
        (weightedAbsorb grid g ω₁ σ_a * ρ_g - weightedAbsorb grid g ω₂ σ_a * B_g) := by
  let c₀ := weightedAbsorb grid g ω₁ σ_a * ρ_g - weightedAbsorb grid g ω₂ σ_a * B_g
  let cR := grid.groupInt g (fun ν ↦ (σ_a ν / (L_a * σ_a ν + L_s * σ_s ν)) * dB_dT ν) /
    grid.groupInt g (fun μ ↦ (1 / (L_a * σ_a μ + L_s * σ_s μ)) * dB_dT μ)
  have hQ_int' : Integrable (fun Ω : Sphere3 ↦ piecewiseMean grid g σ_a * Q_g Ω)
      (sphereMeasure 3) := hQ_int.const_mul _
  have hR_int : Integrable (fun Ω : Sphere3 ↦ cR * ⟪Ω.1, R_g⟫_ℝ) (sphereMeasure 3) :=
    (integrable_sphere_inner R_g).const_mul cR
  have hQR : Integrable (fun Ω : Sphere3 ↦ piecewiseMean grid g σ_a * Q_g Ω + cR * ⟪Ω.1, R_g⟫_ℝ)
      (sphereMeasure 3) := hQ_int'.add hR_int
  have hQ_zero : ∫ Ω, piecewiseMean grid g σ_a * Q_g Ω ∂sphereMeasure 3 = 0 := by
    rw [integral_const_mul, ← four_pi_mul_angAvg, hQ_avg, mul_zero, mul_zero]
  rw [show (fun Ω : Sphere3 ↦ L_a * grid.groupInt g (fun ν ↦ σ_a ν *
        (reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω ν - B ν))) =
      fun Ω ↦ L_a * (c₀ + (piecewiseMean grid g σ_a * Q_g Ω + cR * ⟪Ω.1, R_g⟫_ℝ)) from
    funext fun Ω ↦ by
      have heq_neg : grid.groupInt g (fun ν ↦ σ_a ν * (reconstructedIntensity grid g ω₁ ω₂
          L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g Q_g Ω ν - B ν)) = -grid.groupInt g (fun ν ↦
          σ_a ν * (B ν - reconstructedIntensity grid g ω₁ ω₂ L_a L_s σ_a σ_s B dB_dT B_g ρ_g R_g
            Q_g Ω ν)) := by
        rw [← neg_one_mul (grid.groupInt g _), ← grid.groupInt_const_mul]
        exact grid.groupInt_congr g fun ν _ ↦ by ring
      rw [heq_neg, groupInt_absorb_reconstructedIntensity grid g Ω hσa hω₁σa hω₂σa hKa]
      dsimp only [c₀, cR]; ring,
    integral_const_mul, integral_add (f := fun _ ↦ c₀) (integrable_const c₀) hQR,
    integral_add hQ_int' hR_int, hQ_zero, integral_const_mul, integral_sphere_inner_eq_zero,
    mul_zero, add_zero, add_zero, integral_const, smul_eq_mul, ← sphereArea_def, sphereArea_three]
  dsimp only [c₀]; ring

private lemma weightedAbsorb_div_weight {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_a w : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    weightedAbsorb grid g (fun ν ↦ w ν / ((grid.width g)⁻¹ * c)) σ_a =
      grid.groupInt g (fun ν ↦ σ_a ν * w ν) / c := by
  have hw := (grid.width_pos g).ne'
  rw [weightedAbsorb_def, grid.groupInt_congr (f₂ := fun ν ↦ (grid.width g / c) * (σ_a ν * w ν)) g
    (fun ν _ ↦ by field_simp [hc, hw]), grid.groupInt_const_mul]
  field_simp [hc, hw]

/-- Weight specialization 1 (L1044): piecewise constant `ω₁ = ω₂ = 1`. -/
theorem piecewise_weight_norm {G : ℕ} (grid : FreqGrid G) (g : Fin G) :
    (grid.width g)⁻¹ * grid.groupInt g (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [FreqGrid.groupInt_const, mul_one, inv_mul_cancel₀ (grid.width_pos g).ne']

/-- Piecewise-constant weighted absorption equals `piecewiseMean` (L1046). -/
theorem weightedAbsorb_one {G : ℕ} (grid : FreqGrid G) (g : Fin G) (σ_a : ℝ → ℝ) :
    weightedAbsorb grid g (fun _ ↦ (1 : ℝ)) σ_a = piecewiseMean grid g σ_a := by
  simp [weightedAbsorb_def, piecewiseMean_def]

/-- Weight specialization 2 (L1049): Rosseland temperature-derivative weight normalization. -/
theorem rosseland_weight_norm {G : ℕ} (grid : FreqGrid G) (g : Fin G) {T : ℝ} (hT : 0 < T) :
    (grid.width g)⁻¹ * grid.groupInt g (fun ν ↦ dimensionlessPlanckDerivT ν T /
      ((grid.width g)⁻¹ * grid.groupPlanckDerivT g T)) = 1 := by
  rw [FreqGrid.groupInt_def, intervalIntegral.integral_div, ← FreqGrid.groupInt_def,
    ← FreqGrid.groupPlanckDerivT_def]
  field_simp [(grid.groupPlanckDerivT_pos g hT).ne', (grid.width_pos g).ne']

/-- Rosseland-weighted group absorption coefficient (L1051--1052). -/
theorem weightedAbsorb_rosseland {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_a : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    weightedAbsorb grid g (fun ν ↦ dimensionlessPlanckDerivT ν T /
      ((grid.width g)⁻¹ * grid.groupPlanckDerivT g T)) σ_a =
      grid.groupInt g (fun ν ↦ σ_a ν * dimensionlessPlanckDerivT ν T) /
        grid.groupPlanckDerivT g T :=
  weightedAbsorb_div_weight grid g σ_a (fun ν ↦ dimensionlessPlanckDerivT ν T)
    (grid.groupPlanckDerivT_pos g hT).ne'

/-- Weight specialization 3 (L1055): Planck weight normalization. -/
theorem planck_weight_norm {G : ℕ} (grid : FreqGrid G) (g : Fin G) {T : ℝ} (hT : 0 < T) :
    (grid.width g)⁻¹ * grid.groupInt g
      (fun ν ↦ dimensionlessPlanck ν T / ((grid.width g)⁻¹ * grid.groupPlanck g T)) = 1 := by
  rw [FreqGrid.groupInt_def, intervalIntegral.integral_div, ← FreqGrid.groupInt_def,
    ← FreqGrid.groupPlanck_def]
  field_simp [(grid.groupPlanck_pos g hT).ne', (grid.width_pos g).ne']

/-- Planck-weighted group absorption equals `planckMeanAbsorb` (L1057--1058). -/
theorem weightedAbsorb_planck {G : ℕ} (grid : FreqGrid G) (g : Fin G)
    (σ_a : ℝ → ℝ) {T : ℝ} (hT : 0 < T) :
    weightedAbsorb grid g (fun ν ↦ dimensionlessPlanck ν T / ((grid.width g)⁻¹ *
      grid.groupPlanck g T)) σ_a = planckMeanAbsorb grid g σ_a T := by
  rw [planckMeanAbsorb_def]
  exact weightedAbsorb_div_weight grid g σ_a (fun ν ↦ dimensionlessPlanck ν T)
    (grid.groupPlanck_pos g hT).ne'

end Papers.arxiv_2211_16695

end
