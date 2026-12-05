module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v1),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11902.PlatoCorrelationFunctions
public import Papers.arxiv_2212_11902.ConeL1Extension
public import Papers.arxiv_2212_11902.ConeMinlos

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Local Projections, Correlation Functions, and Position Correlations on `𝕂_0(ℝ^d)`

This module formalizes Section 4.3 of *Classical gases with singular densities*
(`arXiv:2212.11902v1`, lines 1211–1293), establishing local projections `μ^Λ` and mark-local
absolute continuity on `𝕂(ℝ^d)` (Definition 4.22), comparison with `Π(ℝ^d_0 × ℝ^d)` (Lemma 4.24
and Proposition 4.25), existence and the integral formula for the Radon–Nikodym correlation
function `k_μ = dρ_μ / dℒ_σ` (Theorem 4.26), symmetric `n`-point correlation functions
`k_μ^{(n)}` (Definition 4.27), position correlation functions `ϰ_{μ, h}^{(n)}` (Definition 4.28
and Remark 4.29), and non-vacuity on `singularMaxwellianMeasure d`, all proved under standard Lean
axioms. (Proposition 4.23 is formalized in `ConeL1Extension.lean` as
`isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_plato`.)

## Main declarations

- **Local projections & mark-local AC (Definition 4.22)**:
  `coneProjectionMeasure`, `coneProjectionMeasure_eq_map_platoProjectionMeasure`,
  `coneProjectionMeasure_conePoissonMeasure`, `IsMarkLocallyACK`,
  `isMarkLocallyACK_conePoissonMeasure`,
  `IsMarkLocallyACK.absolutelyContinuous_of_isCompact_closure`.
- **Comparison with Plato space (Lemma 4.24 & Proposition 4.25)**:
  `IsMarkLocallyACK.isLocallyACPi_map_reflectEquiv_symm`, `isMarkLocallyACK_iff_isLocallyACPi`,
  `hasFiniteLocalMomentsPi_map_reflectEquiv_symm`,
  `platoCorrMeasure_map_reflectEquiv_symm_absolutelyContinuous`,
  `withDensity_platoCorrelationFun_map_reflectEquiv_symm_eq`.
- **Correlation function existence & Poisson benchmark (Theorem 4.26)**:
  `IsMarkLocallyFiniteMeasureK0.isLocallyFiniteMeasurePi0_map_symm`,
  `IsMarkLocallyFiniteMeasureK0.sigmaFinite`,
  `coneCorrelationMeasure_absolutelyContinuous_lebesguePoissonK0`, `coneCorrelationFun`,
  `rnDeriv_coneCorrelationMeasure_ae_eq`, `coneCorrelationFun_ae_eq_platoCorrelationFun_comp`,
  `withDensity_coneCorrelationFun_eq_coneCorrelationMeasure`,
  `coneCorrelationMeasure_conePoissonMeasure`, `coneCorrelationFun_conePoissonMeasure_ae_eq_one`,
  `coneCorrelationFun_ae_eq_integral`.
- **Symmetric `n`-point correlation functions (Definition 4.27)**:
  `coneNPointCorrelationFun`, `coneNPointCorrelationFun_comp_perm`,
  `measurable_coneNPointCorrelationFun`, `pairTest_reflectFiniteEquiv_tupleToFinitePlato`,
  `ae_eq_coneNPointCorrelationFun_of_ae_eq`,
  `coneNPointCorrelationFun_coneCorrelationFun_ae_eq_plato`,
  `coneNPointCorrelationFun_conePoissonMeasure_ae_eq_one`.
- **Position correlation functions (Definition 4.28 & Remark 4.29)**:
  `conePositionCorrelationFun`, `measurable_conePositionCorrelationFun`,
  `conePositionCorrelationFun_comp_perm`, `integral_mul_conePositionCorrelationFun_eq`,
  `conePositionCorrelationFun_const_one`, `conePositionCorrelationFun_conePoissonMeasure_ae_eq`.
- **Non-vacuity on `singularMaxwellianMeasure d`**:
  `integrable_inner_singularMaxwellianMeasure`, `integral_inner_singularMaxwellianMeasure`,
  `singularMaxwellian_theorem4_26_nonvacuous`,
  `conePositionCorrelationFun_singularMaxwellian_ae_eq`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v1`, Section 4.3, lines 1211–1293):
  - Definition 4.22 (lines 1215–1228): `coneProjectionMeasure`, `IsMarkLocallyACK`.
  - Proposition 4.23 (`\label{loc_finite_pi_k}`, lines 1230–1245): proved in
    `ConeL1Extension.lean`.
  - Lemma 4.24 (`\label{loc_ac_pi_k}`, lines 1247–1249):
    `IsMarkLocallyACK.isLocallyACPi_map_reflectEquiv_symm`, `isMarkLocallyACK_iff_isLocallyACPi`.
  - Proposition 4.25 (`\label{density_from_k_pi}`, lines 1250–1256):
    `hasFiniteLocalMomentsPi_map_reflectEquiv_symm`,
    `platoCorrMeasure_map_reflectEquiv_symm_absolutelyContinuous`,
    `withDensity_platoCorrelationFun_map_reflectEquiv_symm_eq`.
  - Theorem 4.26 (lines 1258–1263):
    `coneCorrelationMeasure_absolutelyContinuous_lebesguePoissonK0`, `coneCorrelationFun`,
    `withDensity_coneCorrelationFun_eq_coneCorrelationMeasure`,
    `coneCorrelationFun_ae_eq_integral`.
  - Definition 4.27 (`\label{def_corrfn_k}`, lines 1267–1281): `coneNPointCorrelationFun`.
  - Definition 4.28 & Remark 4.29 (lines 1283–1293): `conePositionCorrelationFun`,
    `integral_mul_conePositionCorrelationFun_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.Probability
open scoped CompactlySupported ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### 1. Local projections and mark-local absolute continuity (Definition 4.22) -/

section LocalProjections

/-- Local window projection `μ^Λ = μ ∘ p_Λ⁻¹` of a measure `μ` on `𝕂(ℝ^d)` along the marked
projection `DiscreteRadonCone.markProj Λ` (Definition 4.22(1)). -/
def coneProjectionMeasure {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    (Λ : Set (PhaseSpace d)) : Measure (DiscreteRadonCone d) :=
  μ.map (DiscreteRadonCone.markProj Λ)

/-- Defining equation for `coneProjectionMeasure`. -/
theorem coneProjectionMeasure_def {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    (Λ : Set (PhaseSpace d)) :
    coneProjectionMeasure μ Λ = μ.map (DiscreteRadonCone.markProj Λ) :=
  (rfl)

/-- Pulling `coneProjectionMeasure μ Λ` back along `ℛ⁻¹` coincides with the Plato projection
measure of `μ.map ℛ⁻¹`. -/
theorem platoProjectionMeasure_map_reflectEquiv_symm {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    platoProjectionMeasure (μ.map reflectEquiv.symm) Λ =
      (coneProjectionMeasure μ Λ).map reflectEquiv.symm := by
  have hcomp₁ : PlatoSpace.window Λ ∘ reflectEquiv.symm =
      reflectEquiv.symm ∘ DiscreteRadonCone.markProj Λ := by
    ext η : 1
    simp [DiscreteRadonCone.markProj_def]
  rw [platoProjectionMeasure_def, coneProjectionMeasure_def,
    Measure.map_map (PlatoSpace.measurable_window hΛ) measurable_reflectEquiv_symm,
    Measure.map_map measurable_reflectEquiv_symm (DiscreteRadonCone.measurable_markProj hΛ),
    hcomp₁]

/-- Expressing `coneProjectionMeasure μ Λ` as the pushforward of `platoProjectionMeasure` along
`ℛ`. -/
theorem coneProjectionMeasure_eq_map_platoProjectionMeasure {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    coneProjectionMeasure μ Λ =
      (platoProjectionMeasure (μ.map reflectEquiv.symm) Λ).map reflectToCone := by
  rw [platoProjectionMeasure_map_reflectEquiv_symm μ hΛ,
    Measure.map_map measurable_reflectToCone measurable_reflectEquiv_symm,
    show (reflectToCone ∘ reflectEquiv.symm : DiscreteRadonCone d → DiscreteRadonCone d) = id from
      funext reflectToCone_reflectEquiv_symm,
    Measure.map_id]

/-- Local window projection of `conePoissonMeasure lam m` equals the reflected windowed Plato
Poisson measure. -/
theorem coneProjectionMeasure_conePoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    coneProjectionMeasure (conePoissonMeasure lam m) Λ =
      (platoWindowPoissonMeasure lam m Λ).map reflectToCone := by
  have hcomp : DiscreteRadonCone.markProj Λ ∘ reflectToCone =
      reflectToCone ∘ PlatoSpace.window Λ :=
    funext fun γ ↦ DiscreteRadonCone.markProj_reflectToCone Λ γ
  rw [coneProjectionMeasure_def, conePoissonMeasure_def,
    Measure.map_map (DiscreteRadonCone.measurable_markProj hΛ) measurable_reflectToCone,
    hcomp, ← Measure.map_map measurable_reflectToCone (PlatoSpace.measurable_window hΛ),
    ← platoWindowPoissonMeasure_def]

/-- Every local window projection `μ^Λ` of a probability measure `μ` onto a Borel set `Λ` is a
probability measure. -/
theorem isProbabilityMeasure_coneProjectionMeasure {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) [IsProbabilityMeasure μ]
    {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    IsProbabilityMeasure (coneProjectionMeasure μ Λ) :=
  ⟨by rw [coneProjectionMeasure_def,
        Measure.map_apply (DiscreteRadonCone.measurable_markProj hΛ) MeasurableSet.univ,
        preimage_univ, measure_univ]⟩

/-- Mark-local absolute continuity of `μ` with respect to `μ_λ` on `𝕂(ℝ^d)`: for every compact
phase-space window `Λ ⊆ ℝ^d_0 × ℝ^d`, `μ^Λ ≪ μ_λ^Λ` (Definition 4.22(2)). -/
def IsMarkLocallyACK {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] : Prop :=
  ∀ Λ : Set (PhaseSpace d), IsCompact Λ →
    coneProjectionMeasure μ Λ ≪ coneProjectionMeasure (conePoissonMeasure lam m) Λ

/-- Characterization of `IsMarkLocallyACK`. -/
@[simp, grind =]
theorem isMarkLocallyACK_iff {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {lam : Measure (PuncturedEuclidean d)} {m : Measure (EuclideanSpace ℝ (Fin d))}
    [SigmaFinite lam] [SigmaFinite m] :
    IsMarkLocallyACK μ lam m ↔
      ∀ Λ : Set (PhaseSpace d), IsCompact Λ →
        coneProjectionMeasure μ Λ ≪ coneProjectionMeasure (conePoissonMeasure lam m) Λ :=
  Iff.rfl

/-- The Poisson measure `conePoissonMeasure lam m` is mark-locally absolutely continuous with
respect to itself. -/
theorem isMarkLocallyACK_conePoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] :
    IsMarkLocallyACK (conePoissonMeasure lam m) lam m :=
  fun _ _ ↦ Measure.AbsolutelyContinuous.rfl

/-- Mark-local absolute continuity extends from compact windows to all relatively compact Borel
windows `Λ ⊆ ℝ^d_0 × ℝ^d`. -/
theorem IsMarkLocallyACK.absolutelyContinuous_of_isCompact_closure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} {lam : Measure (PuncturedEuclidean d)}
    {m : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite lam] [SigmaFinite m]
    (hAC : IsMarkLocallyACK μ lam m) {Λ : Set (PhaseSpace d)}
    (hΛm : MeasurableSet Λ) (hΛc : IsCompact (closure Λ)) :
    coneProjectionMeasure μ Λ ≪ coneProjectionMeasure (conePoissonMeasure lam m) Λ := by
  have hcomp : DiscreteRadonCone.markProj Λ =
      DiscreteRadonCone.markProj Λ ∘ DiscreteRadonCone.markProj (closure Λ) := funext fun η ↦ by
    simp_rw [Function.comp_apply, DiscreteRadonCone.markProj_def, reflectEquiv_symm_reflectToCone]
    apply congrArg reflectToCone
    exact PlatoSpace.ext_pts (by
      ext p
      simp only [PlatoSpace.pts_window, mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, subset_closure h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩)
  have hm := DiscreteRadonCone.measurable_markProj hΛm
  have hmc := DiscreteRadonCone.measurable_markProj hΛc.isClosed.measurableSet
  rw [coneProjectionMeasure_def, coneProjectionMeasure_def, hcomp,
    ← Measure.map_map hm hmc, ← Measure.map_map hm hmc,
    ← coneProjectionMeasure_def, ← coneProjectionMeasure_def]
  exact (hAC (closure Λ) hΛc).map hm

end LocalProjections

/-! ### 2. Comparison with Plato space (Lemma 4.24 & Proposition 4.25) -/

section ComparisonWithPlato

/-- Pushing a probability measure on `𝕂(ℝ^d)` back along `ℛ⁻¹` yields a probability measure on
`Π(ℝ^d_0 × ℝ^d)`. -/
theorem isProbabilityMeasure_map_reflectEquiv_symm {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map reflectEquiv.symm) :=
  ⟨by rw [Measure.map_apply measurable_reflectEquiv_symm MeasurableSet.univ,
        preimage_univ, measure_univ]⟩

/-- **Lemma 4.24 (`\label{loc_ac_pi_k}`, forward direction)**: if `μ` is mark-locally absolutely
continuous with respect to `μ_λ`, then `μ.map ℛ⁻¹` is locally absolutely continuous with respect
to `π_σ`. -/
theorem IsMarkLocallyACK.isLocallyACPi_map_reflectEquiv_symm {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} {lam : Measure (PuncturedEuclidean d)}
    {m : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite lam] [SigmaFinite m]
    (hAC : IsMarkLocallyACK μ lam m) :
    IsLocallyACPi (μ.map reflectEquiv.symm) lam m := by
  rw [isLocallyACPi_iff]
  intro Λ hΛ
  have hΛm := hΛ.isClosed.measurableSet
  have hπ : platoWindowPoissonMeasure lam m Λ =
      (coneProjectionMeasure (conePoissonMeasure lam m) Λ).map reflectEquiv.symm := by
    rw [coneProjectionMeasure_conePoissonMeasure lam m hΛm,
      Measure.map_map measurable_reflectEquiv_symm measurable_reflectToCone,
      show (reflectEquiv.symm ∘ reflectToCone : PlatoSpace d → PlatoSpace d) = id from
        funext reflectEquiv_symm_reflectToCone,
      Measure.map_id]
  rw [platoProjectionMeasure_map_reflectEquiv_symm μ hΛm, hπ]
  exact (hAC Λ hΛ).map measurable_reflectEquiv_symm

/-- **Lemma 4.24 (`\label{loc_ac_pi_k}`, equivalence)**: `μ` is mark-locally absolutely continuous
with respect to `μ_λ` on `𝕂(ℝ^d)` if and only if `μ.map ℛ⁻¹` is locally absolutely continuous
with respect to `π_σ` on `Π(ℝ^d_0 × ℝ^d)`. -/
theorem isMarkLocallyACK_iff_isLocallyACPi {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite lam] [SigmaFinite m] :
    IsMarkLocallyACK μ lam m ↔ IsLocallyACPi (μ.map reflectEquiv.symm) lam m := by
  refine ⟨IsMarkLocallyACK.isLocallyACPi_map_reflectEquiv_symm, fun hAC Λ hΛ ↦ ?_⟩
  have hΛm := hΛ.isClosed.measurableSet
  rw [coneProjectionMeasure_eq_map_platoProjectionMeasure μ hΛm,
    coneProjectionMeasure_conePoissonMeasure lam m hΛm]
  exact (isLocallyACPi_iff.mp hAC Λ hΛ).map measurable_reflectToCone

/-- **Proposition 4.25 (`\label{density_from_k_pi}`, finite local moments)**: if `μ` is a
probability measure on `𝕂(ℝ^d)` whose correlation measure `ρ_μ` is mark-locally finite, then
`μ.map ℛ⁻¹` has finite local moments of all orders (`ℳ^1_fm(Π)`). -/
theorem hasFiniteLocalMomentsPi_map_reflectEquiv_symm {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} [IsProbabilityMeasure μ]
    (hmlf : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ)) :
    HasFiniteLocalMomentsPi (μ.map reflectEquiv.symm) :=
  (isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_hasFiniteLocalMomentsPi μ).mp hmlf

/-- **Proposition 4.25 (`\label{density_from_k_pi}`, absolute continuity)**: if `μ` is
mark-locally absolutely continuous with respect to `μ_λ`, then `ρ_{μ.map ℛ⁻¹} ≪ ℒ_σ`. -/
theorem platoCorrMeasure_map_reflectEquiv_symm_absolutelyContinuous {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hAC : IsMarkLocallyACK μ lam m) :
    platoCorrMeasure (μ.map reflectEquiv.symm) ≪
      lebesguePoissonMeasurePi0 (intensityMeasure lam m) :=
  have := isProbabilityMeasure_map_reflectEquiv_symm μ
  platoCorrMeasure_absolutelyContinuous_lebesguePoisson (μ.map reflectEquiv.symm) lam m hvel
    hAC.isLocallyACPi_map_reflectEquiv_symm

/-- **Proposition 4.25 (`\label{density_from_k_pi}`, pullback density)**: under mark-local
absolute continuity of `μ` and mark-local finiteness of `ρ_μ`, `ρ_{μ.map ℛ⁻¹}` has Radon–Nikodym
density `platoCorrelationFun (μ.map ℛ⁻¹) σ` with respect to `ℒ_σ`. -/
theorem withDensity_platoCorrelationFun_map_reflectEquiv_symm_eq {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hmlf : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    (hAC : IsMarkLocallyACK μ lam m) :
    (lebesguePoissonMeasurePi0 (intensityMeasure lam m)).withDensity
        (fun γ ↦ ENNReal.ofReal
          (platoCorrelationFun (μ.map reflectEquiv.symm) (intensityMeasure lam m) γ)) =
      platoCorrMeasure (μ.map reflectEquiv.symm) :=
  have := isProbabilityMeasure_map_reflectEquiv_symm μ
  withDensity_platoCorrelationFun_eq_platoCorrMeasure (μ.map reflectEquiv.symm) lam m hvel
    ((isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_plato μ).mp hmlf)
    hAC.isLocallyACPi_map_reflectEquiv_symm

end ComparisonWithPlato

/-! ### 3. Correlation function existence & Poisson benchmark (Theorem 4.26) -/

section CorrelationFunctions

/-- Pushing a mark-locally finite measure on `𝕂_0(ℝ^d)` back along `ℛ⁻¹` yields a locally finite
measure on `Π_0(ℝ^d_0 × ℝ^d)`. -/
theorem IsMarkLocallyFiniteMeasureK0.isLocallyFiniteMeasurePi0_map_symm {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} (hρ : IsMarkLocallyFiniteMeasureK0 ρ) :
    IsLocallyFiniteMeasurePi0 (ρ.map reflectFiniteEquiv.symm) := by
  rw [isLocallyFiniteMeasurePi0_iff_forall_isBoundedFinitePlatoSet]
  intro A hA
  have hAm : MeasurableSet A := (isBoundedFinitePlatoSet_iff.mp hA).1
  rw [Measure.map_apply measurable_reflectFiniteEquiv_symm hAm,
    ← reflectFiniteEquiv.image_eq_preimage_symm]
  exact (isMarkLocallyFiniteMeasureK0_iff.mp hρ) _ (isCompactMarkConeSet_image_iff.mpr hA)

/-- Every mark-locally finite measure on `𝕂_0(ℝ^d)` is σ-finite. -/
theorem IsMarkLocallyFiniteMeasureK0.sigmaFinite {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} (hρ : IsMarkLocallyFiniteMeasureK0 ρ) : SigmaFinite ρ := by
  have := hρ.isLocallyFiniteMeasurePi0_map_symm.sigmaFinite
  have hmap : (ρ.map reflectFiniteEquiv.symm).map reflectFiniteEquiv = ρ := by
    rw [Measure.map_map measurable_reflectFiniteEquiv measurable_reflectFiniteEquiv_symm,
      show (reflectFiniteEquiv ∘ reflectFiniteEquiv.symm :
        FiniteRadonCone d → FiniteRadonCone d) = id from
        funext reflectFiniteEquiv.apply_symm_apply,
      Measure.map_id]
  rw [← hmap]
  exact reflectFiniteMeasurableEquiv.sigmaFinite_map

/-- **Theorem 4.26 (absolute continuity)**: if `μ` is mark-locally absolutely continuous with
respect to `μ_λ`, then `ρ_μ ≪ ℒ_σ` on `𝕂_0(ℝ^d)`. -/
theorem coneCorrelationMeasure_absolutelyContinuous_lebesguePoissonK0 {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hAC : IsMarkLocallyACK μ lam m) :
    coneCorrelationMeasure μ ≪ lebesguePoissonMeasureK0 (intensityMeasure lam m) := by
  rw [coneCorrelationMeasure_eq_map_platoCorrelationMeasure, lebesguePoissonMeasureK0_def]
  exact (platoCorrMeasure_map_reflectEquiv_symm_absolutelyContinuous μ lam m hvel hAC).map
    measurable_reflectFiniteEquiv

/-- Correlation function `k_μ = dρ_μ / dℒ_σ` on `𝕂_0(ℝ^d)` (Theorem 4.26). -/
def coneCorrelationFun {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    (σ : Measure (PhaseSpace d)) (η : FiniteRadonCone d) : ℝ :=
  ((coneCorrelationMeasure μ).rnDeriv (lebesguePoissonMeasureK0 σ) η).toReal

/-- Defining equation for `coneCorrelationFun`. -/
theorem coneCorrelationFun_def {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    (σ : Measure (PhaseSpace d)) (η : FiniteRadonCone d) :
    coneCorrelationFun μ σ η =
      ((coneCorrelationMeasure μ).rnDeriv (lebesguePoissonMeasureK0 σ) η).toReal :=
  (rfl)

/-- `coneCorrelationFun μ σ` is Borel measurable on `𝕂_0(ℝ^d)`. -/
@[fun_prop]
theorem measurable_coneCorrelationFun {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    (σ : Measure (PhaseSpace d)) : Measurable (coneCorrelationFun μ σ) :=
  ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)

/-- `coneCorrelationFun μ σ` is pointwise nonnegative. -/
theorem coneCorrelationFun_nonneg {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    (σ : Measure (PhaseSpace d)) (η : FiniteRadonCone d) :
    0 ≤ coneCorrelationFun μ σ η :=
  ENNReal.toReal_nonneg

private lemma measurableEmbedding_reflectFiniteEquiv (d : ℕ) :
    MeasurableEmbedding (reflectFiniteEquiv (d := d)) where
  injective := reflectFiniteEquiv.injective
  measurable := measurable_reflectFiniteEquiv
  measurableSet_image' s hs := by
    rw [reflectFiniteEquiv.image_eq_preimage_symm]
    exact measurable_reflectFiniteEquiv_symm hs

private lemma measurableEmbedding_reflectFiniteEquiv_symm (d : ℕ) :
    MeasurableEmbedding (reflectFiniteEquiv (d := d)).symm where
  injective := reflectFiniteEquiv.symm.injective
  measurable := measurable_reflectFiniteEquiv_symm
  measurableSet_image' s hs := by
    rw [reflectFiniteEquiv.symm.image_eq_preimage_symm, Equiv.symm_symm]
    exact measurable_reflectFiniteEquiv hs

private lemma measurableEmbedding_reflectToCone (d : ℕ) :
    MeasurableEmbedding (reflectToCone (d := d)) where
  injective := reflectToCone_injective
  measurable := measurable_reflectToCone
  measurableSet_image' s hs := by
    have himg : reflectToCone '' s = reflectEquiv.symm ⁻¹' s := by
      ext η; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨γ, hγ, hη⟩ ↦ by rwa [← hη, reflectEquiv_symm_reflectToCone],
        fun hη ↦ ⟨reflectEquiv.symm η, hη, reflectToCone_reflectEquiv_symm η⟩⟩
    rw [himg]; exact measurable_reflectEquiv_symm hs

private lemma map_reflectFiniteEquiv_symm_lebesguePoissonMeasureK0 {d : ℕ}
    (σ : Measure (PhaseSpace d)) :
    (lebesguePoissonMeasureK0 σ).map reflectFiniteEquiv.symm = lebesguePoissonMeasurePi0 σ := by
  rw [lebesguePoissonMeasureK0_def,
    Measure.map_map measurable_reflectFiniteEquiv_symm measurable_reflectFiniteEquiv,
    show (reflectFiniteEquiv.symm ∘ reflectFiniteEquiv :
      FinitePlatoSpace d → FinitePlatoSpace d) = id from
      funext reflectFiniteEquiv.symm_apply_apply,
    Measure.map_id]

/-- When `ρ_μ` is mark-locally finite, `(dρ_μ / dℒ_σ)(η)` agrees `ℒ_σ`-a.e. with the pullback
Radon–Nikodym derivative `(dρ_{μ.map ℛ⁻¹} / dℒ_σ)(ℛ⁻¹ η)`. -/
theorem rnDeriv_coneCorrelationMeasure_ae_eq {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    (σ : Measure (PhaseSpace d)) [IsLocallyFiniteMeasure σ]
    (hmlf : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ)) :
    (coneCorrelationMeasure μ).rnDeriv (lebesguePoissonMeasureK0 σ) =ᵐ[lebesguePoissonMeasureK0 σ]
      fun η ↦ (platoCorrMeasure (μ.map reflectEquiv.symm)).rnDeriv
        (lebesguePoissonMeasurePi0 σ) (reflectFiniteEquiv.symm η) := by
  have := hmlf.sigmaFinite
  have h := (measurableEmbedding_reflectFiniteEquiv_symm d).rnDeriv_map
    (coneCorrelationMeasure μ) (lebesguePoissonMeasureK0 σ)
  rw [← platoCorrelationMeasure_map_reflectEquiv_symm μ,
    map_reflectFiniteEquiv_symm_lebesguePoissonMeasureK0 σ] at h
  exact h.symm

/-- When `ρ_μ` is mark-locally finite, `k_μ(η) = k_{μ.map ℛ⁻¹}(ℛ⁻¹ η)` for `ℒ_σ`-a.e. `η`. -/
theorem coneCorrelationFun_ae_eq_platoCorrelationFun_comp {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) (σ : Measure (PhaseSpace d)) [IsLocallyFiniteMeasure σ]
    (hmlf : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ)) :
    ∀ᵐ η ∂(lebesguePoissonMeasureK0 σ),
      coneCorrelationFun μ σ η =
        platoCorrelationFun (μ.map reflectEquiv.symm) σ (reflectFiniteEquiv.symm η) := by
  filter_upwards [rnDeriv_coneCorrelationMeasure_ae_eq μ σ hmlf] with η hη
  rw [coneCorrelationFun_def, platoCorrelationFun_def, hη]

/-- When `ρ_μ` is mark-locally finite, `k_μ(ℛ γ) = k_{μ.map ℛ⁻¹}(γ)` for `ℒ_σ`-a.e. `γ`. -/
theorem coneCorrelationFun_reflectFiniteEquiv_ae_eq {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) (σ : Measure (PhaseSpace d)) [IsLocallyFiniteMeasure σ]
    (hmlf : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ)) :
    ∀ᵐ γ ∂(lebesguePoissonMeasurePi0 σ),
      coneCorrelationFun μ σ (reflectFiniteEquiv γ) =
        platoCorrelationFun (μ.map reflectEquiv.symm) σ γ := by
  have h := coneCorrelationFun_ae_eq_platoCorrelationFun_comp μ σ hmlf
  rw [lebesguePoissonMeasureK0_def] at h
  have h' := (measurableEmbedding_reflectFiniteEquiv d).ae_map_iff.mp h
  simpa only [reflectFiniteEquiv.symm_apply_apply] using h'

/-- `k_μ` is the Radon–Nikodym density of `ρ_μ` with respect to `ℒ_σ` whenever `ρ_μ ∈ ℳ_mlf(𝕂_0)`
and `ρ_μ ≪ ℒ_σ`. -/
theorem withDensity_coneCorrelationFun_eq_coneCorrelationMeasure_of_ac {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) (σ : Measure (PhaseSpace d)) [IsLocallyFiniteMeasure σ]
    (hmlf : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    (hac : coneCorrelationMeasure μ ≪ lebesguePoissonMeasureK0 σ) :
    (lebesguePoissonMeasureK0 σ).withDensity
        (fun η ↦ ENNReal.ofReal (coneCorrelationFun μ σ η)) =
      coneCorrelationMeasure μ := by
  have := hmlf.sigmaFinite
  have hae : (fun η ↦ ENNReal.ofReal (coneCorrelationFun μ σ η)) =ᵐ[lebesguePoissonMeasureK0 σ]
      (coneCorrelationMeasure μ).rnDeriv (lebesguePoissonMeasureK0 σ) := by
    filter_upwards
      [Measure.rnDeriv_lt_top (coneCorrelationMeasure μ) (lebesguePoissonMeasureK0 σ)]
      with η hη
    rw [coneCorrelationFun_def, ENNReal.ofReal_toReal hη.ne]
  rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq _ _ hac]

/-- **Theorem 4.26**: if `μ` is a probability measure on `𝕂(ℝ^d)` that is mark-locally absolutely
continuous with respect to `μ_λ` and whose correlation measure `ρ_μ` is mark-locally finite, then
`k_μ = coneCorrelationFun μ (λ ⊗ m)` is the density of `ρ_μ` with respect to `ℒ_{λ ⊗ m}`. -/
theorem withDensity_coneCorrelationFun_eq_coneCorrelationMeasure {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hmlf : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    (hAC : IsMarkLocallyACK μ lam m) :
    (lebesguePoissonMeasureK0 (intensityMeasure lam m)).withDensity
        (fun η ↦ ENNReal.ofReal (coneCorrelationFun μ (intensityMeasure lam m) η)) =
      coneCorrelationMeasure μ :=
  withDensity_coneCorrelationFun_eq_coneCorrelationMeasure_of_ac μ (intensityMeasure lam m) hmlf
    (coneCorrelationMeasure_absolutelyContinuous_lebesguePoissonK0 μ lam m hvel hAC)

/-- **Poisson correlation-measure benchmark**: the correlation measure of
`conePoissonMeasure lam m` is `lebesguePoissonMeasureK0 (intensityMeasure lam m)`. -/
theorem coneCorrelationMeasure_conePoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) :
    coneCorrelationMeasure (conePoissonMeasure lam m) =
      lebesguePoissonMeasureK0 (intensityMeasure lam m) := by
  rw [conePoissonMeasure_def, coneCorrelationMeasure_map_reflectToCone,
    platoCorrMeasure_platoPoissonMeasure lam m hvel, ← lebesguePoissonMeasureK0_def]

/-- The correlation function of `conePoissonMeasure lam m` equals `1` `ℒ_{λ ⊗ m}`-almost
everywhere. -/
theorem coneCorrelationFun_conePoissonMeasure_ae_eq_one {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) :
    ∀ᵐ η ∂(lebesguePoissonMeasureK0 (intensityMeasure lam m)),
      coneCorrelationFun (conePoissonMeasure lam m) (intensityMeasure lam m) η = 1 := by
  filter_upwards [Measure.rnDeriv_self (lebesguePoissonMeasureK0 (intensityMeasure lam m))]
    with η hη
  rw [coneCorrelationFun_def, coneCorrelationMeasure_conePoissonMeasure lam m hvel, hη]
  simp

/-- Integral representation of `k_μ` on `ℛ(Π_0(Λ))` for any compact window `Λ ⊆ ℝ^d_0 × ℝ^d`:
`k_μ(η) = ∫_{𝕂(Λ)} (dμ^Λ / dμ_λ^Λ)(η +_L ξ) μ_λ^Λ(dξ)` for `ℒ_σ`-a.e. `η ∈ ℛ(Π_0(Λ))`. -/
theorem coneCorrelationFun_ae_eq_integral {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hmlf : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    (hAC : IsMarkLocallyACK μ lam m) {Λ : Set (PhaseSpace d)} (hΛ : IsCompact Λ) :
    ∀ᵐ η ∂((lebesguePoissonMeasureK0 (intensityMeasure lam m)).restrict
        (reflectFiniteEquiv '' platoSupportedIn d Λ)),
      Integrable (fun ξ ↦ ((coneProjectionMeasure μ Λ).rnDeriv
          (coneProjectionMeasure (conePoissonMeasure lam m) Λ)
          (DiscreteRadonCone.unionLeft η ξ)).toReal)
          (coneProjectionMeasure (conePoissonMeasure lam m) Λ) ∧
        coneCorrelationFun μ (intensityMeasure lam m) η =
          ∫ ξ, ((coneProjectionMeasure μ Λ).rnDeriv
              (coneProjectionMeasure (conePoissonMeasure lam m) Λ)
              (DiscreteRadonCone.unionLeft η ξ)).toReal
            ∂(coneProjectionMeasure (conePoissonMeasure lam m) Λ) := by
  let σ := intensityMeasure lam m
  let ℒπ := lebesguePoissonMeasurePi0 σ
  let ℒK := lebesguePoissonMeasureK0 σ
  let μ₀ := μ.map reflectEquiv.symm
  let μΛ := platoProjectionMeasure μ₀ Λ
  let πΛ := platoWindowPoissonMeasure lam m Λ
  let ρΛ := coneProjectionMeasure μ Λ
  let νΛ := coneProjectionMeasure (conePoissonMeasure lam m) Λ
  have hΛm : MeasurableSet Λ := hΛ.isClosed.measurableSet
  have hmSupp : MeasurableSet (platoSupportedIn d Λ) := measurableSet_platoSupportedIn hΛm
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_reflectEquiv_symm μ
  have hprob_μΛ : IsProbabilityMeasure μΛ := isProbabilityMeasure_platoProjectionMeasure μ₀ hΛm
  have hprob_πΛ : IsProbabilityMeasure πΛ :=
    isProbabilityMeasure_platoWindowPoissonMeasure lam m hvel hΛm
  have hD_ae : (fun γ ↦ ρΛ.rnDeriv νΛ (reflectToCone γ)) =ᵐ[πΛ] μΛ.rnDeriv πΛ := by
    have h := (measurableEmbedding_reflectToCone d).rnDeriv_map μΛ πΛ
    have hρ : ρΛ = μΛ.map reflectToCone :=
      coneProjectionMeasure_eq_map_platoProjectionMeasure μ hΛm
    have hν : νΛ = πΛ.map reflectToCone := coneProjectionMeasure_conePoissonMeasure lam m hΛm
    rw [← hρ, ← hν] at h
    exact h
  let Nπ : Set (PlatoSpace d) := {γ | ρΛ.rnDeriv νΛ (reflectToCone γ) ≠ μΛ.rnDeriv πΛ γ}
  have hNπ_meas : MeasurableSet Nπ :=
    (measurableSet_eq_fun ((Measure.measurable_rnDeriv _ _).comp measurable_reflectToCone)
      (Measure.measurable_rnDeriv _ _)).compl
  have hNπ_zero : πΛ Nπ = 0 := ae_iff.mp hD_ae
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(σ Λ).toReal))
  have hc_ne : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hπΛ_eq : πΛ = c • (ℒπ.restrict (platoSupportedIn d Λ)).map FinitePlatoSpace.toPlato :=
    platoWindowPoissonMeasure_eq_map_lebesguePoisson lam m hvel hΛ.isBounded hΛm
  let N₀ : Set (FinitePlatoSpace d) :=
    platoSupportedIn d Λ ∩ FinitePlatoSpace.toPlato ⁻¹' Nπ
  have hN₀_meas : MeasurableSet N₀ :=
    hmSupp.inter (FinitePlatoSpace.measurable_toPlato hNπ_meas)
  have hN₀_zero : ℒπ N₀ = 0 := by
    have hc_mul : c * ℒπ N₀ = 0 := by
      have h1 : πΛ Nπ = c * (ℒπ.restrict (platoSupportedIn d Λ))
          (FinitePlatoSpace.toPlato ⁻¹' Nπ) := by
        rw [hπΛ_eq, smul_apply, smul_eq_mul,
          Measure.map_apply FinitePlatoSpace.measurable_toPlato hNπ_meas]
      rw [Measure.restrict_apply (FinitePlatoSpace.measurable_toPlato hNπ_meas),
        inter_comm, hNπ_zero] at h1
      exact h1.symm
    exact (mul_eq_zero.mp hc_mul).resolve_left hc_ne
  let G : FinitePlatoSpace d → ℝ≥0∞ := N₀.indicator 1
  let H : FinitePlatoSpace d × FinitePlatoSpace d → ℝ≥0∞ := fun p ↦
    (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ≥0∞) p.1 *
      (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ≥0∞) p.2
  have hGm : Measurable G := measurable_one.indicator hN₀_meas
  have hHm : Measurable H := ((measurable_one.indicator hmSupp).comp measurable_fst).mul
    ((measurable_one.indicator hmSupp).comp measurable_snd)
  have hMinlos := lintegral_lebesguePoissonMeasurePi0_mul_union lam m hGm hHm
  have hMinlos_R : (∫⁻ γ, G γ * ∑ s ∈ γ.toFinset.powerset,
        H (γ.window (s : Set _), γ.window ((s : Set _)ᶜ)) ∂ℒπ) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hG0 : G =ᵐ[ℒπ] 0 := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun γ hγ ↦ by
        change G γ ≠ 0 at hγ
        by_contra hnot
        exact hγ (indicator_of_notMem hnot _)) hN₀_zero
    filter_upwards [hG0] with γ hγ
    rw [hγ, Pi.zero_apply, zero_mul]
  rw [hMinlos_R] at hMinlos
  have hinner_meas : Measurable fun ξ₁ : FinitePlatoSpace d ↦
      ∫⁻ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) ∂ℒπ :=
    ((hGm.comp FinitePlatoSpace.measurable_unionLeft).mul hHm).lintegral_prod_right'
  have hae_ξ₁_full : ∀ᵐ ξ₁ ∂ℒπ, ∫⁻ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) ∂ℒπ = 0 :=
    (lintegral_eq_zero_iff hinner_meas).mp hMinlos
  have hae_ξ₁ : ∀ᵐ ξ₁ ∂(ℒπ.restrict (platoSupportedIn d Λ)),
      ∀ᵐ ξ₂ ∂(ℒπ.restrict (platoSupportedIn d Λ)),
        ρΛ.rnDeriv νΛ (DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁)
            (reflectToCone ξ₂.toPlato)) =
          μΛ.rnDeriv πΛ (PlatoSpace.unionLeft ξ₁ ξ₂.toPlato) := by
    filter_upwards [ae_restrict_mem hmSupp, ae_restrict_of_ae hae_ξ₁_full] with ξ₁ hξ₁ hzero
    have hmeas₂ : Measurable fun ξ₂ : FinitePlatoSpace d ↦
        G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) :=
      (hGm.comp (FinitePlatoSpace.measurable_unionLeft.comp
        (measurable_const.prodMk measurable_id))).mul
        (hHm.comp (measurable_const.prodMk measurable_id))
    have hzero₂ : ∀ᵐ ξ₂ ∂ℒπ, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) = 0 :=
      (lintegral_eq_zero_iff hmeas₂).mp hzero
    filter_upwards [ae_restrict_mem hmSupp, ae_restrict_of_ae hzero₂] with ξ₂ hξ₂ hGH
    have hu : ξ₁.unionLeft ξ₂ ∈ platoSupportedIn d Λ := by
      rw [mem_platoSupportedIn, FinitePlatoSpace.pts_unionLeft]
      exact union_subset (mem_platoSupportedIn.mp hξ₁)
        ((sep_subset _ _).trans (mem_platoSupportedIn.mp hξ₂))
    have hu_notN₀ : ξ₁.unionLeft ξ₂ ∉ N₀ := by
      intro hmem
      have hval : G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) = 1 := by
        simp [G, H, hmem, hξ₁, hξ₂]
      rw [hval] at hGH
      exact one_ne_zero hGH
    have hu_notNπ : (ξ₁.unionLeft ξ₂).toPlato ∉ Nπ :=
      fun hmem ↦ hu_notN₀ ⟨hu, hmem⟩
    have hD_eq := not_not.mp hu_notNπ
    have href : reflectToCone (ξ₁.unionLeft ξ₂).toPlato =
        DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁) (reflectToCone ξ₂.toPlato) := by
      rw [DiscreteRadonCone.unionLeft_def, reflectEquiv_apply,
        reflectFiniteEquiv.symm_apply_apply, reflectEquiv_symm_reflectToCone,
        PlatoSpace.toPlato_unionLeft]
    rw [href, PlatoSpace.toPlato_unionLeft] at hD_eq
    exact hD_eq
  have hfm : IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ₀) :=
    (isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_plato μ).mp hmlf
  have hae_plato :=
    platoCorrelationFun_ae_eq_integral μ₀ lam m hvel hfm
      hAC.isLocallyACPi_map_reflectEquiv_symm hΛ
  have hae_corr : ∀ᵐ ξ₁ ∂(ℒπ.restrict (platoSupportedIn d Λ)),
      coneCorrelationFun μ σ (reflectFiniteEquiv ξ₁) = platoCorrelationFun μ₀ σ ξ₁ :=
    ae_restrict_of_ae (coneCorrelationFun_reflectFiniteEquiv_ae_eq μ σ hmlf)
  have hae_res : ∀ᵐ ξ₁ ∂(ℒπ.restrict (platoSupportedIn d Λ)),
      Integrable (fun ξ ↦ (ρΛ.rnDeriv νΛ
          (DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁) ξ)).toReal) νΛ ∧
        coneCorrelationFun μ σ (reflectFiniteEquiv ξ₁) =
          ∫ ξ, (ρΛ.rnDeriv νΛ
              (DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁) ξ)).toReal ∂νΛ := by
    filter_upwards [hae_ξ₁, hae_plato, hae_corr] with ξ₁ hξ₁_ae ⟨hint_π, heq_π⟩ hcorr
    have hae_πΛ : (fun ζ ↦ (ρΛ.rnDeriv νΛ
          (DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁) (reflectToCone ζ))).toReal) =ᵐ[πΛ]
        fun ζ ↦ (μΛ.rnDeriv πΛ (PlatoSpace.unionLeft ξ₁ ζ)).toReal := by
      have hm_lhs : Measurable fun ζ : PlatoSpace d ↦
          ρΛ.rnDeriv νΛ (DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁) (reflectToCone ζ)) :=
        (Measure.measurable_rnDeriv _ _).comp
          (measurable_unionLeft_cone.comp (measurable_const.prodMk measurable_reflectToCone))
      have hm_rhs : Measurable fun ζ : PlatoSpace d ↦ μΛ.rnDeriv πΛ (PlatoSpace.unionLeft ξ₁ ζ) :=
        (Measure.measurable_rnDeriv _ _).comp
          (measurable_unionLeft_plato.comp (measurable_const.prodMk measurable_id))
      let S₁ : Set (PlatoSpace d) := {ζ : PlatoSpace d |
        ρΛ.rnDeriv νΛ (DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁) (reflectToCone ζ)) ≠
          μΛ.rnDeriv πΛ (PlatoSpace.unionLeft ξ₁ ζ)}
      have hm_set : MeasurableSet S₁ := (measurableSet_eq_fun hm_lhs hm_rhs).compl
      have hnull_πΛ : πΛ S₁ = 0 := by
        have h0 : (ℒπ.restrict (platoSupportedIn d Λ)) (FinitePlatoSpace.toPlato ⁻¹' S₁) = 0 :=
          ae_iff.mp hξ₁_ae
        calc πΛ S₁
            = (c • (ℒπ.restrict (platoSupportedIn d Λ)).map FinitePlatoSpace.toPlato) S₁ :=
              congrArg (fun ν : Measure (PlatoSpace d) ↦ ν S₁) hπΛ_eq
          _ = c * (ℒπ.restrict (platoSupportedIn d Λ)) (FinitePlatoSpace.toPlato ⁻¹' S₁) := by
              rw [smul_apply, smul_eq_mul,
                Measure.map_apply FinitePlatoSpace.measurable_toPlato hm_set]
          _ = c * 0 := by rw [h0]
          _ = 0 := mul_zero c
      have hae_enn : (fun ζ ↦ ρΛ.rnDeriv νΛ
            (DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁) (reflectToCone ζ))) =ᵐ[πΛ]
          fun ζ ↦ μΛ.rnDeriv πΛ (PlatoSpace.unionLeft ξ₁ ζ) :=
        ae_iff.mpr hnull_πΛ
      exact hae_enn.mono fun _ h ↦ congrArg ENNReal.toReal h
    have hint_comp : Integrable (fun ζ ↦ (ρΛ.rnDeriv νΛ
        (DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁) (reflectToCone ζ))).toReal) πΛ :=
      hint_π.congr hae_πΛ.symm
    have hνΛ_eq : νΛ = πΛ.map reflectToCone :=
      coneProjectionMeasure_conePoissonMeasure lam m hΛm
    have hmp : MeasurePreserving reflectToCone πΛ νΛ :=
      ⟨measurable_reflectToCone, hνΛ_eq.symm⟩
    let f : DiscreteRadonCone d → ℝ := fun ξ ↦
      (ρΛ.rnDeriv νΛ (DiscreteRadonCone.unionLeft (reflectFiniteEquiv ξ₁) ξ)).toReal
    have hint_νΛ : Integrable f νΛ :=
      (hmp.integrable_comp_emb (measurableEmbedding_reflectToCone d)).mp hint_comp
    refine ⟨hint_νΛ, ?_⟩
    rw [hcorr, heq_π, ← hmp.integral_comp (measurableEmbedding_reflectToCone d) f]
    exact (integral_congr_ae hae_πΛ).symm
  have hres_map : ℒK.restrict (reflectFiniteEquiv '' platoSupportedIn d Λ) =
      (ℒπ.restrict (platoSupportedIn d Λ)).map reflectFiniteEquiv := by
    dsimp only [ℒK, ℒπ]
    rw [lebesguePoissonMeasureK0_def,
      (measurableEmbedding_reflectFiniteEquiv d).restrict_map,
      preimage_image_eq _ reflectFiniteEquiv.injective]
  rw [hres_map]
  exact (measurableEmbedding_reflectFiniteEquiv d).ae_map_iff.mpr hae_res

end CorrelationFunctions

/-! ### 4. Symmetric `n`-point correlation functions (Definition 4.27) -/

section NPointCorrelationFunctions

/-- The `n`-point correlation function `k^{(n)} : (ℝ^d_0 × ℝ^d)^n → ℝ` induced by `k : 𝕂_0 → ℝ`,
defined by `k(∑_{i=1}^n v_i δ_{x_i})` when the `n` spatial positions `x_i` are pairwise distinct
(so the sum lies in `𝕂_0^{(n)}(ℝ^d)`) and `0` otherwise (Definition 4.27). -/
def coneNPointCorrelationFun {d : ℕ} (k : FiniteRadonCone d → ℝ) (n : ℕ)
    (p : Fin n → PhaseSpace d) : ℝ :=
  platoNPointCorrelationFun (k ∘ reflectFiniteEquiv) n p

/-- Defining equation for `coneNPointCorrelationFun`. -/
theorem coneNPointCorrelationFun_def {d : ℕ} (k : FiniteRadonCone d → ℝ) (n : ℕ)
    (p : Fin n → PhaseSpace d) :
    coneNPointCorrelationFun k n p = platoNPointCorrelationFun (k ∘ reflectFiniteEquiv) n p :=
  (rfl)

/-- On any pinpointed `n`-tuple, `coneNPointCorrelationFun k n p` evaluates to
`k (ℛ(tupleToFinitePlato n ⟨p, hp⟩))`. -/
@[simp]
theorem coneNPointCorrelationFun_of_injective {d : ℕ} (k : FiniteRadonCone d → ℝ) {n : ℕ}
    {p : Fin n → PhaseSpace d} (hp : Injective (fun i ↦ (p i).2)) :
    coneNPointCorrelationFun k n p = k (reflectFiniteEquiv (tupleToFinitePlato n ⟨p, hp⟩)) :=
  platoNPointCorrelationFun_of_injective (k ∘ reflectFiniteEquiv) hp

/-- `coneNPointCorrelationFun k n p` vanishes whenever the spatial positions fail to be
pairwise distinct. -/
theorem coneNPointCorrelationFun_eq_zero_of_not_injective {d : ℕ}
    (k : FiniteRadonCone d → ℝ) {n : ℕ} {p : Fin n → PhaseSpace d}
    (hp : ¬ Injective (fun i ↦ (p i).2)) :
    coneNPointCorrelationFun k n p = 0 :=
  platoNPointCorrelationFun_eq_zero_of_not_injective (k ∘ reflectFiniteEquiv) hp

/-- `coneNPointCorrelationFun k n` is symmetric under coordinate permutations
`Equiv.Perm (Fin n)`. -/
theorem coneNPointCorrelationFun_comp_perm {d : ℕ} (k : FiniteRadonCone d → ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (p : Fin n → PhaseSpace d) :
    coneNPointCorrelationFun k n (p ∘ σ) = coneNPointCorrelationFun k n p :=
  platoNPointCorrelationFun_comp_perm (k ∘ reflectFiniteEquiv) σ p

/-- If `k : 𝕂_0(ℝ^d) → ℝ` is Borel measurable, then `coneNPointCorrelationFun k n` is Borel
measurable on `(ℝ^d_0 × ℝ^d)^n`. -/
@[fun_prop]
theorem measurable_coneNPointCorrelationFun {d : ℕ} {k : FiniteRadonCone d → ℝ}
    (hk : Measurable k) (n : ℕ) :
    Measurable (coneNPointCorrelationFun k n) :=
  measurable_platoNPointCorrelationFun (hk.comp measurable_reflectFiniteEquiv) n

/-- At `n = 0`, `coneNPointCorrelationFun k 0 p` evaluates to `k 0`. -/
@[simp]
theorem coneNPointCorrelationFun_zero {d : ℕ} (k : FiniteRadonCone d → ℝ)
    (p : Fin 0 → PhaseSpace d) :
    coneNPointCorrelationFun k 0 p = k 0 := by
  rw [coneNPointCorrelationFun_def, platoNPointCorrelationFun_zero, Function.comp_apply,
    FiniteRadonCone.reflectFiniteEquiv_empty]

/-- The reflected finite measure `ℛ(tupleToFinitePlato n ⟨p, hp⟩)` belongs to
`𝕂_0^{(n)}(ℝ^d)`. -/
theorem mem_coneNPoint_tuple {d n : ℕ} {p : Fin n → PhaseSpace d}
    (hp : Injective (fun i ↦ (p i).2)) :
    reflectFiniteEquiv (tupleToFinitePlato n ⟨p, hp⟩) ∈ coneNPoint d n := by
  rw [mem_coneNPoint, card_reflectFiniteEquiv, card_tupleToFinitePlato]

/-- Spatial support of `ℛ(tupleToFinitePlato n ⟨p, hp⟩)` equals `{x_1, ..., x_n}`. -/
theorem support_reflectFiniteEquiv_tupleToFinitePlato {d n : ℕ} {p : Fin n → PhaseSpace d}
    (hp : Injective (fun i ↦ (p i).2)) :
    (reflectFiniteEquiv (tupleToFinitePlato n ⟨p, hp⟩)).support =
      range (fun i ↦ (p i).2) := by
  rw [support_reflectFiniteEquiv, PlatoSpace.spatialSupport_def, ← FinitePlatoSpace.pts_def,
    pts_tupleToFinitePlato, ← range_comp]
  rfl

/-- At each coordinate `i : Fin n`, `ℛ(tupleToFinitePlato n ⟨p, hp⟩)` has velocity `(p i).1` at
position `(p i).2`. -/
theorem velAt_reflectFiniteEquiv_tupleToFinitePlato {d n : ℕ} {p : Fin n → PhaseSpace d}
    (hp : Injective (fun i ↦ (p i).2)) (i : Fin n) :
    (reflectFiniteEquiv (tupleToFinitePlato n ⟨p, hp⟩)).velAt (p i).2 = (p i).1.val := by
  rw [velAt_reflectFiniteEquiv]
  exact PlatoSpace.velAt_eq_of_mem
    (by rw [← FinitePlatoSpace.pts_def, pts_tupleToFinitePlato]; exact mem_range_self i)

/-- Linear test pairing confirms `ℛ(tupleToFinitePlato n ⟨p, hp⟩) = ∑_{i=1}^n v_i δ_{x_i}`. -/
theorem pairTest_reflectFiniteEquiv_tupleToFinitePlato {d n : ℕ} {p : Fin n → PhaseSpace d}
    (hp : Injective (fun i ↦ (p i).2)) (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    (reflectFiniteEquiv (tupleToFinitePlato n ⟨p, hp⟩)).toCone.pairTest h φ =
      ∑ i : Fin n, φ (p i).2 * inner ℝ h (p i).1.val := by
  let u : PinpointedTuple d n := ⟨p, hp⟩
  let γ := tupleToFinitePlato n u
  rw [toCone_reflectFiniteEquiv, DiscreteRadonCone.pairTest_reflectToCone]
  have hpts : γ.toPlato.pts = range u.1 := by
    rw [← FinitePlatoSpace.pts_def, pts_tupleToFinitePlato]
  let e : Fin n ≃ γ.toPlato.pts :=
    (Equiv.ofInjective u.1 u.injective).trans
      { toFun := fun q ↦ ⟨q.1, hpts.symm ▸ q.2⟩
        invFun := fun q ↦ ⟨q.1, hpts ▸ q.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← e.tsum_eq, tsum_fintype]
  rfl

private lemma measurableSet_injective_snd_pi_local (d n : ℕ) :
    MeasurableSet {p : Fin n → PhaseSpace d | Injective (fun i ↦ (p i).2)} := by
  rw [show {p : Fin n → PhaseSpace d | Injective (fun i ↦ (p i).2)} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {p : Fin n → PhaseSpace d | (p i).2 ≠ (p j).2} by
    ext p; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij e ↦ hij (h e), fun h i j e ↦ by_contra fun hij ↦ h i j hij e⟩]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (isOpen_ne_fun (continuous_snd.comp (continuous_apply i))
      (continuous_snd.comp (continuous_apply j))).measurableSet

/-- Almost-everywhere equality under `ℒ_{λ ⊗ m}` on `𝕂_0(ℝ^d)` transfers to `(λ ⊗ m)^⊗n`-a.e.
equality of the induced `n`-point correlation functions. -/
theorem ae_eq_coneNPointCorrelationFun_of_ae_eq {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m]
    {k₁ k₂ : FiniteRadonCone d → ℝ}
    (hk : k₁ =ᵐ[lebesguePoissonMeasureK0 (intensityMeasure lam m)] k₂) (n : ℕ) :
    coneNPointCorrelationFun k₁ n
      =ᵐ[Measure.pi fun _ : Fin n ↦ intensityMeasure lam m]
        coneNPointCorrelationFun k₂ n := by
  let σ := intensityMeasure lam m
  let μπ := Measure.pi fun _ : Fin n ↦ σ
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hk)
  let T : Set (PinpointedTuple d n) :=
    tupleToFinitePlato n ⁻¹' (reflectFiniteEquiv ⁻¹' N)
  have hT_meas : MeasurableSet T :=
    (measurable_reflectFiniteEquiv.comp
      (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable) hN_meas
  have hπN : lebesguePoissonMeasurePi0 σ (reflectFiniteEquiv ⁻¹' N) = 0 := by
    rwa [← lebesguePoissonMeasureK0_apply σ hN_meas]
  have hsum_zero : ∑' k : ℕ, ((k.factorial : ℝ≥0∞)⁻¹) *
      (((Measure.pi fun _ : Fin k ↦ σ).comap Subtype.val).map (tupleToFinitePlato k))
        (reflectFiniteEquiv ⁻¹' N) = 0 := by
    have hpre_meas := measurable_reflectFiniteEquiv hN_meas
    simpa only [lebesguePoissonMeasurePi0_def, Measure.sum_apply _ hpre_meas, smul_apply,
      smul_eq_mul] using hπN
  have hterm_zero : ((n.factorial : ℝ≥0∞)⁻¹) *
      ((μπ.comap Subtype.val).map (tupleToFinitePlato n)) (reflectFiniteEquiv ⁻¹' N) = 0 :=
    tsum_eq_zero_iff.mp hsum_zero n
  have hfac_ne : ((n.factorial : ℝ≥0∞)⁻¹) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n.factorial)
  have hcomap_zero : (μπ.comap Subtype.val) T = 0 := by
    have hmap_zero := (mul_eq_zero.mp hterm_zero).resolve_left hfac_ne
    rwa [Measure.map_apply (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable
      (measurable_reflectFiniteEquiv hN_meas)] at hmap_zero
  have he : MeasurableEmbedding (Subtype.val : PinpointedTuple d n → Fin n → PhaseSpace d) :=
    MeasurableEmbedding.subtype_coe (measurableSet_injective_snd_pi_local d n)
  have hB_zero : μπ (Subtype.val '' T) = 0 := by
    rwa [Measure.comap_apply _ Subtype.val_injective he.measurableSet_image' _ hT_meas]
      at hcomap_zero
  have hnoninj_zero : μπ {p : Fin n → PhaseSpace d | ¬ Injective (fun i ↦ (p i).2)} = 0 :=
    measure_pi_not_injective_snd_eq_zero lam m n
  refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_)
    (measure_union_null hB_zero hnoninj_zero))
  change coneNPointCorrelationFun k₁ n p ≠ coneNPointCorrelationFun k₂ n p at hp
  by_cases hinj : Injective (fun i ↦ (p i).2)
  · left
    refine ⟨⟨p, hinj⟩, ?_, rfl⟩
    by_contra hpT
    have hnotN : reflectFiniteEquiv (tupleToFinitePlato n ⟨p, hinj⟩) ∉ N := hpT
    have heq_k : k₁ (reflectFiniteEquiv (tupleToFinitePlato n ⟨p, hinj⟩)) =
        k₂ (reflectFiniteEquiv (tupleToFinitePlato n ⟨p, hinj⟩)) :=
      by_contra fun hne ↦ hnotN (hN_sub hne)
    exact hp (by rw [coneNPointCorrelationFun_of_injective _ hinj,
      coneNPointCorrelationFun_of_injective _ hinj, heq_k])
  · exact Or.inr hinj

/-- For mark-locally finite `ρ_μ`, the `n`-point correlation function of `k_μ` agrees
`(λ ⊗ m)^⊗n`-a.e. with the `n`-point correlation function of `k_{μ.map ℛ⁻¹}`. -/
theorem coneNPointCorrelationFun_coneCorrelationFun_ae_eq_plato {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hmlf : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ)) (n : ℕ) :
    coneNPointCorrelationFun (coneCorrelationFun μ (intensityMeasure lam m)) n
      =ᵐ[Measure.pi fun _ : Fin n ↦ intensityMeasure lam m]
        platoNPointCorrelationFun
          (platoCorrelationFun (μ.map reflectEquiv.symm) (intensityMeasure lam m)) n := by
  have hae := ae_eq_coneNPointCorrelationFun_of_ae_eq lam m
    (coneCorrelationFun_ae_eq_platoCorrelationFun_comp μ (intensityMeasure lam m) hmlf) n
  have heq : coneNPointCorrelationFun
      (fun η ↦ platoCorrelationFun (μ.map reflectEquiv.symm) (intensityMeasure lam m)
        (reflectFiniteEquiv.symm η)) n =
      platoNPointCorrelationFun
        (platoCorrelationFun (μ.map reflectEquiv.symm) (intensityMeasure lam m)) n := by
    ext p
    simp [coneNPointCorrelationFun_def, Function.comp_def]
  exact heq ▸ hae

/-- The `n`-point correlation function of `conePoissonMeasure lam m` equals `1` `(λ ⊗ m)^⊗n`-almost
everywhere. -/
theorem coneNPointCorrelationFun_conePoissonMeasure_ae_eq_one {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) (n : ℕ) :
    coneNPointCorrelationFun
        (coneCorrelationFun (conePoissonMeasure lam m) (intensityMeasure lam m)) n
      =ᵐ[Measure.pi fun _ : Fin n ↦ intensityMeasure lam m] 1 := by
  have hae₁ := ae_eq_coneNPointCorrelationFun_of_ae_eq lam m
    (coneCorrelationFun_conePoissonMeasure_ae_eq_one lam m hvel) n
  have hae₂ : coneNPointCorrelationFun (fun _ : FiniteRadonCone d ↦ (1 : ℝ)) n
      =ᵐ[Measure.pi fun _ : Fin n ↦ intensityMeasure lam m] 1 := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) (measure_pi_not_injective_snd_eq_zero lam m n)
    change ¬ Injective (fun i ↦ (p i).2)
    by_contra hinj
    exact hp (coneNPointCorrelationFun_of_injective _ hinj)
  exact hae₁.trans hae₂

end NPointCorrelationFunctions

/-! ### 5. Position correlation functions (Definition 4.28 & Remark 4.29) -/

section PositionCorrelationFunctions

/-- The `n`-point position correlation function `ϰ_{k, h}^{(n)} : (ℝ^d)^n → ℝ` induced by `k`,
defined as `∫_{(ℝ^d_0)^n} (∏_{i=1}^n ⟨h, v_i⟩) k^{(n)}(v_1, x_1, ..., v_n, x_n) λ^⊗n(dv)`
(Definition 4.28). -/
def conePositionCorrelationFun {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (k : FiniteRadonCone d → ℝ) (h : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ v : Fin n → PuncturedEuclidean d,
    (∏ i : Fin n, inner ℝ h (v i).val) * coneNPointCorrelationFun k n (fun i ↦ (v i, x i))
    ∂(Measure.pi fun _ : Fin n ↦ lam)

/-- Defining equation for `conePositionCorrelationFun`. -/
theorem conePositionCorrelationFun_def {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (k : FiniteRadonCone d → ℝ) (h : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    conePositionCorrelationFun lam k h n x =
      ∫ v : Fin n → PuncturedEuclidean d,
        (∏ i : Fin n, inner ℝ h (v i).val) * coneNPointCorrelationFun k n (fun i ↦ (v i, x i))
        ∂(Measure.pi fun _ : Fin n ↦ lam) :=
  (rfl)

/-- If `k : 𝕂_0(ℝ^d) → ℝ` is measurable and `lam` is σ-finite, then `conePositionCorrelationFun`
is Borel measurable on `(ℝ^d)^n`. -/
@[fun_prop]
theorem measurable_conePositionCorrelationFun {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) [SigmaFinite lam]
    {k : FiniteRadonCone d → ℝ} (hk : Measurable k) (h : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Measurable (conePositionCorrelationFun lam k h n) := by
  let V := Fin n → PuncturedEuclidean d
  let X := Fin n → EuclideanSpace ℝ (Fin d)
  let f : V → X → ℝ := fun v x ↦
    (∏ i : Fin n, inner ℝ h (v i).val) * coneNPointCorrelationFun k n (fun i ↦ (v i, x i))
  have hm_prod : Measurable (uncurry f) := by
    have hm₁ : Measurable fun z : V × X ↦ ∏ i : Fin n, inner ℝ h (z.1 i).val :=
      Finset.measurable_prod _ fun i _ ↦
        (continuous_const.inner
          (PuncturedEuclidean.continuous_val.comp
            ((continuous_apply i).comp continuous_fst))).measurable
    have hm₂ : Measurable fun z : V × X ↦ fun i : Fin n ↦ (z.1 i, z.2 i) :=
      Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
    exact hm₁.mul ((measurable_coneNPointCorrelationFun hk n).comp hm₂)
  exact (hm_prod.stronglyMeasurable.integral_prod_left).measurable

/-- `conePositionCorrelationFun lam k h n` is symmetric under coordinate permutations
`Equiv.Perm (Fin n)`. -/
theorem conePositionCorrelationFun_comp_perm {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) [SigmaFinite lam]
    (k : FiniteRadonCone d → ℝ) (h : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    conePositionCorrelationFun lam k h n (x ∘ σ) = conePositionCorrelationFun lam k h n x := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ PuncturedEuclidean d) σ
  have hmp : MeasurePreserving e.symm
      (Measure.pi fun _ : Fin n ↦ lam) (Measure.pi fun _ : Fin n ↦ lam) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n ↦ lam) σ).symm
  let f : (Fin n → PuncturedEuclidean d) → ℝ := fun v ↦
    (∏ i : Fin n, inner ℝ h (v i).val) * coneNPointCorrelationFun k n (fun i ↦ (v i, (x ∘ σ) i))
  have hcomp : (fun v ↦ f (e.symm v)) = fun v ↦
      (∏ i : Fin n, inner ℝ h (v i).val) * coneNPointCorrelationFun k n (fun i ↦ (v i, x i)) := by
    ext v
    have he_symm : ∀ i, e.symm v i = v (σ i) := fun i ↦ Equiv.piCongrLeft_symm_apply _ σ v i
    simp only [f, he_symm, Function.comp_apply]
    rw [Fintype.prod_equiv σ _ (fun i ↦ inner ℝ h (v i).val) (fun _ ↦ rfl),
      show (fun i ↦ (v (σ i), x (σ i))) = (fun i ↦ (v i, x i)) ∘ σ from rfl,
      coneNPointCorrelationFun_comp_perm]
  change ∫ w, f w ∂(Measure.pi fun _ : Fin n ↦ lam) = _
  rw [← hmp.integral_comp' f, hcomp, conePositionCorrelationFun_def]

/-- At `n = 0`, `conePositionCorrelationFun lam k h 0 x` evaluates to `k 0`. -/
@[simp]
theorem conePositionCorrelationFun_zero {d : ℕ} (lam : Measure (PuncturedEuclidean d))
    (k : FiniteRadonCone d → ℝ) (h : EuclideanSpace ℝ (Fin d))
    (x : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    conePositionCorrelationFun lam k h 0 x = k 0 := by
  rw [conePositionCorrelationFun_def, Measure.pi_of_empty]
  simp

/-- `conePositionCorrelationFun lam k h n x` vanishes whenever the positions `x_1, ..., x_n` are
not pairwise distinct. -/
theorem conePositionCorrelationFun_eq_zero_of_not_injective {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (k : FiniteRadonCone d → ℝ)
    (h : EuclideanSpace ℝ (Fin d)) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ¬ Injective x) :
    conePositionCorrelationFun lam k h n x = 0 := by
  have h0 (v : Fin n → PuncturedEuclidean d) :
      coneNPointCorrelationFun k n (fun i ↦ (v i, x i)) = 0 :=
    coneNPointCorrelationFun_eq_zero_of_not_injective k hx
  simp only [conePositionCorrelationFun_def, h0, mul_zero, integral_zero]

/-- **Remark 4.29**: integrating a spatial observable `φ(x_1, ..., x_n) ∏_{i=1}^n ⟨h, v_i⟩`
against `k^{(n)} (λ ⊗ m)^⊗n` reduces to integrating `φ` against `ϰ_{k, h}^{(n)} m^⊗n`. -/
theorem integral_mul_conePositionCorrelationFun_eq {d n : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] {k : FiniteRadonCone d → ℝ} (hk : Measurable k)
    {φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (hφ : Measurable φ)
    (h : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun p : Fin n → PhaseSpace d ↦
      φ (fun i ↦ (p i).2) * (∏ i : Fin n, inner ℝ h (p i).1.val) *
        coneNPointCorrelationFun k n p)
      (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m)) :
    ∫ p : Fin n → PhaseSpace d,
        φ (fun i ↦ (p i).2) * (∏ i : Fin n, inner ℝ h (p i).1.val) *
          coneNPointCorrelationFun k n p
        ∂(Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) =
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        φ x * conePositionCorrelationFun lam k h n x
        ∂(Measure.pi fun _ : Fin n ↦ m) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow
    (PuncturedEuclidean d) (EuclideanSpace ℝ (Fin d)) (Fin n)
  let μV := Measure.pi fun _ : Fin n ↦ lam
  let μX := Measure.pi fun _ : Fin n ↦ m
  have hpi : (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) =
      Measure.pi fun _ : Fin n ↦ lam.prod m := by
    simp_rw [intensityMeasure_def]
  have hmp : MeasurePreserving e.symm (μV.prod μX)
      (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) := by
    rw [hpi]
    exact (measurePreserving_arrowProdEquivProdArrow (PuncturedEuclidean d)
      (EuclideanSpace ℝ (Fin d)) (Fin n) (fun _ ↦ lam) (fun _ ↦ m)).symm
  let F : (Fin n → PhaseSpace d) → ℝ := fun p ↦
    φ (fun i ↦ (p i).2) * (∏ i : Fin n, inner ℝ h (p i).1.val) *
      coneNPointCorrelationFun k n p
  have hF_meas : Measurable F := by
    have hmφ : Measurable fun p : Fin n → PhaseSpace d ↦ φ (fun i ↦ (p i).2) :=
      hφ.comp (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
    have hm_prod : Measurable fun p : Fin n → PhaseSpace d ↦
        ∏ i : Fin n, inner ℝ h (p i).1.val :=
      Finset.measurable_prod _ fun i _ ↦
        (continuous_const.inner (PuncturedEuclidean.continuous_val.comp
          (continuous_fst.comp (continuous_apply i)))).measurable
    exact (hmφ.mul hm_prod).mul (measurable_coneNPointCorrelationFun hk n)
  have hF_int : Integrable (F ∘ e.symm) (μV.prod μX) :=
    (hmp.integrable_comp hF_meas.aestronglyMeasurable).mpr hint
  rw [← hmp.integral_comp' F]
  change ∫ z, (F ∘ e.symm) z ∂(μV.prod μX) = _
  rw [integral_prod_symm (F ∘ e.symm) hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have he_symm : ∀ v : Fin n → PuncturedEuclidean d,
      e.symm (v, x) = fun i ↦ (v i, x i) := fun _ ↦ rfl
  simp only [Function.comp_apply, F, he_symm, mul_assoc]
  rw [integral_const_mul, conePositionCorrelationFun_def]

/-- For `k ≡ 1` and pairwise distinct positions `x_1, ..., x_n`, the position correlation
integrand is `λ^⊗n`-integrable whenever `v ↦ ⟨h, v⟩` is `λ`-integrable, and the position
correlation function factorizes as `(∫ v, ⟨h, v⟩ λ(dv))^n`. -/
theorem conePositionCorrelationFun_const_one {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) [SigmaFinite lam]
    (h : EuclideanSpace ℝ (Fin d)) {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun v : PuncturedEuclidean d ↦ inner ℝ h v.val) lam)
    (hx : Injective x) :
    Integrable (fun v : Fin n → PuncturedEuclidean d ↦
        (∏ i : Fin n, inner ℝ h (v i).val) *
          coneNPointCorrelationFun (fun _ ↦ (1 : ℝ)) n (fun i ↦ (v i, x i)))
        (Measure.pi fun _ : Fin n ↦ lam) ∧
      conePositionCorrelationFun lam (fun _ ↦ (1 : ℝ)) h n x =
        (∫ v : PuncturedEuclidean d, inner ℝ h v.val ∂lam) ^ n := by
  have hfn : (fun v : Fin n → PuncturedEuclidean d ↦
      (∏ i : Fin n, inner ℝ h (v i).val) *
        coneNPointCorrelationFun (fun _ ↦ (1 : ℝ)) n (fun i ↦ (v i, x i))) =
      fun v ↦ ∏ i : Fin n, inner ℝ h (v i).val := by
    ext v
    rw [coneNPointCorrelationFun_of_injective _ hx, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hfn]
    exact Integrable.fintype_prod fun _ : Fin n ↦ hint
  · rw [conePositionCorrelationFun_def, hfn,
      integral_fintype_prod_eq_prod (fun (_ : Fin n) (v : PuncturedEuclidean d) ↦
        inner ℝ h v.val)]
    simp

/-- For the Poisson measure `conePoissonMeasure lam m`, whenever `v ↦ ⟨h, v⟩` is `λ`-integrable,
the position correlation integrand is `λ^⊗n`-integrable and
`ϰ_{μ_λ, h}^{(n)}(x_1, ..., x_n) = (∫ v, ⟨h, v⟩ λ(dv))^n` for `m^⊗n`-almost every `x`. -/
theorem conePositionCorrelationFun_conePoissonMeasure_ae_eq {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (h : EuclideanSpace ℝ (Fin d))
    (hint : Integrable (fun v : PuncturedEuclidean d ↦ inner ℝ h v.val) lam) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ m),
      Integrable (fun v : Fin n → PuncturedEuclidean d ↦
          (∏ i : Fin n, inner ℝ h (v i).val) *
            coneNPointCorrelationFun
              (coneCorrelationFun (conePoissonMeasure lam m) (intensityMeasure lam m)) n
              (fun i ↦ (v i, x i)))
          (Measure.pi fun _ : Fin n ↦ lam) ∧
        conePositionCorrelationFun lam
          (coneCorrelationFun (conePoissonMeasure lam m) (intensityMeasure lam m)) h n x =
          (∫ v : PuncturedEuclidean d, inner ℝ h v.val ∂lam) ^ n := by
  let μV := Measure.pi fun _ : Fin n ↦ lam
  let μX := Measure.pi fun _ : Fin n ↦ m
  let e := MeasurableEquiv.arrowProdEquivProdArrow
    (PuncturedEuclidean d) (EuclideanSpace ℝ (Fin d)) (Fin n)
  have hpi : (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) =
      Measure.pi fun _ : Fin n ↦ lam.prod m := by
    simp_rw [intensityMeasure_def]
  have hmp : MeasurePreserving (e.symm ∘ Prod.swap) (μX.prod μV)
      (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) := by
    rw [hpi]
    exact (measurePreserving_arrowProdEquivProdArrow (PuncturedEuclidean d)
      (EuclideanSpace ℝ (Fin d)) (Fin n) (fun _ ↦ lam) (fun _ ↦ m)).symm.comp
      (Measure.measurePreserving_swap (μ := μX) (ν := μV))
  have hae_prod : ∀ᵐ z ∂(μX.prod μV),
      coneNPointCorrelationFun
        (coneCorrelationFun (conePoissonMeasure lam m) (intensityMeasure lam m)) n
        (fun i ↦ (z.2 i, z.1 i)) = 1 :=
    hmp.quasiMeasurePreserving.ae
      (coneNPointCorrelationFun_conePoissonMeasure_ae_eq_one lam m hvel n)
  have hint_prod : Integrable (fun v : Fin n → PuncturedEuclidean d ↦
      ∏ i : Fin n, inner ℝ h (v i).val) μV :=
    Integrable.fintype_prod fun _ : Fin n ↦ hint
  filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with x hx
  have hae_eq : (fun v : Fin n → PuncturedEuclidean d ↦
      (∏ i : Fin n, inner ℝ h (v i).val) *
        coneNPointCorrelationFun
          (coneCorrelationFun (conePoissonMeasure lam m) (intensityMeasure lam m)) n
          (fun i ↦ (v i, x i))) =ᵐ[μV]
      fun v : Fin n → PuncturedEuclidean d ↦ ∏ i : Fin n, inner ℝ h (v i).val :=
    hx.mono fun v hv ↦ by dsimp only; rw [hv, mul_one]
  refine ⟨hint_prod.congr hae_eq.symm, ?_⟩
  rw [conePositionCorrelationFun_def, integral_congr_ae hae_eq,
    integral_fintype_prod_eq_prod (fun (_ : Fin n) (v : PuncturedEuclidean d) ↦
      inner ℝ h v.val)]
  simp

end PositionCorrelationFunctions

/-! ### 6. Non-vacuity instantiation on singular Maxwellian Poisson measure -/

section SingularMaxwellianNonVacuity

local instance instIsLocallyFiniteMeasureSingularMaxwellian (d : ℕ) :
    IsLocallyFiniteMeasure (singularMaxwellianMeasure d) := by
  rw [singularMaxwellianMeasure_def]
  infer_instance

local instance instNullSingletonClassSingularMaxwellian (d : ℕ) :
    NullSingletonClass (singularMaxwellianMeasure d) := by
  rw [singularMaxwellianMeasure_def]
  infer_instance

private def negPunctured {d : ℕ} (v : PuncturedEuclidean d) : PuncturedEuclidean d :=
  ⟨-v.val, neg_ne_zero.mpr v.ne_zero⟩

private lemma continuous_negPunctured (d : ℕ) : Continuous (negPunctured (d := d)) :=
  PuncturedEuclidean.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    PuncturedEuclidean.continuous_val.neg

private lemma map_negPunctured_puncturedVolume (d : ℕ) :
    (puncturedVolume d).map negPunctured = puncturedVolume d := by
  let f : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.neg ℝ
  ext s hs
  rw [Measure.map_apply (continuous_negPunctured d).measurable hs,
    puncturedVolume_apply ((continuous_negPunctured d).measurable hs),
    puncturedVolume_apply hs]
  have himg : PuncturedEuclidean.val '' (negPunctured ⁻¹' s) =
      f ⁻¹' (PuncturedEuclidean.val '' s) := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨negPunctured v, hv, rfl⟩
    · rintro ⟨v, hv, hfv⟩
      refine ⟨negPunctured v, ?_, ?_⟩
      · have hinv : negPunctured (negPunctured v) = v :=
          PuncturedEuclidean.ext (neg_neg v.val)
        rwa [hinv]
      · have : v.val = -x := by simpa [f] using hfv
        simp [negPunctured, this]
  have hdet : LinearMap.det ((f.symm : EuclideanSpace ℝ (Fin d) ≃L[ℝ]
      EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d)) = (-1 : ℝ) ^ d := by
    have hlin : ((f.symm : EuclideanSpace ℝ (Fin d) ≃L[ℝ]
        EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d)) = (-1 : ℝ) • LinearMap.id := by
      ext x i
      simp [f]
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
  rw [himg, Measure.addHaar_preimage_continuousLinearEquiv volume f, hdet, abs_pow, abs_neg,
    abs_one, one_pow, ENNReal.ofReal_one, one_mul]

private lemma map_negPunctured_singularMaxwellianMeasure (d : ℕ) :
    (singularMaxwellianMeasure d).map negPunctured = singularMaxwellianMeasure d := by
  ext s hs
  rw [Measure.map_apply (continuous_negPunctured d).measurable hs,
    singularMaxwellianMeasure_def, singularVelocityMeasure_def,
    withDensity_apply _ ((continuous_negPunctured d).measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator ((continuous_negPunctured d).measurable hs)]
  have hind : (negPunctured ⁻¹' s).indicator (singularVelocityDensity d d 2) =
      fun v ↦ s.indicator (singularVelocityDensity d d 2) (negPunctured v) := by
    ext v
    by_cases hv : negPunctured v ∈ s
    · rw [indicator_of_mem (show v ∈ negPunctured ⁻¹' s from hv), indicator_of_mem hv,
        singularVelocityDensity_apply, singularVelocityDensity_apply]
      dsimp only [negPunctured]
      rw [norm_neg]
    · rw [indicator_of_notMem (show v ∉ negPunctured ⁻¹' s from hv), indicator_of_notMem hv]
  rw [hind, ← lintegral_map (measurable_singularVelocityDensity d d 2 |>.indicator hs)
      (continuous_negPunctured d).measurable, map_negPunctured_puncturedVolume]

/-- For `d > 0` and every `h ∈ ℝ^d`, the linear velocity pairing `v ↦ ⟨h, v⟩` is integrable
with respect to `singularMaxwellianMeasure d`. -/
theorem integrable_inner_singularMaxwellianMeasure {d : ℕ} (hd : 0 < d)
    (h : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v : PuncturedEuclidean d ↦ inner ℝ h v.val)
      (singularMaxwellianMeasure d) := by
  have hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖)
      (singularMaxwellianMeasure d) := by
    rw [singularMaxwellianMeasure_def]
    exact integrable_norm_singularVelocityMeasure hd (lt_add_one (d : ℝ)) (by norm_num)
  have hcont : Continuous fun v : PuncturedEuclidean d ↦ inner ℝ h v.val :=
    continuous_const.inner PuncturedEuclidean.continuous_val
  refine (hvel.const_mul ‖h‖).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm h v.val

/-- By reflection symmetry `v ↦ -v`, the singular Maxwellian velocity measure has zero mean
velocity: `∫_{ℝ^d_0} ⟨h, v⟩ λ_{d, 2}(dv) = 0`. -/
theorem integral_inner_singularMaxwellianMeasure (d : ℕ) (h : EuclideanSpace ℝ (Fin d)) :
    ∫ v : PuncturedEuclidean d, inner ℝ h v.val ∂singularMaxwellianMeasure d = 0 := by
  have hcont : Continuous fun v : PuncturedEuclidean d ↦ inner ℝ h v.val :=
    continuous_const.inner PuncturedEuclidean.continuous_val
  have hsymm : ∫ v : PuncturedEuclidean d, inner ℝ h v.val ∂singularMaxwellianMeasure d =
      -(∫ v : PuncturedEuclidean d, inner ℝ h v.val ∂singularMaxwellianMeasure d) := by
    calc ∫ v : PuncturedEuclidean d, inner ℝ h v.val ∂singularMaxwellianMeasure d
        = ∫ v : PuncturedEuclidean d, inner ℝ h v.val
            ∂((singularMaxwellianMeasure d).map negPunctured) := by
          rw [map_negPunctured_singularMaxwellianMeasure]
      _ = ∫ v : PuncturedEuclidean d, inner ℝ h (negPunctured v).val
            ∂singularMaxwellianMeasure d :=
          integral_map (continuous_negPunctured d).measurable.aemeasurable
            hcont.aestronglyMeasurable
      _ = ∫ v : PuncturedEuclidean d, -(inner ℝ h v.val) ∂singularMaxwellianMeasure d := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          simp [negPunctured, inner_neg_right]
      _ = -(∫ v : PuncturedEuclidean d, inner ℝ h v.val ∂singularMaxwellianMeasure d) :=
          integral_neg _
  linarith

/-- **Non-vacuity of Theorem 4.26**: for every `d > 0`, the Poisson measure
`μ = conePoissonMeasure (singularMaxwellianMeasure d) volume` is a probability measure that is
mark-locally absolutely continuous with respect to itself, has mark-locally finite correlation
measure `ρ_μ ∈ ℳ_mlf(𝕂_0)`, satisfies `⟨h, ·⟩ ∈ L¹(λ_{d,2})` for every `h ∈ ℝ^d`, yet fails
both `HasFiniteLocalMomentsK μ` and local finiteness `ρ_μ ∈ ℳ_lf(𝕂_0)`. -/
theorem singularMaxwellian_theorem4_26_nonvacuous {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (conePoissonMeasure (singularMaxwellianMeasure d) volume) ∧
      IsMarkLocallyACK (conePoissonMeasure (singularMaxwellianMeasure d) volume)
        (singularMaxwellianMeasure d) volume ∧
      IsMarkLocallyFiniteMeasureK0
        (coneCorrelationMeasure (conePoissonMeasure (singularMaxwellianMeasure d) volume)) ∧
      (∀ h : EuclideanSpace ℝ (Fin d),
        Integrable (fun v : PuncturedEuclidean d ↦ inner ℝ h v.val)
          (singularMaxwellianMeasure d)) ∧
      ¬ HasFiniteLocalMomentsK (conePoissonMeasure (singularMaxwellianMeasure d) volume) ∧
      ¬ IsLocallyFiniteMeasureK0
        (coneCorrelationMeasure (conePoissonMeasure (singularMaxwellianMeasure d) volume)) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖)
      (singularMaxwellianMeasure d) := by
    rw [singularMaxwellianMeasure_def]
    exact integrable_norm_singularVelocityMeasure hd (lt_add_one (d : ℝ)) (by norm_num)
  have hprob : IsProbabilityMeasure (conePoissonMeasure (singularMaxwellianMeasure d) volume) :=
    isProbabilityMeasure_conePoissonMeasure (singularMaxwellianMeasure d) volume hvel
  have hnot_lf : ¬ IsLocallyFiniteMeasureK0
      (coneCorrelationMeasure (conePoissonMeasure (singularMaxwellianMeasure d) volume)) := by
    rw [coneCorrelationMeasure_conePoissonMeasure (singularMaxwellianMeasure d) volume hvel]
    exact errata_example4_14_lebesguePoissonMeasureK0_not_locallyFinite hd
  refine ⟨hprob, isMarkLocallyACK_conePoissonMeasure (singularMaxwellianMeasure d) volume, ?_,
    fun h ↦ integrable_inner_singularMaxwellianMeasure hd h, fun hmom ↦ ?_, hnot_lf⟩
  · rw [coneCorrelationMeasure_conePoissonMeasure (singularMaxwellianMeasure d) volume hvel]
    exact isMarkLocallyFiniteMeasureK0_lebesguePoissonMeasureK0 _
  · exact hnot_lf ((isLocallyFiniteMeasureK0_coneCorrelationMeasure_iff _).mpr hmom)

/-- For `d > 0`, `h ∈ ℝ^d`, and `n ∈ ℕ`, the `n`-point position correlation function of the
singular Maxwellian Poisson measure `conePoissonMeasure (singularMaxwellianMeasure d) volume`
equals `1` at `n = 0` and `0` for `n ≥ 1`, `volume^⊗n`-almost everywhere. -/
theorem conePositionCorrelationFun_singularMaxwellian_ae_eq {d : ℕ} (hd : 0 < d)
    (h : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      Integrable (fun v : Fin n → PuncturedEuclidean d ↦
          (∏ i : Fin n, inner ℝ h (v i).val) *
            coneNPointCorrelationFun
              (coneCorrelationFun
                (conePoissonMeasure (singularMaxwellianMeasure d) volume)
                (intensityMeasure (singularMaxwellianMeasure d) volume))
              n (fun i ↦ (v i, x i)))
          (Measure.pi fun _ : Fin n ↦ singularMaxwellianMeasure d) ∧
        conePositionCorrelationFun (singularMaxwellianMeasure d)
          (coneCorrelationFun
            (conePoissonMeasure (singularMaxwellianMeasure d) volume)
            (intensityMeasure (singularMaxwellianMeasure d) volume))
          h n x = if n = 0 then (1 : ℝ) else 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  have hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖)
      (singularMaxwellianMeasure d) := by
    rw [singularMaxwellianMeasure_def]
    exact integrable_norm_singularVelocityMeasure hd (lt_add_one (d : ℝ)) (by norm_num)
  have hint := integrable_inner_singularMaxwellianMeasure hd h
  have hae := conePositionCorrelationFun_conePoissonMeasure_ae_eq
    (singularMaxwellianMeasure d) volume hvel h hint n
  filter_upwards [hae] with x ⟨hx_int, hx_eq⟩
  refine ⟨hx_int, ?_⟩
  rw [hx_eq, integral_inner_singularMaxwellianMeasure d h]
  rcases n with _ | n <;> simp

end SingularMaxwellianNonVacuity

end Papers.arxiv_2212_11902
