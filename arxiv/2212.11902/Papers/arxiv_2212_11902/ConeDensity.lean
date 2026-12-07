module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v3),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2212_11902.ConeKTransform
public import Papers.arxiv_2212_11902.PoissonMeasures
public import Papers.arxiv_2212_11902.SingularVelocity

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Lebesgue–Poisson Measure, Modified Measure `ρ̃`, and `L¹` Density on `𝕂_0(ℝ^d)`

This module formalizes the Lebesgue–Poisson measure `ℒ_σ` on the finite discrete Radon cone
`𝕂_0(ℝ^d)`, the modified measure `ρ̃(dη) = f(η) ρ(dη)` with inverse velocity norm density
`f(η) = ∏_{x ∈ τ(η)} ‖v_x‖⁻¹`, and the `L¹` density theorems of Sections 4.1–4.2 of
*Classical gases with singular densities* (`arXiv:2212.11902v3`), proved under standard Lean
axioms.

## Main declarations

- **Lebesgue–Poisson measure `ℒ_σ` on `𝕂_0(ℝ^d)` and Example 4.14**:
  `lebesguePoissonMeasureK0`, `lebesguePoissonMeasureK0_def`,
  `lebesguePoissonMeasureK0_singleton_zero`, `lintegral_lebesguePoissonMeasureK0`,
  `integral_lebesguePoissonMeasureK0`, `isMarkLocallyFiniteMeasureK0_lebesguePoissonMeasureK0`,
  `isLocallyFiniteMeasureK0_lebesguePoissonMeasureK0_of_isFiniteMeasure`,
  `lebesguePoissonMeasureK0_onePoint_eq`, `lebesguePoissonMeasureK0_onePoint_closedBall_eq_top`,
  `errata_example4_14_lebesguePoissonMeasureK0_not_locallyFinite`.
- **Modified measure `ρ̃ = f · ρ` and Lemma 4.21**:
  `tildeConeMeasure`, `tildeConeMeasure_def`, `tildeConeMeasure_absolutelyContinuous`,
  `absolutelyContinuous_tildeConeMeasure`, `lintegral_tildeConeMeasure`,
  `integrable_tildeConeMeasure_iff`, `integral_tildeConeMeasure`,
  `isMarkLocallyFiniteMeasureK0_tildeConeMeasure`.
- **`L¹` inclusions and density (Lemma 4.12, Corollary 4.13, Proposition 4.15)**:
  `integrable_of_isBoundedBoundedSupportK`,
  `integrable_tildeConeMeasure_of_isModifiedBoundedSupportK`,
  `integrable_of_isCompactMarkSupportK`,
  `exists_seq_isBoundedBoundedSupportK_tendsto_L1`, `dense_isBoundedBoundedSupportK_L1`,
  `exists_seq_isModifiedBoundedSupportK_tendsto_L1_tilde`,
  `dense_isModifiedBoundedSupportK_L1_tilde`,
  `exists_seq_isCompactMarkSupportK_tendsto_L1_of_isBoundedBoundedSupportK`,
  `exists_seq_isCompactMarkSupportK_tendsto_L1_tilde_of_isModifiedBoundedSupportK`,
  `exists_seq_isCompactMarkSupportK_tendsto_L1`,
  `exists_seq_isCompactMarkSupportK_tendsto_L1_tilde`,
  `dense_isCompactMarkSupportK_L1`, `dense_isCompactMarkSupportK_L1_tilde`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v3`):
  - Lemma 4.12 (`\label{bsdense}`, lines 1023–1060):
    `exists_seq_isBoundedBoundedSupportK_tendsto_L1`, `dense_isBoundedBoundedSupportK_L1`.
  - Corollary 4.13 (`\label{cordense}`, lines 1062–1089):
    `tildeConeMeasure`, `exists_seq_isModifiedBoundedSupportK_tendsto_L1_tilde`,
    `dense_isModifiedBoundedSupportK_L1_tilde`.
  - Example 4.14 (`\label{exlf}`, lines 1091–1100):
    `lebesguePoissonMeasureK0`, `lintegral_lebesguePoissonMeasureK0`,
    `integral_lebesguePoissonMeasureK0`, `isMarkLocallyFiniteMeasureK0_lebesguePoissonMeasureK0`,
    `isLocallyFiniteMeasureK0_lebesguePoissonMeasureK0_of_isFiniteMeasure`,
    `errata_example4_14_lebesguePoissonMeasureK0_not_locallyFinite`.
  - Proposition 4.15 (`\label{cm_dense}`, lines 1102–1137):
    `exists_seq_isCompactMarkSupportK_tendsto_L1`,
    `exists_seq_isCompactMarkSupportK_tendsto_L1_tilde`,
    `dense_isCompactMarkSupportK_L1`, `dense_isCompactMarkSupportK_L1_tilde`.
  - Lemma 4.21 (lines 1191–1209): `isMarkLocallyFiniteMeasureK0_tildeConeMeasure`.

## Formalization Notes

- **Erratum 3 (Example 4.14, `main.tex` lines 1092–1100)**: The source claims that for any
  locally finite measure `λ` on `ℝ^d_0` and non-atomic locally finite measure `m` on `ℝ^d`, the
  Lebesgue–Poisson measure `ℒ_{λ ⊗ m}` on `𝕂_0(ℝ^d)` is locally finite (`ℳ_lf(𝕂_0)`). In fact,
  local finiteness on `𝕂_0(ℝ^d)` requires finiteness on `𝕂_0^{(1)}(ℝ^d) ∩ 𝕂_0(Λ)` whose mass is
  `λ(ℝ^d_0) m(Λ)`, which equals `∞` whenever `λ(ℝ^d_0) = ∞` and `m(Λ) > 0` (witnessed for the
  paper's singular Maxwellian measure `singularMaxwellianMeasure d` in
  `errata_example4_14_lebesguePoissonMeasureK0_not_locallyFinite`). The sharp statements proved
  here are that `ℒ_{λ ⊗ m}` is always mark-locally finite (`ℳ_mlf(𝕂_0)`,
  `isMarkLocallyFiniteMeasureK0_lebesguePoissonMeasureK0`) and is locally finite whenever `λ` is
  a finite measure on `ℝ^d_0`
  (`isLocallyFiniteMeasureK0_lebesguePoissonMeasureK0_of_isFiniteMeasure`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### 1. Lebesgue–Poisson measure `ℒ_σ` on `𝕂_0(ℝ^d)` and Example 4.14 -/

section LebesguePoissonK0

private lemma measurableSet_injective_snd_local (d n : ℕ) :
    MeasurableSet {u : Fin n → PhaseSpace d | Injective (fun i ↦ (u i).2)} := by
  rw [show {u : Fin n → PhaseSpace d | Injective (fun i ↦ (u i).2)} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {u : Fin n → PhaseSpace d | (u i).2 ≠ (u j).2} by
    ext u; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun hinj i j hij h ↦ hij (hinj h), fun h i j h' ↦ by_contra fun hij ↦ h i j hij h'⟩]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ (isOpen_ne_fun (continuous_snd.comp (continuous_apply i))
      (continuous_snd.comp (continuous_apply j))).measurableSet

private lemma measurableEmbedding_pinpointedTuple_val_local (d n : ℕ) :
    MeasurableEmbedding (Subtype.val : PinpointedTuple d n → Fin n → PhaseSpace d) :=
  MeasurableEmbedding.subtype_coe (measurableSet_injective_snd_local d n)

private lemma comap_pinpointedTuple_zero_univ {d : ℕ} (σ : Measure (PhaseSpace d)) :
    ((Measure.pi fun _ : Fin 0 ↦ σ).comap
      (Subtype.val : PinpointedTuple d 0 → Fin 0 → PhaseSpace d)) univ = 1 := by
  have himg0 : Subtype.val '' (univ : Set (PinpointedTuple d 0)) = univ := by
    ext u; simp only [mem_image, mem_univ, true_and, Subtype.exists, iff_true]
    exact ⟨u, fun i _ ↦ Fin.elim0 i, rfl⟩
  rw [Measure.comap_apply _ Subtype.val_injective
      (measurableEmbedding_pinpointedTuple_val_local d 0).measurableSet_image' _ MeasurableSet.univ,
    himg0, Measure.pi_of_empty]
  simp

private lemma preimage_reflectFiniteEquiv_coneNPoint_inter_coneSupportedIn {d k : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    reflectFiniteEquiv ⁻¹' (coneNPoint d k ∩ coneSupportedIn d Λ) =
      platoNPoint d k ∩ platoSupportedIn d (univ ×ˢ Λ) := by
  ext γ
  simp only [mem_preimage, mem_inter_iff, mem_coneNPoint, mem_coneSupportedIn, mem_platoNPoint,
    mem_platoSupportedIn, card_reflectFiniteEquiv, support_reflectFiniteEquiv,
    PlatoSpace.spatialSupport_def, FinitePlatoSpace.pts_def, image_subset_iff]
  exact ⟨fun ⟨hc, hs⟩ ↦ ⟨hc, fun p hp ↦ ⟨trivial, hs hp⟩⟩,
    fun ⟨hc, hs⟩ ↦ ⟨hc, fun p hp ↦ (hs hp).2⟩⟩

/-- The **Lebesgue–Poisson measure** `ℒ_σ` on the finite discrete Radon cone `𝕂_0(ℝ^d)`, defined
as the pushforward of `lebesguePoissonMeasurePi0 σ` along `ℛ : Π_0(ℝ^d_0 × ℝ^d) ≃ 𝕂_0(ℝ^d)`
(Example 4.14). -/
def lebesguePoissonMeasureK0 {d : ℕ} (σ : Measure (PhaseSpace d)) :
    Measure (FiniteRadonCone d) :=
  (lebesguePoissonMeasurePi0 σ).map reflectFiniteEquiv

/-- Defining equation for `lebesguePoissonMeasureK0`. -/
theorem lebesguePoissonMeasureK0_def {d : ℕ} (σ : Measure (PhaseSpace d)) :
    lebesguePoissonMeasureK0 σ = (lebesguePoissonMeasurePi0 σ).map reflectFiniteEquiv := (rfl)

/-- Evaluation of `lebesguePoissonMeasureK0 σ` on Borel subsets of `𝕂_0(ℝ^d)`. -/
theorem lebesguePoissonMeasureK0_apply {d : ℕ} (σ : Measure (PhaseSpace d))
    {A : Set (FiniteRadonCone d)} (hA : MeasurableSet A) :
    lebesguePoissonMeasureK0 σ A = lebesguePoissonMeasurePi0 σ (reflectFiniteEquiv ⁻¹' A) := by
  rw [lebesguePoissonMeasureK0_def, Measure.map_apply measurable_reflectFiniteEquiv hA]

/-- Vacuum mass `ℒ_σ({0}) = 1` of `lebesguePoissonMeasureK0 σ`. -/
@[simp] theorem lebesguePoissonMeasureK0_singleton_zero {d : ℕ} (σ : Measure (PhaseSpace d)) :
    lebesguePoissonMeasureK0 σ {0} = 1 := by
  rw [lebesguePoissonMeasureK0_apply σ (measurableSet_singleton _)]
  have hpre : reflectFiniteEquiv ⁻¹' ({0} : Set (FiniteRadonCone d)) =
      {FinitePlatoSpace.empty} := by
    ext γ
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h ↦
      reflectFiniteEquiv.injective (h.trans FiniteRadonCone.reflectFiniteEquiv_empty.symm),
      fun h ↦ h ▸ FiniteRadonCone.reflectFiniteEquiv_empty⟩
  rw [hpre, lebesguePoissonMeasurePi0_singleton_empty]

/-- Series formula for Lebesgue integration against `lebesguePoissonMeasureK0 σ`
(Example 4.14, `main.tex` lines 1095–1098). -/
theorem lintegral_lebesguePoissonMeasureK0 {d : ℕ} (σ : Measure (PhaseSpace d))
    {F : FiniteRadonCone d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ η, F η ∂lebesguePoissonMeasureK0 σ =
      F 0 + ∑' n : ℕ, (((n + 1).factorial : ℝ≥0∞)⁻¹) *
        ∫⁻ u : PinpointedTuple d (n + 1),
          F (reflectFiniteEquiv (tupleToFinitePlato (n + 1) u))
          ∂((Measure.pi fun _ : Fin (n + 1) ↦ σ).comap Subtype.val) := by
  rw [lebesguePoissonMeasureK0_def, lintegral_map hF measurable_reflectFiniteEquiv]
  change (∫⁻ γ, (F ∘ reflectFiniteEquiv) γ ∂lebesguePoissonMeasurePi0 σ) = _
  rw [lintegral_lebesguePoissonMeasurePi0 σ (hF.comp measurable_reflectFiniteEquiv),
    tsum_eq_zero_add']
  · congr 1
    have hconst : ∀ u : PinpointedTuple d 0,
        F (reflectFiniteEquiv (tupleToFinitePlato 0 u)) = F 0 := fun u ↦ by
      have h0 : tupleToFinitePlato 0 u = FinitePlatoSpace.empty :=
        FinitePlatoSpace.card_eq_zero_iff.mp (card_tupleToFinitePlato u)
      rw [h0, FiniteRadonCone.reflectFiniteEquiv_empty]
    simp_rw [Function.comp_apply, hconst]
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, lintegral_const,
      comap_pinpointedTuple_zero_univ, mul_one]
  · exact CompleteLattice.summable

/-- Series formula for Bochner integration against `lebesguePoissonMeasureK0 σ`
(Example 4.14, `main.tex` lines 1095–1098). -/
theorem integral_lebesguePoissonMeasureK0 {d : ℕ} (σ : Measure (PhaseSpace d))
    {F : FiniteRadonCone d → ℝ} (hF : Integrable F (lebesguePoissonMeasureK0 σ)) :
    ∫ η, F η ∂lebesguePoissonMeasureK0 σ =
      F 0 + ∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) *
        ∫ u : PinpointedTuple d (n + 1),
          F (reflectFiniteEquiv (tupleToFinitePlato (n + 1) u))
          ∂((Measure.pi fun _ : Fin (n + 1) ↦ σ).comap Subtype.val) := by
  let μ : ℕ → Measure (FinitePlatoSpace d) := fun n ↦
    ((n.factorial : ℝ≥0∞)⁻¹) •
      ((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val).map (tupleToFinitePlato n)
  have hpi_eq : lebesguePoissonMeasurePi0 σ = Measure.sum μ :=
    lebesguePoissonMeasurePi0_def σ
  have hF_pi : Integrable (F ∘ reflectFiniteEquiv) (lebesguePoissonMeasurePi0 σ) := by
    rw [lebesguePoissonMeasureK0_def] at hF
    exact (reflectFiniteMeasurableEquiv.measurableEmbedding.integrable_map_iff.mp hF)
  have hF_map : Integrable F ((lebesguePoissonMeasurePi0 σ).map reflectFiniteEquiv) := hF
  rw [lebesguePoissonMeasureK0_def,
    integral_map measurable_reflectFiniteEquiv.aemeasurable hF_map.aestronglyMeasurable, hpi_eq]
  change (∫ γ, (F ∘ reflectFiniteEquiv) γ ∂Measure.sum μ) = _
  rw [hpi_eq] at hF_pi
  have hhasSum := hasSum_integral_measure hF_pi
  have hterm : ∀ n : ℕ,
      ∫ γ, (F ∘ reflectFiniteEquiv) γ ∂μ n =
        ((n.factorial : ℝ)⁻¹) * ∫ u : PinpointedTuple d n,
          F (reflectFiniteEquiv (tupleToFinitePlato n u))
          ∂((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val) := fun n ↦ by
    have hμn_int : Integrable (F ∘ reflectFiniteEquiv) (μ n) :=
      hF_pi.mono_measure (Measure.le_sum μ n)
    have hfac_ne0 : ((n.factorial : ℝ≥0∞)⁻¹) ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hfac_ne_top : ((n.factorial : ℝ≥0∞)⁻¹) ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hmap_int : Integrable (F ∘ reflectFiniteEquiv)
        (((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val).map (tupleToFinitePlato n)) :=
      (integrable_smul_measure hfac_ne0 hfac_ne_top).mp hμn_int
    dsimp only [μ]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      integral_map (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable.aemeasurable
        hmap_int.aestronglyMeasurable]
    rfl
  rw [integral_sum_measure hF_pi]
  have hsum : Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) *
      ∫ u : PinpointedTuple d n, F (reflectFiniteEquiv (tupleToFinitePlato n u))
        ∂((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val) := by
    simpa only [hterm] using hhasSum.summable
  simp_rw [hterm]
  rw [hsum.tsum_eq_zero_add]
  congr 1
  have hconst : ∀ u : PinpointedTuple d 0,
      F (reflectFiniteEquiv (tupleToFinitePlato 0 u)) = F 0 := fun u ↦ by
    have h0 : tupleToFinitePlato 0 u = FinitePlatoSpace.empty :=
      FinitePlatoSpace.card_eq_zero_iff.mp (card_tupleToFinitePlato u)
    rw [h0, FiniteRadonCone.reflectFiniteEquiv_empty]
  simp_rw [hconst]
  rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, integral_const, Measure.real_def,
    comap_pinpointedTuple_zero_univ, ENNReal.toReal_one, one_smul]

/-- **Sharp repair of Example 4.14**: whenever `σ` is a locally finite measure on
`ℝ^d_0 × ℝ^d` (in particular, `σ = intensityMeasure lam m` for locally finite `lam` on `ℝ^d_0`
and locally finite `m` on `ℝ^d`), `lebesguePoissonMeasureK0 σ` is mark-locally finite
(`ℳ_mlf(𝕂_0)`). -/
theorem isMarkLocallyFiniteMeasureK0_lebesguePoissonMeasureK0 {d : ℕ}
    (σ : Measure (PhaseSpace d)) [IsLocallyFiniteMeasure σ] :
    IsMarkLocallyFiniteMeasureK0 (lebesguePoissonMeasureK0 σ) := by
  rw [isMarkLocallyFiniteMeasureK0_iff]
  intro A hA
  have hAm : MeasurableSet A :=
    (isBoundedFiniteConeSet_iff.mp (isCompactMarkConeSet_iff.mp hA).1).1
  rw [lebesguePoissonMeasureK0_apply σ hAm]
  exact (isLocallyFiniteMeasurePi0_iff_forall_isBoundedFinitePlatoSet.mp
    (isLocallyFiniteMeasurePi0_lebesguePoissonMeasurePi0 σ)) _
    (isBoundedFinitePlatoSet_preimage_iff.mpr hA)

/-- **Exact criterion for local finiteness in Example 4.14**: when `lam` is a finite measure on
`ℝ^d_0` and `m` is locally finite on `ℝ^d`, `lebesguePoissonMeasureK0 (intensityMeasure lam m)`
is locally finite (`ℳ_lf(𝕂_0)`). -/
theorem isLocallyFiniteMeasureK0_lebesguePoissonMeasureK0_of_isFiniteMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure lam] [IsLocallyFiniteMeasure m] :
    IsLocallyFiniteMeasureK0 (lebesguePoissonMeasureK0 (intensityMeasure lam m)) := by
  rw [isLocallyFiniteMeasureK0_iff]
  intro Λ hΛm hΛc k
  have hmS : MeasurableSet (coneNPoint d k ∩ coneSupportedIn d Λ) :=
    (measurableSet_coneNPoint d k).inter (measurableSet_coneSupportedIn hΛm)
  have hmP : MeasurableSet (platoNPoint d k ∩ platoSupportedIn d (univ ×ˢ Λ)) :=
    (measurableSet_platoNPoint d k).inter
      (measurableSet_platoSupportedIn (MeasurableSet.univ.prod hΛm))
  rw [lebesguePoissonMeasureK0_apply _ hmS,
    preimage_reflectFiniteEquiv_coneNPoint_inter_coneSupportedIn,
    lebesguePoissonMeasurePi0_def, Measure.sum_apply _ hmP, tsum_eq_single k]
  · rw [smul_apply, smul_eq_mul,
      Measure.map_apply (FinitePlatoSpace.continuous_tupleToFinitePlato k).measurable hmP,
      Measure.comap_apply _ Subtype.val_injective
        (measurableEmbedding_pinpointedTuple_val_local d k).measurableSet_image' _
        ((FinitePlatoSpace.continuous_tupleToFinitePlato k).measurable hmP)]
    have hsub : Subtype.val ''
        (tupleToFinitePlato k ⁻¹' (platoNPoint d k ∩ platoSupportedIn d (univ ×ˢ Λ))) ⊆
        univ.pi fun _ : Fin k ↦ (univ : Set (PuncturedEuclidean d)) ×ˢ closure Λ := by
      rintro _ ⟨u, ⟨_, huΛ⟩, rfl⟩ i -
      have hmem := (mem_platoSupportedIn.mp huΛ) (by simp : u.1 i ∈ (tupleToFinitePlato k u).pts)
      exact ⟨trivial, subset_closure hmem.2⟩
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity))
      ((measure_mono hsub).trans_lt ?_)
    rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, intensityMeasure_def,
      Measure.prod_prod]
    exact ENNReal.pow_lt_top (ENNReal.mul_lt_top (measure_lt_top lam univ) hΛc.measure_lt_top)
  · intro n hnk
    have hpre :
        tupleToFinitePlato n ⁻¹' (platoNPoint d k ∩ platoSupportedIn d (univ ×ˢ Λ)) = ∅ := by
      ext u; simp [hnk]
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable hmP,
      hpre, measure_empty, mul_zero]

/-- Exact one-point mass formula `ℒ_σ(𝕂_0^{(1)}(ℝ^d) ∩ 𝕂_0(Λ)) = σ(ℝ^d_0 × Λ)`. -/
theorem lebesguePoissonMeasureK0_onePoint_eq {d : ℕ} (σ : Measure (PhaseSpace d))
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ) :
    lebesguePoissonMeasureK0 σ (coneNPoint d 1 ∩ coneSupportedIn d Λ) = σ (univ ×ˢ Λ) := by
  have hmS : MeasurableSet (coneNPoint d 1 ∩ coneSupportedIn d Λ) :=
    (measurableSet_coneNPoint d 1).inter (measurableSet_coneSupportedIn hΛ)
  have hmP : MeasurableSet (platoNPoint d 1 ∩ platoSupportedIn d (univ ×ˢ Λ)) :=
    (measurableSet_platoNPoint d 1).inter
      (measurableSet_platoSupportedIn (MeasurableSet.univ.prod hΛ))
  rw [lebesguePoissonMeasureK0_apply _ hmS,
    preimage_reflectFiniteEquiv_coneNPoint_inter_coneSupportedIn,
    lebesguePoissonMeasurePi0_def, Measure.sum_apply _ hmP, tsum_eq_single 1]
  · rw [smul_apply, smul_eq_mul, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      Measure.map_apply (FinitePlatoSpace.continuous_tupleToFinitePlato 1).measurable hmP,
      Measure.comap_apply _ Subtype.val_injective
        (measurableEmbedding_pinpointedTuple_val_local d 1).measurableSet_image' _
        ((FinitePlatoSpace.continuous_tupleToFinitePlato 1).measurable hmP)]
    have himg : Subtype.val ''
        (tupleToFinitePlato 1 ⁻¹' (platoNPoint d 1 ∩ platoSupportedIn d (univ ×ˢ Λ))) =
        univ.pi fun _ : Fin 1 ↦ (univ : Set (PuncturedEuclidean d)) ×ˢ Λ := by
      ext u
      simp only [mem_image, mem_preimage, mem_inter_iff, mem_platoNPoint, mem_platoSupportedIn,
        card_tupleToFinitePlato, true_and, pts_tupleToFinitePlato, range_subset_iff,
        Subtype.exists, mem_univ_pi, mem_prod, mem_univ]
      exact ⟨by rintro ⟨u', _, hu', rfl⟩ i; exact hu' i,
        fun hu ↦ ⟨u, fun i j _ ↦ Subsingleton.elim i j, hu, rfl⟩⟩
    have hpre1 : univ.pi (fun _ : Fin 1 ↦ (univ : Set (PuncturedEuclidean d)) ×ˢ Λ) =
        MeasurableEquiv.funUnique (Fin 1) (PhaseSpace d) ⁻¹' (univ ×ˢ Λ) := by
      ext u
      simp only [mem_univ_pi, mem_preimage, MeasurableEquiv.funUnique_apply]
      exact ⟨fun h ↦ h default, fun h i ↦ Subsingleton.elim i default ▸ h⟩
    rw [himg, hpre1]
    exact (measurePreserving_funUnique σ (Fin 1)).measure_preimage_equiv (univ ×ˢ Λ)
  · intro n hn1
    have hpre :
        tupleToFinitePlato n ⁻¹' (platoNPoint d 1 ∩ platoSupportedIn d (univ ×ˢ Λ)) = ∅ := by
      ext u; simp [hn1]
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable hmP,
      hpre, measure_empty, mul_zero]

/-- For `d > 0` and the singular Maxwellian velocity measure `λ_{d,2}`, the one-point mass of
`ℒ_{λ_{d,2} ⊗ volume}` over the unit closed ball is `⊤`. -/
theorem lebesguePoissonMeasureK0_onePoint_closedBall_eq_top {d : ℕ} (hd : 0 < d) :
    lebesguePoissonMeasureK0 (intensityMeasure (singularMaxwellianMeasure d) volume)
      (coneNPoint d 1 ∩ coneSupportedIn d (Metric.closedBall 0 1)) = ⊤ := by
  rw [lebesguePoissonMeasureK0_onePoint_eq _ measurableSet_closedBall,
    intensityMeasure_def, Measure.prod_prod, singularMaxwellianMeasure_def,
    singularVelocityMeasure_univ_eq_top hd le_rfl (by norm_num)]
  exact ENNReal.top_mul (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'

/-- **Erratum 3 counterexample (Example 4.14, `main.tex` lines 1092–1100)**: for every `d > 0`,
the singular Maxwellian velocity measure `singularMaxwellianMeasure d` is locally finite on `ℝ^d_0`
and Lebesgue measure `volume` is non-atomic and locally finite on `ℝ^d`, yet
`lebesguePoissonMeasureK0 (intensityMeasure (singularMaxwellianMeasure d) volume)` is not locally
finite on `𝕂_0(ℝ^d)`. -/
theorem errata_example4_14_lebesguePoissonMeasureK0_not_locallyFinite {d : ℕ} (hd : 0 < d) :
    ¬ IsLocallyFiniteMeasureK0
      (lebesguePoissonMeasureK0 (intensityMeasure (singularMaxwellianMeasure d) volume)) := by
  intro hlf
  rw [isLocallyFiniteMeasureK0_iff] at hlf
  have hlt := hlf (Metric.closedBall 0 1) measurableSet_closedBall
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).isClosed.closure_eq.symm ▸
      isCompact_closedBall 0 1) 1
  rw [lebesguePoissonMeasureK0_onePoint_closedBall_eq_top hd] at hlt
  exact lt_irrefl ⊤ hlt

end LebesguePoissonK0

/-! ### 2. Modified measure `ρ̃ = f · ρ` and Lemma 4.21 -/

section TildeConeMeasure

/-- The modified measure `ρ̃(dη) = f(η) ρ(dη)` on `𝕂_0(ℝ^d)` with density
`f(η) = ∏_{x ∈ τ(η)} ‖v_x‖⁻¹` (Corollary 4.13 & Lemma 4.21). -/
def tildeConeMeasure {d : ℕ} (ρ : Measure (FiniteRadonCone d)) :
    Measure (FiniteRadonCone d) :=
  ρ.withDensity fun η ↦ ENNReal.ofReal (invVelProd η)

/-- Defining equation for `tildeConeMeasure`. -/
theorem tildeConeMeasure_def {d : ℕ} (ρ : Measure (FiniteRadonCone d)) :
    tildeConeMeasure ρ = ρ.withDensity fun η ↦ ENNReal.ofReal (invVelProd η) := (rfl)

/-- `tildeConeMeasure ρ` is absolutely continuous with respect to `ρ`. -/
theorem tildeConeMeasure_absolutelyContinuous {d : ℕ} (ρ : Measure (FiniteRadonCone d)) :
    tildeConeMeasure ρ ≪ ρ :=
  withDensity_absolutelyContinuous ρ _

/-- `ρ` is absolutely continuous with respect to `tildeConeMeasure ρ` since `invVelProd > 0`
everywhere on `𝕂_0(ℝ^d)`. -/
theorem absolutelyContinuous_tildeConeMeasure {d : ℕ} (ρ : Measure (FiniteRadonCone d)) :
    ρ ≪ tildeConeMeasure ρ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [tildeConeMeasure_def, withDensity_apply _ hs] at hs0
  have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp measurable_invVelProd)).mp hs0
  have hzero : ∀ᵐ η ∂ρ.restrict s, False := hae.mono fun η hη ↦
    (ENNReal.ofReal_pos.mpr (invVelProd_pos η)).ne' hη
  rw [ae_iff] at hzero
  simpa [Measure.restrict_apply MeasurableSet.univ] using hzero

/-- Lebesgue integration against `tildeConeMeasure ρ`. -/
theorem lintegral_tildeConeMeasure {d : ℕ} (ρ : Measure (FiniteRadonCone d))
    {g : FiniteRadonCone d → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ η, g η ∂tildeConeMeasure ρ = ∫⁻ η, ENNReal.ofReal (invVelProd η) * g η ∂ρ := by
  have hmeas_f : Measurable fun η : FiniteRadonCone d ↦ ENNReal.ofReal (invVelProd η) :=
    ENNReal.measurable_ofReal.comp measurable_invVelProd
  rw [tildeConeMeasure_def, lintegral_withDensity_eq_lintegral_mul ρ hmeas_f hg]
  rfl

/-- Characterization of `L¹(𝕂_0(ℝ^d), ρ̃)` via multiplication by `invVelProd` (Corollary 4.13). -/
theorem integrable_tildeConeMeasure_iff {d : ℕ} {ρ : Measure (FiniteRadonCone d)}
    {G : FiniteRadonCone d → ℝ} :
    Integrable G (tildeConeMeasure ρ) ↔ Integrable (fun η ↦ G η * invVelProd η) ρ := by
  have hmeas_f : Measurable fun η : FiniteRadonCone d ↦ ENNReal.ofReal (invVelProd η) :=
    ENNReal.measurable_ofReal.comp measurable_invVelProd
  constructor
  · intro hG
    have haesm_G : AEStronglyMeasurable G ρ :=
      hG.aestronglyMeasurable.mono_ac (absolutelyContinuous_tildeConeMeasure ρ)
    have haesm : AEStronglyMeasurable (fun η ↦ G η * invVelProd η) ρ :=
      haesm_G.mul measurable_invVelProd.aestronglyMeasurable
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hfin := hG.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm, tildeConeMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hmeas_f.aemeasurable haesm_G.eNorm] at hfin
    refine (lintegral_congr fun η ↦ ?_).trans_lt hfin
    rw [Pi.mul_apply, eNorm_mul, Real.eNorm_of_nonneg (invVelProd_pos η).le, mul_comm]
  · intro hGf
    have haesm_G_ρ : AEStronglyMeasurable G ρ := by
      have hmul := hGf.aestronglyMeasurable.mul measurable_velNormProd.aestronglyMeasurable
      refine hmul.congr (Filter.Eventually.of_forall fun η ↦ ?_)
      rw [Pi.mul_apply, mul_assoc, mul_comm (invVelProd η), velNormProd_mul_invVelProd, mul_one]
    have haesm : AEStronglyMeasurable G (tildeConeMeasure ρ) :=
      haesm_G_ρ.mono_ac (tildeConeMeasure_absolutelyContinuous ρ)
    refine ⟨haesm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, tildeConeMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀ hmeas_f.aemeasurable haesm_G_ρ.eNorm]
    have hfin := hGf.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_eNorm] at hfin
    refine (lintegral_congr fun η ↦ ?_).trans_lt hfin
    rw [Pi.mul_apply, eNorm_mul, Real.eNorm_of_nonneg (invVelProd_pos η).le, mul_comm]

/-- Bochner integration against `tildeConeMeasure ρ`. -/
theorem integral_tildeConeMeasure {d : ℕ} (ρ : Measure (FiniteRadonCone d))
    (G : FiniteRadonCone d → ℝ) :
    ∫ η, G η ∂tildeConeMeasure ρ = ∫ η, G η * invVelProd η ∂ρ := by
  have hmeas_f : Measurable fun η : FiniteRadonCone d ↦ ENNReal.ofReal (invVelProd η) :=
    ENNReal.measurable_ofReal.comp measurable_invVelProd
  rw [tildeConeMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmeas_f
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; ext η
  rw [ENNReal.toReal_ofReal (invVelProd_pos η).le, smul_eq_mul, mul_comm]

/-- **Lemma 4.21** (`main.tex` lines 1199–1209): if `ρ` is locally finite on `𝕂_0(ℝ^d)`, then
the modified measure `ρ̃ = f · ρ` is mark-locally finite on `𝕂_0(ℝ^d)`. -/
theorem isMarkLocallyFiniteMeasureK0_tildeConeMeasure {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} (hρ : IsLocallyFiniteMeasureK0 ρ) :
    IsMarkLocallyFiniteMeasureK0 (tildeConeMeasure ρ) := by
  rw [isMarkLocallyFiniteMeasureK0_iff]
  intro A hA
  rcases isCompactMarkConeSet_iff.mp hA with ⟨hAb, I, hIc, hmark⟩
  rcases isBoundedFiniteConeSet_iff.mp hAb with ⟨hmA, Λ, _, N, hsub⟩
  obtain ⟨a, _, ha, hbounds⟩ := PuncturedEuclidean.exists_norm_bounds_of_isCompact hIc
  let M : ℝ := max 1 (a⁻¹ ^ N)
  rw [tildeConeMeasure_def, withDensity_apply _ hmA]
  have hbd : ∀ η ∈ A, ENNReal.ofReal (invVelProd η) ≤ ENNReal.ofReal M := fun η hη ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hmem := hsub hη
    simp only [mem_iUnion, mem_inter_iff, mem_coneNPoint] at hmem
    rcases hmem with ⟨n, hnN, hcard, _⟩
    have hprod : invVelProd η ≤ a⁻¹ ^ η.card := by
      rw [invVelProd_def, FiniteRadonCone.card_def, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun x _ ↦ inv_nonneg.mpr (norm_nonneg _)) fun x hx ↦ ?_
      have hx_supp : x ∈ η.support := FiniteRadonCone.mem_supportFinset.mp hx
      have hv := (hbounds _ (hmark η hη ⟨x, hx_supp⟩)).1
      rw [FiniteRadonCone.val_velAtPunctured, FiniteRadonCone.velAt_def] at hv
      exact inv_anti₀ ha hv
    have hpow : a⁻¹ ^ η.card ≤ M := by
      rcases le_or_gt a⁻¹ 1 with ha1 | ha1
      · exact (pow_le_one₀ (inv_nonneg.mpr ha.le) ha1).trans (le_max_left _ _)
      · exact (pow_le_pow_right₀ ha1.le (hcard ▸ hnN)).trans (le_max_right _ _)
    exact hprod.trans hpow
  refine (setLIntegral_mono' hmA hbd).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((isLocallyFiniteMeasureK0_iff_forall_isBoundedFiniteConeSet.mp hρ) A hAb)

end TildeConeMeasure

/-! ### 3. `L¹` inclusions and density theorems (Lemma 4.12, Corollary 4.13, Proposition 4.15) -/

section L1Density

private lemma measurableSet_card_le (d N : ℕ) :
    MeasurableSet {ξ : FiniteRadonCone d | ξ.card ≤ N} := by
  have heq : {ξ : FiniteRadonCone d | ξ.card ≤ N} =
      ⋃ n ∈ Finset.range (N + 1), coneNPoint d n := by
    ext ξ; simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun n _ ↦ measurableSet_coneNPoint d n

private def markAnnulus (d n : ℕ) : Set (PuncturedEuclidean d) :=
  {v : PuncturedEuclidean d | ((n + 1 : ℝ)⁻¹) ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ (n + 1 : ℝ)}

private lemma isCompact_markAnnulus (d n : ℕ) : IsCompact (markAnnulus d n) :=
  PuncturedEuclidean.isCompact_annulus (by positivity)

private lemma measurableSet_markAnnulus (d n : ℕ) : MeasurableSet (markAnnulus d n) :=
  (isCompact_markAnnulus d n).isClosed.measurableSet

private lemma eventually_markIndicatorProd_markAnnulus_eq_one {d : ℕ} (η : FiniteRadonCone d) :
    ∀ᶠ n : ℕ in atTop, markIndicatorProd (markAnnulus d n) η = 1 := by
  let γ := reflectFiniteEquiv.symm η
  have hex : ∀ p : γ.toFinset, ∃ k : ℕ,
      ((k + 1 : ℝ)⁻¹) ≤ ‖p.1.1.val‖ ∧ ‖p.1.1.val‖ ≤ (k + 1 : ℝ) := fun p ↦ by
    obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt p.1.1.norm_pos
    obtain ⟨k₂, hk₂⟩ := exists_nat_ge ‖p.1.1.val‖
    let k := max k₁ k₂
    have hk1 : (k₁ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_left _ _)
    have hk2 : (k₂ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
    have hinv : ((k + 1 : ℝ)⁻¹) ≤ ((k₁ + 1 : ℝ)⁻¹) := inv_anti₀ (by positivity) (by linarith)
    refine ⟨k, hinv.trans (by simpa [one_div] using hk₁.le), hk₂.trans (by linarith)⟩
  choose f hf using hex
  classical
  refine eventually_atTop.mpr ⟨γ.toFinset.attach.sup f, fun n hn ↦ ?_⟩
  rw [markIndicatorProd_eq_prod_toFinset]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have hfn : f ⟨p, hp⟩ ≤ n := (Finset.le_sup (Finset.mem_attach _ ⟨p, hp⟩)).trans hn
  have hfn' : (f ⟨p, hp⟩ : ℝ) ≤ n := Nat.cast_le.mpr hfn
  have hinv' : ((n + 1 : ℝ)⁻¹) ≤ ((f ⟨p, hp⟩ + 1 : ℝ)⁻¹) :=
    inv_anti₀ (by positivity) (by linarith)
  have hpI : p.1 ∈ markAnnulus d n :=
    ⟨hinv'.trans (hf ⟨p, hp⟩).1, (hf ⟨p, hp⟩).2.trans (by linarith)⟩
  simp [hpI]

private lemma abs_trunc_le {r x : ℝ} (hr : 0 ≤ r) : |max (-r) (min r x)| ≤ |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right (le_trans (neg_nonpos.mpr hr) (le_min hr hx)),
      abs_of_nonneg (le_min hr hx)]
    exact min_le_right _ _
  · rw [min_eq_right (hx.le.trans hr), abs_of_neg hx,
      abs_of_nonpos (max_le (neg_nonpos.mpr hr) hx.le)]
    exact neg_le_neg (le_max_right (-r) x)

private lemma abs_trunc_sub_le {r x : ℝ} (hr : 0 ≤ r) : |max (-r) (min r x) - x| ≤ |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_right (le_trans (neg_nonpos.mpr hr) (le_min hr hx)), abs_of_nonneg hx]
    have h1 : min r x ≤ x := min_le_right _ _
    have h2 : 0 ≤ min r x := le_min hr hx
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
  · rw [min_eq_right (hx.le.trans hr), abs_of_neg hx]
    have h1 : x ≤ max (-r) x := le_max_right _ _
    have h2 : max (-r) x ≤ 0 := max_le (neg_nonpos.mpr hr) hx.le
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

private lemma exists_seq_of_forall_pos {d : ℕ} {ρ : Measure (FiniteRadonCone d)}
    {P : (FiniteRadonCone d → ℝ) → Prop} {G : FiniteRadonCone d → ℝ}
    (h : ∀ ε > 0, ∃ H, P H ∧ Integrable H ρ ∧ ∫ η, |H η - G η| ∂ρ < ε) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, P (Gₙ n)) ∧ (∀ n, Integrable (Gₙ n) ρ) ∧
      Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂ρ) atTop (𝓝 0) := by
  have hex : ∀ n : ℕ, ∃ H, P H ∧ Integrable H ρ ∧ ∫ η, |H η - G η| ∂ρ < ((n : ℝ) + 1)⁻¹ :=
    fun n ↦ h _ (by positivity)
  choose Gₙ hP hInt hlt using hex
  refine ⟨Gₙ, hP, hInt, squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (fun n ↦ (hlt n).le) ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [one_div] using ht

private lemma dense_L1_of_exists_seq {d : ℕ} {ρ : Measure (FiniteRadonCone d)}
    {P : (FiniteRadonCone d → ℝ) → Prop}
    (hsub : ∀ {H : FiniteRadonCone d → ℝ}, P H → Integrable H ρ)
    (happrox : ∀ G : FiniteRadonCone d → ℝ, Integrable G ρ →
      ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
        (∀ n, P (Gₙ n)) ∧ (∀ n, Integrable (Gₙ n) ρ) ∧
        Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂ρ) atTop (𝓝 0)) :
    Dense (range fun H : {G : FiniteRadonCone d → ℝ // P G} ↦
      (memLp_one_iff_integrable.mpr (hsub H.2)).toLp H.1) := by
  change DenseRange (fun H : {G : FiniteRadonCone d → ℝ // P G} ↦
    (memLp_one_iff_integrable.mpr (hsub H.2)).toLp H.1)
  rw [Metric.denseRange_iff]
  intro f r hr
  have hf_int : Integrable (f : FiniteRadonCone d → ℝ) ρ :=
    memLp_one_iff_integrable.mp (Lp.memLp f)
  obtain ⟨Gₙ, hP, hInt, htend⟩ := happrox (f : FiniteRadonCone d → ℝ) hf_int
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hr)).exists
  refine ⟨⟨Gₙ n, hP n⟩, ?_⟩
  have hsub_ae :
      (⇑((memLp_one_iff_integrable.mpr (hsub (hP n))).toLp (Gₙ n)) - ⇑f) =ᵐ[ρ]
        Gₙ n - (f : FiniteRadonCone d → ℝ) :=
    ((memLp_one_iff_integrable.mpr (hsub (hP n))).coeFn_toLp).sub EventuallyEq.rfl
  have hdist : dist f ((memLp_one_iff_integrable.mpr (hsub (hP n))).toLp (Gₙ n)) =
      ∫ η, |Gₙ n η - (f : FiniteRadonCone d → ℝ) η| ∂ρ := by
    rw [dist_comm, Lp.dist_def, eLpNorm_congr_ae hsub_ae,
      eLpNorm_one_eq_lintegral_eNorm ((hInt n).sub hf_int).aestronglyMeasurable]
    have hdiff_int : Integrable (fun η ↦ |Gₙ n η - (f : FiniteRadonCone d → ℝ) η|) ρ :=
      ((hInt n).sub hf_int).abs
    have hofReal := ofReal_integral_eq_lintegral_ofReal hdiff_int
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    have hlint : ∫⁻ η, ‖(Gₙ n - (f : FiniteRadonCone d → ℝ)) η‖ₑ ∂ρ =
        ∫⁻ η, ENNReal.ofReal |Gₙ n η - (f : FiniteRadonCone d → ℝ) η| ∂ρ :=
      lintegral_congr fun η ↦ by
        rw [Pi.sub_apply, ← eNorm_norm, Real.norm_eq_abs, Real.eNorm_of_nonneg (abs_nonneg _)]
    rw [hlint, ← hofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [hdist]
  exact hn

/-- Every function in `B_bs(𝕂_0(ℝ^d))` is integrable with respect to any locally finite measure
`ρ ∈ ℳ_lf(𝕂_0(ℝ^d))`. -/
theorem integrable_of_isBoundedBoundedSupportK {d : ℕ} {ρ : Measure (FiniteRadonCone d)}
    (hρ : IsLocallyFiniteMeasureK0 ρ) {G : FiniteRadonCone d → ℝ}
    (hG : IsBoundedBoundedSupportK G) : Integrable G ρ := by
  rcases isBoundedBoundedSupportK_iff.mp hG with ⟨hmG, Λ, hΛm, hΛc, N, C, hC, hbd⟩
  let A : Set (FiniteRadonCone d) := coneSupportedIn d Λ ∩ {ξ | ξ.card ≤ N}
  have hmA : MeasurableSet A :=
    (measurableSet_coneSupportedIn hΛm).inter (measurableSet_card_le d N)
  have hAb : IsBoundedFiniteConeSet A := isBoundedFiniteConeSet_iff.mpr
    ⟨hmA, closure Λ, hΛc, N, fun η ⟨hΛη, hcard⟩ ↦
      mem_iUnion₂.mpr ⟨η.card, hcard, mem_coneNPoint.mpr rfl,
        mem_coneSupportedIn.mpr
          ((mem_coneSupportedIn.mp hΛη).trans subset_closure)⟩⟩
  have hAfin : ρ A < ⊤ :=
    (isLocallyFiniteMeasureK0_iff_forall_isBoundedFiniteConeSet.mp hρ) A hAb
  have hdom : Integrable (fun η ↦ C * A.indicator (1 : FiniteRadonCone d → ℝ) η) ρ :=
    ((integrable_indicator_iff hmA).mpr (integrableOn_const hAfin.ne)).const_mul C
  refine hdom.mono' hmG.aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (hbd η).trans_eq ?_
  by_cases h1 : η ∈ coneSupportedIn d Λ <;> by_cases h2 : η.card ≤ N <;>
    simp [A, h1, h2]

/-- Every function in `B̃_bs(𝕂_0(ℝ^d))` is integrable with respect to `tildeConeMeasure ρ` for
any locally finite measure `ρ ∈ ℳ_lf(𝕂_0(ℝ^d))`. -/
theorem integrable_tildeConeMeasure_of_isModifiedBoundedSupportK {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} (hρ : IsLocallyFiniteMeasureK0 ρ)
    {G : FiniteRadonCone d → ℝ} (hG : IsModifiedBoundedSupportK G) :
    Integrable G (tildeConeMeasure ρ) := by
  rw [integrable_tildeConeMeasure_iff]
  rcases isModifiedBoundedSupportK_iff.mp hG with ⟨hmG, Λ, hΛm, hΛc, N, C, hC, hbd⟩
  refine integrable_of_isBoundedBoundedSupportK hρ (isBoundedBoundedSupportK_iff.mpr
    ⟨hmG.mul measurable_invVelProd, Λ, hΛm, hΛc, N, C, hC, fun η ↦ ?_⟩)
  rw [abs_mul, abs_of_pos (invVelProd_pos η)]
  calc |G η| * invVelProd η
      ≤ (C * (coneSupportedIn d Λ).indicator 1 η *
          {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η * velNormProd η) * invVelProd η :=
        mul_le_mul_of_nonneg_right (hbd η) (invVelProd_pos η).le
    _ = C * (coneSupportedIn d Λ).indicator 1 η *
          {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η := by
        rw [mul_assoc, velNormProd_mul_invVelProd, mul_one]

/-- Every function in `B_cm(𝕂_0(ℝ^d))` is integrable with respect to any mark-locally finite
measure `ρ ∈ ℳ_mlf(𝕂_0(ℝ^d))`. -/
theorem integrable_of_isCompactMarkSupportK {d : ℕ} {ρ : Measure (FiniteRadonCone d)}
    (hρ : IsMarkLocallyFiniteMeasureK0 ρ) {G : FiniteRadonCone d → ℝ}
    (hG : IsCompactMarkSupportK G) : Integrable G ρ := by
  rcases isCompactMarkSupportK_iff.mp hG with ⟨hGbs, I, hIc, Λ, hΛm, hΛc, N, C, hC, hbd⟩
  have hmG : Measurable G := (isBoundedBoundedSupportK_iff.mp hGbs).1
  let A : Set (FiniteRadonCone d) :=
    coneSupportedIn d Λ ∩ {ξ | ξ.card ≤ N} ∩ {ξ | markIndicatorProd I ξ = 1}
  have hmA : MeasurableSet A :=
    ((measurableSet_coneSupportedIn hΛm).inter (measurableSet_card_le d N)).inter
      ((measurable_markIndicatorProd hIc.isClosed.measurableSet) (measurableSet_singleton 1))
  have hAcm : IsCompactMarkConeSet A := by
    refine isCompactMarkConeSet_iff.mpr ⟨isBoundedFiniteConeSet_iff.mpr
      ⟨hmA, closure Λ, hΛc, N, fun η ⟨⟨hΛη, hcard⟩, _⟩ ↦
        mem_iUnion₂.mpr ⟨η.card, hcard, mem_coneNPoint.mpr rfl,
          mem_coneSupportedIn.mpr ((mem_coneSupportedIn.mp hΛη).trans subset_closure)⟩⟩,
      I, hIc, fun η ⟨_, hprod⟩ ⟨x, hx⟩ ↦ ?_⟩
    by_contra hnot
    have h0 : markIndicatorProd I η = 0 := by
      rw [markIndicatorProd_def]
      refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨x, FiniteRadonCone.mem_supportFinset.mpr hx⟩)
        ?_
      exact indicator_of_notMem hnot _
    have h1 : markIndicatorProd I η = 1 := hprod
    linarith
  have hAfin : ρ A < ⊤ := (isMarkLocallyFiniteMeasureK0_iff.mp hρ) A hAcm
  have hdom : Integrable (fun η ↦ C * A.indicator (1 : FiniteRadonCone d → ℝ) η) ρ :=
    ((integrable_indicator_iff hmA).mpr (integrableOn_const hAfin.ne)).const_mul C
  refine hdom.mono' hmG.aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (hbd η).trans ?_
  by_cases h1 : η ∈ coneSupportedIn d Λ
  · by_cases h2 : η.card ≤ N
    · by_cases h3 : markIndicatorProd I η = 1
      · have hηA : η ∈ A := ⟨⟨h1, h2⟩, h3⟩
        simp [h1, h2, h3, hηA]
      · have h0 : markIndicatorProd I η = 0 := by
          rw [markIndicatorProd_eq_prod_toFinset] at h3 ⊢
          by_contra hne
          refine h3 (Finset.prod_eq_one fun p hp ↦ ?_)
          by_cases hpI : p.1 ∈ I
          · simp [hpI]
          · exact False.elim (hne (Finset.prod_eq_zero hp (by simp [hpI])))
        simp only [h1, indicator_of_mem, Pi.one_apply, mul_one, mem_ofPred_eq, h2, h0, mul_zero]
        exact mul_nonneg hC.le (indicator_nonneg (fun _ _ ↦ zero_le_one) η)
    · simp only [h2, mem_ofPred_eq, not_false_eq_true, indicator_of_notMem, mul_zero, zero_mul]
      exact mul_nonneg hC.le (indicator_nonneg (fun _ _ ↦ zero_le_one) η)
  · simp only [h1, not_false_eq_true, indicator_of_notMem, mul_zero, zero_mul]
    exact mul_nonneg hC.le (indicator_nonneg (fun _ _ ↦ zero_le_one) η)

/-- **Lemma 4.12** (`\label{bsdense}`, `main.tex` lines 1023–1060): every `G ∈ L¹(𝕂_0(ℝ^d), ρ)`
is approximated in `L¹(ρ)` by a sequence in `B_bs(𝕂_0(ℝ^d))`. -/
theorem exists_seq_isBoundedBoundedSupportK_tendsto_L1 {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} {G : FiniteRadonCone d → ℝ} (hG : Integrable G ρ) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsBoundedBoundedSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) ρ) ∧
      Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂ρ) atTop (𝓝 0) := by
  let G₀ : FiniteRadonCone d → ℝ := hG.aestronglyMeasurable.mk G
  have hG₀_meas : Measurable G₀ := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hG_ae : G =ᵐ[ρ] G₀ := hG.aestronglyMeasurable.ae_eq_mk
  have hG₀_int : Integrable G₀ ρ := hG.congr hG_ae
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.closedBall 0 (n : ℝ)
  let G' : ℕ → FiniteRadonCone d → ℝ := fun n η ↦
    G₀ η * (coneSupportedIn d (B n)).indicator 1 η *
      {ξ : FiniteRadonCone d | ξ.card ≤ n}.indicator 1 η
  let Gₙ : ℕ → FiniteRadonCone d → ℝ := fun n η ↦ max (-(n : ℝ)) (min (n : ℝ) (G' n η))
  have hG'_meas : ∀ n, Measurable (G' n) := fun n ↦
    (hG₀_meas.mul (measurable_const.indicator
      (measurableSet_coneSupportedIn measurableSet_closedBall))).mul
      (measurable_const.indicator (measurableSet_card_le d n))
  have hGₙ_meas : ∀ n, Measurable (Gₙ n) := fun n ↦
    measurable_const.max (measurable_const.min (hG'_meas n))
  have hGₙ_bs : ∀ n, IsBoundedBoundedSupportK (Gₙ n) := fun n ↦ by
    refine isBoundedBoundedSupportK_iff.mpr ⟨hGₙ_meas n, B n, measurableSet_closedBall,
      by dsimp only [B]
         rw [(isCompact_closedBall 0 (n : ℝ)).isClosed.closure_eq]
         exact isCompact_closedBall 0 (n : ℝ),
      n, (n : ℝ) + 1, by positivity, fun η ↦ ?_⟩
    by_cases h1 : η ∈ coneSupportedIn d (B n)
    · by_cases h2 : η.card ≤ n
      · simp only [h1, indicator_of_mem, Pi.one_apply, mul_one, mem_ofPred_eq, h2]
        have hle : |Gₙ n η| ≤ (n : ℝ) := abs_le.mpr ⟨le_max_left _ _,
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
        linarith
      · have h0 : G' n η = 0 := by simp [G', h2]
        have h0' : Gₙ n η = 0 := by simp [Gₙ, h0]
        simp [h2, h0']
    · have h0 : G' n η = 0 := by simp [G', h1]
      have h0' : Gₙ n η = 0 := by simp [Gₙ, h0]
      simp [h1, h0']
  have hGₙ_le : ∀ n η, |Gₙ n η| ≤ |G₀ η| := fun n η ↦
    (abs_trunc_le (Nat.cast_nonneg n)).trans (by
      by_cases h1 : η ∈ coneSupportedIn d (B n) <;> by_cases h2 : η.card ≤ n <;>
        simp [G', h1, h2])
  have hGₙ_int : ∀ n, Integrable (Gₙ n) ρ := fun n ↦
    hG₀_int.norm.mono' (hGₙ_meas n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by simpa [Real.norm_eq_abs] using hGₙ_le n η)
  have hdiff_le : ∀ n η, ‖|Gₙ n η - G₀ η|‖ ≤ ‖G₀ η‖ := fun n η ↦ by
    rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
    by_cases h1 : η ∈ coneSupportedIn d (B n)
    · by_cases h2 : η.card ≤ n
      · have hG'eq : G' n η = G₀ η := by simp [G', h1, h2]
        simpa only [Gₙ, hG'eq] using abs_trunc_sub_le (r := (n : ℝ)) (Nat.cast_nonneg n)
      · have h0 : G' n η = 0 := by simp [G', h2]
        have h0' : Gₙ n η = 0 := by simp [Gₙ, h0]
        simp [h0']
    · have h0 : G' n η = 0 := by simp [G', h1]
      have h0' : Gₙ n η = 0 := by simp [Gₙ, h0]
      simp [h0']
  have hpt : ∀ η : FiniteRadonCone d, Tendsto (fun n ↦ |Gₙ n η - G₀ η|) atTop (𝓝 0) := fun η ↦ by
    let M₀ : ℝ≥0 := η.supportFinset.sup fun x ↦ ‖x‖₊
    obtain ⟨R, hR⟩ := exists_nat_ge (M₀ : ℝ)
    obtain ⟨M, hM⟩ := exists_nat_ge |G₀ η|
    refine tendsto_atTop_of_eventually_const (i₀ := max R (max η.card M)) fun n hn ↦ ?_
    have hRn : R ≤ n := (le_max_left _ _).trans hn
    have hcn : η.card ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hMn : M ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hsupp : η ∈ coneSupportedIn d (B n) := mem_coneSupportedIn.mpr fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx_le : (‖x‖₊ : ℝ) ≤ (M₀ : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun y ↦ ‖y‖₊)
          (FiniteRadonCone.mem_supportFinset.mpr hx)
      simpa using hx_le.trans (hR.trans (Nat.cast_le.mpr hRn))
    have hG'eq : G' n η = G₀ η := by simp [G', hsupp, hcn]
    have habs : |G₀ η| ≤ (n : ℝ) := hM.trans (Nat.cast_le.mpr hMn)
    have hmin : min (n : ℝ) (G₀ η) = G₀ η := min_eq_right (abs_le.mp habs).2
    have hmax : max (-(n : ℝ)) (G₀ η) = G₀ η := max_eq_right (abs_le.mp habs).1
    simp [Gₙ, hG'eq, hmin, hmax]
  have htend₀ : Tendsto (fun n ↦ ∫ η, |Gₙ n η - G₀ η| ∂ρ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun η ↦ ‖G₀ η‖)
      (fun n ↦ (continuous_abs.measurable.comp ((hGₙ_meas n).sub hG₀_meas)).aestronglyMeasurable)
      hG₀_int.norm (fun n ↦ Filter.Eventually.of_forall (hdiff_le n))
      (Filter.Eventually.of_forall hpt)
  refine ⟨Gₙ, hGₙ_bs, hGₙ_int, htend₀.congr fun n ↦ ?_⟩
  exact integral_congr_ae (hG_ae.mono fun η hη ↦ by dsimp only; rw [hη])

/-- **Lemma 4.12** (topological density in `L¹(ρ)`): for any locally finite measure
`ρ ∈ ℳ_lf(𝕂_0(ℝ^d))`, `B_bs(𝕂_0(ℝ^d))` is dense in `Lp ℝ 1 ρ`. -/
theorem dense_isBoundedBoundedSupportK_L1 {d : ℕ} {ρ : Measure (FiniteRadonCone d)}
    (hρ : IsLocallyFiniteMeasureK0 ρ) :
    Dense (range fun H : {G : FiniteRadonCone d → ℝ // IsBoundedBoundedSupportK G} ↦
      (memLp_one_iff_integrable.mpr (integrable_of_isBoundedBoundedSupportK hρ H.2)).toLp H.1) :=
  dense_L1_of_exists_seq (fun hH ↦ integrable_of_isBoundedBoundedSupportK hρ hH)
    fun _ hG ↦ exists_seq_isBoundedBoundedSupportK_tendsto_L1 hG

/-- **Corollary 4.13** (`\label{cordense}`, `main.tex` lines 1062–1089): every
`G ∈ L¹(𝕂_0(ℝ^d), ρ̃)` is approximated in `L¹(ρ̃)` by a sequence in `B̃_bs(𝕂_0(ℝ^d))`. -/
theorem exists_seq_isModifiedBoundedSupportK_tendsto_L1_tilde {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} {G : FiniteRadonCone d → ℝ}
    (hG : Integrable G (tildeConeMeasure ρ)) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsModifiedBoundedSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) (tildeConeMeasure ρ)) ∧
      Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂tildeConeMeasure ρ) atTop (𝓝 0) := by
  have hGf : Integrable (fun η ↦ G η * invVelProd η) ρ :=
    integrable_tildeConeMeasure_iff.mp hG
  obtain ⟨Hₙ, hH_bs, hH_int, htend⟩ := exists_seq_isBoundedBoundedSupportK_tendsto_L1 hGf
  let Gₙ : ℕ → FiniteRadonCone d → ℝ := fun n η ↦ Hₙ n η * velNormProd η
  refine ⟨Gₙ, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · rcases isBoundedBoundedSupportK_iff.mp (hH_bs n) with ⟨hmH, Λ, hΛm, hΛc, N, C, hC, hbd⟩
    refine isModifiedBoundedSupportK_iff.mpr
      ⟨hmH.mul measurable_velNormProd, Λ, hΛm, hΛc, N, C, hC, fun η ↦ ?_⟩
    rw [abs_mul, abs_of_pos (velNormProd_pos η)]
    exact mul_le_mul_of_nonneg_right (hbd η) (velNormProd_pos η).le
  · rw [integrable_tildeConeMeasure_iff]
    refine (hH_int n).congr (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only [Gₙ]
    rw [mul_assoc, velNormProd_mul_invVelProd, mul_one]
  · refine htend.congr fun n ↦ ?_
    rw [integral_tildeConeMeasure]
    congr 1; ext η
    calc |Hₙ n η - G η * invVelProd η|
        = |(Gₙ n η - G η) * invVelProd η| := by
          congr 1
          dsimp only [Gₙ]
          rw [sub_mul, mul_assoc, velNormProd_mul_invVelProd, mul_one]
      _ = |Gₙ n η - G η| * invVelProd η := by
          rw [abs_mul, abs_of_pos (invVelProd_pos η)]

/-- **Corollary 4.13** (topological density in `L¹(ρ̃)`): for any locally finite measure
`ρ ∈ ℳ_lf(𝕂_0(ℝ^d))`, `B̃_bs(𝕂_0(ℝ^d))` is dense in `Lp ℝ 1 (tildeConeMeasure ρ)`. -/
theorem dense_isModifiedBoundedSupportK_L1_tilde {d : ℕ} {ρ : Measure (FiniteRadonCone d)}
    (hρ : IsLocallyFiniteMeasureK0 ρ) :
    Dense (range fun H : {G : FiniteRadonCone d → ℝ // IsModifiedBoundedSupportK G} ↦
      (memLp_one_iff_integrable.mpr
        (integrable_tildeConeMeasure_of_isModifiedBoundedSupportK hρ H.2)).toLp H.1) :=
  dense_L1_of_exists_seq (fun hH ↦ integrable_tildeConeMeasure_of_isModifiedBoundedSupportK hρ hH)
    fun _ hG ↦ exists_seq_isModifiedBoundedSupportK_tendsto_L1_tilde hG

private lemma exists_seq_isCompactMarkSupportK_tendsto_L1_of_bs_integrable {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} {G : FiniteRadonCone d → ℝ}
    (hG : IsBoundedBoundedSupportK G) (hint : Integrable G ρ) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsCompactMarkSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) ρ) ∧
      Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂ρ) atTop (𝓝 0) := by
  rcases isBoundedBoundedSupportK_iff.mp hG with ⟨hmG, Λ, hΛm, hΛc, N, C, hC, hbd⟩
  let Gₙ : ℕ → FiniteRadonCone d → ℝ := fun n η ↦ G η * markIndicatorProd (markAnnulus d n) η
  have hmeas : ∀ n, Measurable (Gₙ n) := fun n ↦
    hmG.mul (measurable_markIndicatorProd (measurableSet_markAnnulus d n))
  have hcm : ∀ n, IsCompactMarkSupportK (Gₙ n) := fun n ↦ by
    have hbound : ∀ η, |Gₙ n η| ≤ C * (coneSupportedIn d Λ).indicator 1 η *
        {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η *
          markIndicatorProd (markAnnulus d n) η := fun η ↦ by
      rw [abs_mul, abs_of_nonneg (markIndicatorProd_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right (hbd η) (markIndicatorProd_nonneg _ _)
    refine isCompactMarkSupportK_iff.mpr
      ⟨isBoundedBoundedSupportK_iff.mpr ⟨hmeas n, Λ, hΛm, hΛc, N, C, hC, fun η ↦
        (hbound η).trans ?_⟩,
      markAnnulus d n, isCompact_markAnnulus d n, Λ, hΛm, hΛc, N, C, hC, hbound⟩
    have hnn : 0 ≤ C * (coneSupportedIn d Λ).indicator 1 η *
        {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η := by
      refine mul_nonneg (mul_nonneg hC.le ?_) ?_
      · by_cases h : η ∈ coneSupportedIn d Λ <;> simp [h]
      · by_cases h : η.card ≤ N <;> simp [h]
    simpa using mul_le_mul_of_nonneg_left (markIndicatorProd_le_one _ η) hnn
  have hGₙ_int : ∀ n, Integrable (Gₙ n) ρ := fun n ↦
    hint.norm.mono' (hmeas n).aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (markIndicatorProd_nonneg _ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (markIndicatorProd_le_one _ _))
  have hdiff_bd : ∀ n η, ‖|Gₙ n η - G η|‖ ≤ ‖G η‖ := fun n η ↦ by
    rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs,
      show Gₙ n η - G η = -(G η * (1 - markIndicatorProd (markAnnulus d n) η)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr (markIndicatorProd_le_one _ _))]
    have hle1 : 1 - markIndicatorProd (markAnnulus d n) η ≤ 1 := by
      linarith [markIndicatorProd_nonneg (markAnnulus d n) η]
    exact mul_le_of_le_one_right (abs_nonneg _) hle1
  have hpt : ∀ η, Tendsto (fun n ↦ |Gₙ n η - G η|) atTop (𝓝 0) := fun η ↦ by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_markIndicatorProd_markAnnulus_eq_one η)
    exact tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ by
      simp [Gₙ, hN₀ n hn]
  refine ⟨Gₙ, hcm, hGₙ_int, ?_⟩
  simpa using tendsto_integral_of_dominated_convergence (fun η ↦ ‖G η‖)
    (fun n ↦ (continuous_abs.measurable.comp ((hmeas n).sub hmG)).aestronglyMeasurable) hint.norm
    (fun n ↦ Filter.Eventually.of_forall (hdiff_bd n))
    (Filter.Eventually.of_forall hpt)

private lemma exists_seq_isCompactMarkSupportK_tendsto_L1_of_mbs_integrable {d : ℕ}
    {μ : Measure (FiniteRadonCone d)} {G : FiniteRadonCone d → ℝ}
    (hG : IsModifiedBoundedSupportK G) (hint : Integrable G μ) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsCompactMarkSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) μ) ∧
      Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂μ) atTop (𝓝 0) := by
  rcases isModifiedBoundedSupportK_iff.mp hG with ⟨hmG, Λ, hΛm, hΛc, N, C, hC, hbd⟩
  let Gₙ : ℕ → FiniteRadonCone d → ℝ := fun n η ↦ G η * markIndicatorProd (markAnnulus d n) η
  have hmeas : ∀ n, Measurable (Gₙ n) := fun n ↦
    hmG.mul (measurable_markIndicatorProd (measurableSet_markAnnulus d n))
  have hcm : ∀ n, IsCompactMarkSupportK (Gₙ n) := fun n ↦ by
    have hpos_c : 0 < C * ((n : ℝ) + 1) ^ N := mul_pos hC (pow_pos (by positivity) N)
    have hbound : ∀ η, |Gₙ n η| ≤ (C * ((n : ℝ) + 1) ^ N) * (coneSupportedIn d Λ).indicator 1 η *
        {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η *
          markIndicatorProd (markAnnulus d n) η := fun η ↦ by
      rw [abs_mul, abs_of_nonneg (markIndicatorProd_nonneg _ _)]
      refine (mul_le_mul_of_nonneg_right (hbd η) (markIndicatorProd_nonneg _ _)).trans ?_
      by_cases h1 : η ∈ coneSupportedIn d Λ
      · by_cases h2 : η.card ≤ N
        · simp only [h1, indicator_of_mem, Pi.one_apply, mul_one, mem_ofPred_eq, h2]
          by_cases hall : ∀ p ∈ (reflectFiniteEquiv.symm η).toFinset, p.1 ∈ markAnnulus d n
          · have h1m : markIndicatorProd (markAnnulus d n) η = 1 := by
              rw [markIndicatorProd_eq_prod_toFinset]
              exact Finset.prod_eq_one fun p hp ↦ by simp [hall p hp]
            have hvel : velNormProd η ≤ ((n : ℝ) + 1) ^ N := by
              rw [velNormProd_eq_lebesguePoissonExp, lebesguePoissonExp_def]
              calc ∏ p ∈ (reflectFiniteEquiv.symm η).toFinset, ‖p.1.val‖
                  ≤ ∏ _ ∈ (reflectFiniteEquiv.symm η).toFinset, ((n : ℝ) + 1) :=
                    Finset.prod_le_prod₀ (fun p _ ↦ norm_nonneg _) fun p hp ↦ (hall p hp).2
                _ = ((n : ℝ) + 1) ^ η.card := by
                    rw [Finset.prod_const, ← FinitePlatoSpace.card_def,
                      card_reflectFiniteEquiv_symm]
                _ ≤ ((n : ℝ) + 1) ^ N :=
                    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) h2
            rw [h1m, mul_one, mul_one]
            exact mul_le_mul_of_nonneg_left hvel hC.le
          · push Not at hall
            rcases hall with ⟨p, hp, hpI⟩
            have h0 : markIndicatorProd (markAnnulus d n) η = 0 := by
              rw [markIndicatorProd_eq_prod_toFinset]
              exact Finset.prod_eq_zero hp (by simp [hpI])
            simp [h0]
        · simp [h2]
      · simp [h1]
    refine isCompactMarkSupportK_iff.mpr
      ⟨isBoundedBoundedSupportK_iff.mpr ⟨hmeas n, Λ, hΛm, hΛc, N, C * ((n : ℝ) + 1) ^ N,
        hpos_c, fun η ↦ (hbound η).trans ?_⟩,
      markAnnulus d n, isCompact_markAnnulus d n, Λ, hΛm, hΛc, N, C * ((n : ℝ) + 1) ^ N, hpos_c,
      hbound⟩
    have hnn : 0 ≤ (C * ((n : ℝ) + 1) ^ N) * (coneSupportedIn d Λ).indicator 1 η *
        {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η := by
      refine mul_nonneg (mul_nonneg hpos_c.le ?_) ?_
      · by_cases h : η ∈ coneSupportedIn d Λ <;> simp [h]
      · by_cases h : η.card ≤ N <;> simp [h]
    simpa using mul_le_mul_of_nonneg_left (markIndicatorProd_le_one _ η) hnn
  have hGₙ_int : ∀ n, Integrable (Gₙ n) μ := fun n ↦
    hint.norm.mono' (hmeas n).aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (markIndicatorProd_nonneg _ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (markIndicatorProd_le_one _ _))
  have hdiff_bd : ∀ n η, ‖|Gₙ n η - G η|‖ ≤ ‖G η‖ := fun n η ↦ by
    rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs,
      show Gₙ n η - G η = -(G η * (1 - markIndicatorProd (markAnnulus d n) η)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr (markIndicatorProd_le_one _ _))]
    have hle1 : 1 - markIndicatorProd (markAnnulus d n) η ≤ 1 := by
      linarith [markIndicatorProd_nonneg (markAnnulus d n) η]
    exact mul_le_of_le_one_right (abs_nonneg _) hle1
  have hpt : ∀ η, Tendsto (fun n ↦ |Gₙ n η - G η|) atTop (𝓝 0) := fun η ↦ by
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_markIndicatorProd_markAnnulus_eq_one η)
    exact tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ by
      simp [Gₙ, hN₀ n hn]
  refine ⟨Gₙ, hcm, hGₙ_int, ?_⟩
  simpa using tendsto_integral_of_dominated_convergence (fun η ↦ ‖G η‖)
    (fun n ↦ (continuous_abs.measurable.comp ((hmeas n).sub hmG)).aestronglyMeasurable) hint.norm
    (fun n ↦ Filter.Eventually.of_forall (hdiff_bd n))
    (Filter.Eventually.of_forall hpt)

/-- **Proposition 4.15** (Step 1, `main.tex` lines 1106–1126): every `G ∈ B_bs(𝕂_0(ℝ^d))` is
approximated in `L¹(ρ)` by a sequence in `B_cm(𝕂_0(ℝ^d))` for any locally finite `ρ`. -/
theorem exists_seq_isCompactMarkSupportK_tendsto_L1_of_isBoundedBoundedSupportK {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} (hρ : IsLocallyFiniteMeasureK0 ρ)
    {G : FiniteRadonCone d → ℝ} (hG : IsBoundedBoundedSupportK G) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsCompactMarkSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) ρ) ∧
      Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂ρ) atTop (𝓝 0) :=
  exists_seq_isCompactMarkSupportK_tendsto_L1_of_bs_integrable hG
    (integrable_of_isBoundedBoundedSupportK hρ hG)

/-- **Proposition 4.15** (Step 2, `main.tex` lines 1128–1137): every `G ∈ B̃_bs(𝕂_0(ℝ^d))` is
approximated in `L¹(ρ̃)` by a sequence in `B_cm(𝕂_0(ℝ^d))` for any locally finite `ρ`. -/
theorem exists_seq_isCompactMarkSupportK_tendsto_L1_tilde_of_isModifiedBoundedSupportK {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} (hρ : IsLocallyFiniteMeasureK0 ρ)
    {G : FiniteRadonCone d → ℝ} (hG : IsModifiedBoundedSupportK G) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsCompactMarkSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) (tildeConeMeasure ρ)) ∧
      Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂tildeConeMeasure ρ) atTop (𝓝 0) :=
  exists_seq_isCompactMarkSupportK_tendsto_L1_of_mbs_integrable hG
    (integrable_tildeConeMeasure_of_isModifiedBoundedSupportK hρ hG)

/-- **Proposition 4.15** (`\label{cm_dense}`, `main.tex` lines 1102–1137, `L¹(ρ)` part): every
`G ∈ L¹(𝕂_0(ℝ^d), ρ)` is approximated in `L¹(ρ)` by a sequence in `B_cm(𝕂_0(ℝ^d))`. -/
theorem exists_seq_isCompactMarkSupportK_tendsto_L1 {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} {G : FiniteRadonCone d → ℝ} (hG : Integrable G ρ) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsCompactMarkSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) ρ) ∧
      Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂ρ) atTop (𝓝 0) := by
  refine exists_seq_of_forall_pos fun ε hε ↦ ?_
  obtain ⟨Hₙ, hH_bs, hH_int, htendH⟩ := exists_seq_isBoundedBoundedSupportK_tendsto_L1 hG
  obtain ⟨m, hm⟩ := (htendH.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨Kₙ, hK_cm, hK_int, htendK⟩ :=
    exists_seq_isCompactMarkSupportK_tendsto_L1_of_bs_integrable (hH_bs m) (hH_int m)
  obtain ⟨k, hk⟩ := (htendK.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨Kₙ k, hK_cm k, hK_int k, ?_⟩
  have hint1 : Integrable (fun η ↦ |Kₙ k η - Hₙ m η|) ρ := ((hK_int k).sub (hH_int m)).abs
  have hint2 : Integrable (fun η ↦ |Hₙ m η - G η|) ρ := ((hH_int m).sub hG).abs
  have htri : ∫ η, |Kₙ k η - G η| ∂ρ ≤
      ∫ η, |Kₙ k η - Hₙ m η| ∂ρ + ∫ η, |Hₙ m η - G η| ∂ρ := by
    rw [← integral_add hint1 hint2]
    exact integral_mono ((hK_int k).sub hG).abs (hint1.add hint2)
      fun η ↦ abs_sub_le (Kₙ k η) (Hₙ m η) (G η)
  linarith

/-- **Proposition 4.15** (`\label{cm_dense}`, `main.tex` lines 1102–1137, `L¹(ρ̃)` part): every
`G ∈ L¹(𝕂_0(ℝ^d), ρ̃)` is approximated in `L¹(ρ̃)` by a sequence in `B_cm(𝕂_0(ℝ^d))`. -/
theorem exists_seq_isCompactMarkSupportK_tendsto_L1_tilde {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} {G : FiniteRadonCone d → ℝ}
    (hG : Integrable G (tildeConeMeasure ρ)) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsCompactMarkSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) (tildeConeMeasure ρ)) ∧
      Tendsto (fun n ↦ ∫ η, |Gₙ n η - G η| ∂tildeConeMeasure ρ) atTop (𝓝 0) := by
  refine exists_seq_of_forall_pos fun ε hε ↦ ?_
  obtain ⟨Hₙ, hH_mbs, hH_int, htendH⟩ := exists_seq_isModifiedBoundedSupportK_tendsto_L1_tilde hG
  obtain ⟨m, hm⟩ := (htendH.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨Kₙ, hK_cm, hK_int, htendK⟩ :=
    exists_seq_isCompactMarkSupportK_tendsto_L1_of_mbs_integrable (hH_mbs m) (hH_int m)
  obtain ⟨k, hk⟩ := (htendK.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨Kₙ k, hK_cm k, hK_int k, ?_⟩
  have hint1 : Integrable (fun η ↦ |Kₙ k η - Hₙ m η|) (tildeConeMeasure ρ) :=
    ((hK_int k).sub (hH_int m)).abs
  have hint2 : Integrable (fun η ↦ |Hₙ m η - G η|) (tildeConeMeasure ρ) :=
    ((hH_int m).sub hG).abs
  have htri : ∫ η, |Kₙ k η - G η| ∂tildeConeMeasure ρ ≤
      ∫ η, |Kₙ k η - Hₙ m η| ∂tildeConeMeasure ρ +
        ∫ η, |Hₙ m η - G η| ∂tildeConeMeasure ρ := by
    rw [← integral_add hint1 hint2]
    exact integral_mono ((hK_int k).sub hG).abs (hint1.add hint2)
      fun η ↦ abs_sub_le (Kₙ k η) (Hₙ m η) (G η)
  linarith

/-- **Proposition 4.15** (topological density in `L¹(ρ)`): for any mark-locally finite (in
particular, locally finite) measure `ρ ∈ ℳ_mlf(𝕂_0(ℝ^d))`, `B_cm(𝕂_0(ℝ^d))` is dense in
`Lp ℝ 1 ρ`. -/
theorem dense_isCompactMarkSupportK_L1 {d : ℕ} {ρ : Measure (FiniteRadonCone d)}
    (hρ : IsMarkLocallyFiniteMeasureK0 ρ) :
    Dense (range fun H : {G : FiniteRadonCone d → ℝ // IsCompactMarkSupportK G} ↦
      (memLp_one_iff_integrable.mpr (integrable_of_isCompactMarkSupportK hρ H.2)).toLp H.1) :=
  dense_L1_of_exists_seq (fun hH ↦ integrable_of_isCompactMarkSupportK hρ hH)
    fun _ hG ↦ exists_seq_isCompactMarkSupportK_tendsto_L1 hG

/-- **Proposition 4.15** (topological density in `L¹(ρ̃)`): for any locally finite measure
`ρ ∈ ℳ_lf(𝕂_0(ℝ^d))`, `B_cm(𝕂_0(ℝ^d))` is dense in `Lp ℝ 1 (tildeConeMeasure ρ)`. -/
theorem dense_isCompactMarkSupportK_L1_tilde {d : ℕ} {ρ : Measure (FiniteRadonCone d)}
    (hρ : IsLocallyFiniteMeasureK0 ρ) :
    Dense (range fun H : {G : FiniteRadonCone d → ℝ // IsCompactMarkSupportK G} ↦
      (memLp_one_iff_integrable.mpr (integrable_of_isCompactMarkSupportK
        (isMarkLocallyFiniteMeasureK0_tildeConeMeasure hρ) H.2)).toLp H.1) :=
  dense_L1_of_exists_seq
    (fun hH ↦ integrable_of_isCompactMarkSupportK
      (isMarkLocallyFiniteMeasureK0_tildeConeMeasure hρ) hH)
    fun _ hG ↦ exists_seq_isCompactMarkSupportK_tendsto_L1_tilde hG

end L1Density

end Papers.arxiv_2212_11902
