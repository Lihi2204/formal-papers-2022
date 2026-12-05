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

public import Papers.arxiv_2212_11902.ConeKTransformOps
public import Papers.arxiv_2212_11902.ConeDensity
public import Papers.arxiv_2212_11902.PlatoCorrelation

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Order.Disjointed
import Mathlib.Probability.Kernel.Composition.MapComap
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Correlation Measures and Transition Kernels on the Discrete Radon Cone `𝕂(ℝ^d)`

This module formalizes Section 4.2 of *Classical gases with singular densities*
(`arXiv:2212.11902v1`), constructing the pre-kernel `conePreKernel` and its unique kernel
extension `coneKernel : 𝕂(ℝ^d) ⇝ 𝕂_0(ℝ^d)`, kernel integration formulas, the correlation measure
`coneCorrelationMeasure`, and the finite-local-moment characterization of local finiteness
on `𝕂_0(ℝ^d)`, all proved under standard Lean axioms.

## Main declarations

- **Pre-kernel and Erratum 4**: `conePreKernel`, `conePreKernel_def`, `conePreKernel_empty`,
  `conePreKernel_eq_kTransformPiENN`, `conePreKernel_eq_platoKernel`,
  `conePreKernel_eq_platoPreKernel`, `conePreKernel_lt_top_of_isCompactMarkConeSet`,
  `conePreKernel_eq_ofReal_kTransformK`, `conePreKernel_iUnion`,
  `errata_def4_16_conePreKernel_eq_top_on_bounded`.
- **Unique kernel extension and integration (Lemma 4.17 & Proposition 4.18)**: `coneKernel`,
  `coneKernel_def`, `coneKernel_apply_eq_map`, `coneKernel_apply_eq_platoKernel`,
  `coneKernel_apply`, `coneKernel_apply_of_isCompactMarkConeSet`,
  `coneKernel_lt_top_of_isCompactMarkConeSet`, `measurable_conePreKernel`,
  `coneKernel_eq_sum_dirac`, `coneKernel_unique_of_eq_on_isCompactMarkConeSet`,
  `lintegral_coneKernel`, `lintegral_ofReal_coneKernel`, `lintegral_enorm_coneKernel_of_nonneg`,
  `integrable_coneKernel_iff`, `integral_coneKernel_of_integrable`,
  `integral_coneKernel_eq_kTransformK`, `integrable_coneKernel_of_isBoundedLocalSupportK`,
  `integral_coneKernel_of_isBoundedLocalSupportK`, `integrable_coneKernel_of_nonneg`,
  `integral_coneKernel_of_nonneg`.
- **Correlation measures and finite local moments (Definition 4.19 & Proposition 4.20)**:
  `coneCorrelationMeasure`, `coneCorrelationMeasure_def`, `coneCorrelationMeasure_apply`,
  `coneCorrelationMeasure_apply_conePreKernel`,
  `coneCorrelationMeasure_eq_map_platoCorrelationMeasure`,
  `platoCorrelationMeasure_map_reflectEquiv_symm`,
  `coneCorrelationMeasure_image_reflectFiniteEquiv`,
  `coneCorrelationMeasure_preimage_reflectFiniteEquiv`,
  `platoCorrMeasure_preimage_reflectFiniteEquiv`, `coneCorrelationMeasure_map_reflectToCone`,
  `lintegral_coneCorrelationMeasure`, `lintegral_ofReal_coneCorrelationMeasure`,
  `lintegral_enorm_coneCorrelationMeasure_of_nonneg`, `HasFiniteLocalMomentsK`,
  `hasFiniteLocalMomentsK_iff`, `coneKernel_coneNPoint_inter_coneSupportedIn_of_finite`,
  `coneKernel_coneNPoint_inter_coneSupportedIn_of_infinite`,
  `coneKernel_coneNPoint_zero_inter_coneSupportedIn`, `encard_inter_eq_coneKernel_one`,
  `measurable_toENNReal_encard_inter_cone`, `hasFiniteLocalMomentsK_iff_relCompact`,
  `hasFiniteLocalMomentsK_dirac_toCone`, `exists_probabilityMeasure_not_hasFiniteLocalMomentsK`,
  `isLocallyFiniteMeasureK0_coneCorrelationMeasure_iff`,
  `isLocallyFiniteMeasureK0_coneCorrelationMeasure`,
  `isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v1`, Section 4.2, lines 1141–1189):
  - Definition 4.16 (`\label{pre-kernel}`, lines 1146–1153): `conePreKernel`,
    `conePreKernel_lt_top_of_isCompactMarkConeSet`,
    `errata_def4_16_conePreKernel_eq_top_on_bounded`.
  - Lemma 4.17 (lines 1155–1160): `coneKernel`,
    `coneKernel_unique_of_eq_on_isCompactMarkConeSet`.
  - Proposition 4.18 (`\label{pre-kernel}`, lines 1161–1169): `lintegral_coneKernel`,
    `integrable_coneKernel_of_isBoundedLocalSupportK`,
    `integral_coneKernel_of_isBoundedLocalSupportK`, `integral_coneKernel_of_nonneg`.
  - Definition 4.19 (lines 1173–1178): `coneCorrelationMeasure`.
  - Proposition 4.20 (`\label{finite_moments}`, lines 1180–1189): `HasFiniteLocalMomentsK`,
    `isLocallyFiniteMeasureK0_coneCorrelationMeasure_iff`.
  (Note: Lemma 4.21, lines 1191–1209, is formalized in `ConeDensity.lean` as
  `isMarkLocallyFiniteMeasureK0_tildeConeMeasure`.)

## Formalization Notes

- **Erratum 4 (Definition 4.16, `main.tex` lines 1146–1153)**: The source states that the
  pre-kernel `𝒦(A, η) = (K_𝕂 1_A)(η)` takes finite values in `[0, ∞)` on the entire bounded
  Borel ring `ℬ_b(𝕂_0(ℝ^d)) × 𝕂(ℝ^d)` (`IsBoundedFiniteConeSet`). For every `d > 0`, taking
  `η = ∑_{k ≥ 1} 2^{-k} e₀ δ_{k⁻¹ e₀} ∈ 𝕂(ℝ^d)` (which has finite total velocity norm `1` and
  support inside the compact unit ball) and the bounded `1`-point set
  `A = 𝕂_0^{(1)}(ℝ^d) ∩ 𝕂_0(B̄_1(0)) ∈ ℬ_b(𝕂_0(ℝ^d))` gives `𝒦(A, η) = ∞`, witnessed in
  `errata_def4_16_conePreKernel_eq_top_on_bounded`. The sharp finite-valued domain of `𝒦` is
  `ℬ_cm(𝕂_0(ℝ^d))` (`IsCompactMarkConeSet`, proved in
  `conePreKernel_lt_top_of_isCompactMarkConeSet`), on which `conePreKernel` extends uniquely to
  `coneKernel` (`coneKernel_unique_of_eq_on_isCompactMarkConeSet`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

private lemma isCompactMarkConeSet_measurableSet {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : IsCompactMarkConeSet A) : MeasurableSet A :=
  (isBoundedFiniteConeSet_iff.mp (isCompactMarkConeSet_iff.mp hA).1).1

private lemma isCompactMarkConeSet_of_subset {d : ℕ} {A B : Set (FiniteRadonCone d)}
    (hAm : MeasurableSet A) (hB : IsCompactMarkConeSet B) (hsub : A ⊆ B) :
    IsCompactMarkConeSet A := by
  rcases isCompactMarkConeSet_iff.mp hB with ⟨hBb, I, hIc, hmark⟩
  rcases isBoundedFiniteConeSet_iff.mp hBb with ⟨_, Λ, hΛc, N, hBN⟩
  exact isCompactMarkConeSet_iff.mpr
    ⟨isBoundedFiniteConeSet_iff.mpr ⟨hAm, Λ, hΛc, N, hsub.trans hBN⟩,
      I, hIc, fun η hη ↦ hmark η (hsub hη)⟩

/-! ### 1. Pre-kernel `conePreKernel` and Erratum 4 (Definition 4.16) -/

section PreKernel

/-- Pre-kernel `𝒦(A, η) = (K_𝕂 1_A)(η)` on `𝕂_0(ℝ^d) × 𝕂(ℝ^d)` taking values in `ℝ≥0∞`
(Definition 4.16). -/
def conePreKernel {d : ℕ} (A : Set (FiniteRadonCone d)) (η : DiscreteRadonCone d) : ℝ≥0∞ :=
  kTransformKENN (A.indicator 1) η

/-- Defining equation for `conePreKernel`. -/
theorem conePreKernel_def {d : ℕ} (A : Set (FiniteRadonCone d)) (η : DiscreteRadonCone d) :
    conePreKernel A η = kTransformKENN (A.indicator 1) η := (rfl)

@[simp, grind =]
theorem conePreKernel_empty {d : ℕ} (η : DiscreteRadonCone d) :
    conePreKernel (∅ : Set (FiniteRadonCone d)) η = 0 := by
  rw [conePreKernel_def, indicator_empty, kTransformKENN_def, tsum_zero]

/-- Pullback of `conePreKernel` to the extended `K`-transform on Plato space. -/
theorem conePreKernel_eq_kTransformPiENN {d : ℕ} (A : Set (FiniteRadonCone d))
    (η : DiscreteRadonCone d) :
    conePreKernel A η =
      kTransformPiENN ((reflectFiniteEquiv ⁻¹' A).indicator 1) (reflectEquiv.symm η) := by
  rw [conePreKernel_def, kTransformKENN_eq_kTransformPiENN]
  congr 1

/-- On measurable sets `A ⊆ 𝕂_0(ℝ^d)`, `conePreKernel A η` agrees with the pushed-back Plato
transition kernel `platoKernel (ℛ⁻¹ η) (ℛ⁻¹ A)`. -/
theorem conePreKernel_eq_platoKernel {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : MeasurableSet A) (η : DiscreteRadonCone d) :
    conePreKernel A η = platoKernel (reflectEquiv.symm η) (reflectFiniteEquiv ⁻¹' A) := by
  rw [conePreKernel_eq_kTransformPiENN,
    platoKernel_apply (reflectEquiv.symm η) (measurable_reflectFiniteEquiv hA)]

/-- On compact-mark bounded Borel sets `A ∈ ℬ_cm(𝕂_0(ℝ^d))`, `conePreKernel A η` equals
`ENNReal.ofReal (platoPreKernel (ℛ⁻¹ A) (ℛ⁻¹ η))`. -/
theorem conePreKernel_eq_platoPreKernel {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : IsCompactMarkConeSet A) (η : DiscreteRadonCone d) :
    conePreKernel A η =
      ENNReal.ofReal (platoPreKernel (reflectFiniteEquiv ⁻¹' A) (reflectEquiv.symm η)) := by
  rw [conePreKernel_eq_platoKernel (isCompactMarkConeSet_measurableSet hA),
    platoKernel_apply_of_isBoundedFinitePlatoSet (isBoundedFinitePlatoSet_preimage_iff.mpr hA)]

/-- On the sharp bounded domain `ℬ_cm(𝕂_0(ℝ^d))`, `conePreKernel A η` is finite for every
`η ∈ 𝕂(ℝ^d)` (Definition 4.16, sharp form). -/
theorem conePreKernel_lt_top_of_isCompactMarkConeSet {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : IsCompactMarkConeSet A) (η : DiscreteRadonCone d) : conePreKernel A η < ⊤ := by
  rw [conePreKernel_eq_platoPreKernel hA]
  exact ENNReal.ofReal_lt_top

/-- On `ℬ_cm(𝕂_0(ℝ^d))`, `conePreKernel A η` agrees with `ENNReal.ofReal (kTransformK 1_A η)`. -/
theorem conePreKernel_eq_ofReal_kTransformK {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : IsCompactMarkConeSet A) (η : DiscreteRadonCone d) :
    conePreKernel A η = ENNReal.ofReal (kTransformK (A.indicator 1) η) := by
  rw [conePreKernel_eq_platoPreKernel hA, platoPreKernel_def,
    kTransformK_eq_kTransformPi_unreflectFun]
  congr 2

/-- Countable additivity of `conePreKernel · η` on pairwise disjoint sets in `𝕂_0(ℝ^d)`. -/
theorem conePreKernel_iUnion {d : ℕ} {A : ℕ → Set (FiniteRadonCone d)}
    (hdisj : Pairwise (Disjoint on A)) (η : DiscreteRadonCone d) :
    conePreKernel (⋃ i, A i) η = ∑' i, conePreKernel (A i) η := by
  simp_rw [conePreKernel_def, kTransformKENN_def]
  rw [tsum_comm]
  refine tsum_congr fun ξ ↦ ?_
  by_cases hmem : ξ.1 ∈ ⋃ i, A i
  · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hmem
    rw [indicator_of_mem hmem, Pi.one_apply,
      tsum_eq_single i₀ fun j hj ↦
        indicator_of_notMem (disjoint_left.mp (hdisj hj.symm) hi₀) _,
      indicator_of_mem hi₀, Pi.one_apply]
  · have hnot : ∀ i, (A i).indicator (1 : FiniteRadonCone d → ℝ≥0∞) ξ.1 = 0 :=
      fun i ↦ indicator_of_notMem (fun hi ↦ hmem (mem_iUnion.mpr ⟨i, hi⟩)) _
    simp [hmem, hnot]

private def errataUnitVec {d : ℕ} (hd : 0 < d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ 1

private lemma norm_errataUnitVec {d : ℕ} (hd : 0 < d) : ‖errataUnitVec hd‖ = 1 := by
  simp [errataUnitVec, PiLp.norm_single]

private lemma errataUnitVec_coord {d : ℕ} (hd : 0 < d) : errataUnitVec hd ⟨0, hd⟩ = 1 := by
  simp [errataUnitVec]

private def errataVel {d : ℕ} (hd : 0 < d) (k : ℕ) : PuncturedEuclidean d :=
  ⟨((2 : ℝ)⁻¹ ^ (k + 1)) • errataUnitVec hd, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp only [PiLp.smul_apply, smul_eq_mul, errataUnitVec_coord, mul_one, PiLp.zero_apply] at h0
    exact pow_ne_zero (k + 1) (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h0⟩

private lemma norm_errataVel {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ‖(errataVel hd k).val‖ = (2 : ℝ)⁻¹ ^ (k + 1) := by
  rw [errataVel, norm_smul, norm_errataUnitVec, mul_one, Real.norm_of_nonneg (by positivity)]

private def errataPos {d : ℕ} (hd : 0 < d) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((k + 1 : ℝ)⁻¹) • errataUnitVec hd

private lemma errataPos_injective {d : ℕ} (hd : 0 < d) : Injective (errataPos hd) := by
  intro k₁ k₂ h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
  simp only [errataPos, PiLp.smul_apply, smul_eq_mul, errataUnitVec_coord, mul_one] at h0
  have hcast : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := inv_injective h0
  exact_mod_cast add_right_cancel hcast

private lemma norm_errataPos_le_one {d : ℕ} (hd : 0 < d) (k : ℕ) : ‖errataPos hd k‖ ≤ 1 := by
  rw [errataPos, norm_smul, norm_errataUnitVec, mul_one, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))

private def errataPair {d : ℕ} (hd : 0 < d) (k : ℕ) : PhaseSpace d :=
  (errataVel hd k, errataPos hd k)

private lemma errataPair_injective {d : ℕ} (hd : 0 < d) : Injective (errataPair hd) :=
  fun _ _ h ↦ errataPos_injective hd (congrArg Prod.snd h)

private lemma isLocallyFiniteSet_range_errataPair {d : ℕ} (hd : 0 < d) :
    IsLocallyFiniteSet (range (errataPair hd)) := by
  rw [isLocallyFiniteSet_iff]
  intro W hWb
  have hfst_bdd : IsBounded (Prod.fst '' W) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hWb
    rw [Metric.isBounded_iff]
    refine ⟨C, fun u hu v hv ↦ ?_⟩
    rcases hu with ⟨p, hp, rfl⟩
    rcases hv with ⟨q, hq, rfl⟩
    exact (le_max_left _ _).trans (hC hp hq)
  have hKc : IsCompact (closure (Prod.fst '' W)) :=
    PuncturedEuclidean.isBounded_iff_isCompact_closure.mp hfst_bdd
  obtain ⟨a, _, ha, hab⟩ := PuncturedEuclidean.exists_norm_bounds_of_isCompact hKc
  have ht : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds ha))
  refine ((Set.finite_lt_nat K).image (errataPair hd)).subset ?_
  rintro p ⟨⟨k, rfl⟩, hpW⟩
  refine ⟨k, ?_, rfl⟩
  by_contra hk
  have hlt : (2 : ℝ)⁻¹ ^ (k + 1) < a := hK k (not_lt.mp hk)
  have hge : a ≤ ‖(errataVel hd k).val‖ :=
    (hab (errataVel hd k) (subset_closure (mem_image_of_mem Prod.fst hpW))).1
  rw [norm_errataVel] at hge
  linarith

private noncomputable def errataPlato {d : ℕ} (hd : 0 < d) : PlatoSpace d :=
  let c : ConfigSpace d := ⟨range (errataPair hd), isLocallyFiniteSet_range_errataPair hd⟩
  ⟨c, by
    rw [isPlatoConfig_iff, isPinpointed_iff]
    refine ⟨fun p₁ hp₁ p₂ hp₂ hx ↦ ?_, fun Λ _ ↦ ?_⟩
    · rcases hp₁ with ⟨k₁, rfl⟩
      rcases hp₂ with ⟨k₂, rfl⟩
      rw [errataPos_injective hd hx]
    · have hinj : Injective (fun k : ℕ ↦ (⟨errataPair hd k, mem_range_self k⟩ : c.pts)) :=
        fun _ _ h ↦ errataPair_injective hd (congrArg Subtype.val h)
      have hsurj : Surjective (fun k : ℕ ↦ (⟨errataPair hd k, mem_range_self k⟩ : c.pts)) := by
        rintro ⟨_, k, rfl⟩; exact ⟨k, rfl⟩
      let e : ℕ ≃ c.pts := Equiv.ofBijective _ ⟨hinj, hsurj⟩
      have hle : localVelFunctional Λ c ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
        calc localVelFunctional Λ c
            ≤ ∑' p : c.pts, (‖p.1.1.val‖₊ : ℝ≥0∞) := by
              rw [localVelFunctional_def]
              exact tsum_le_tsum fun p ↦ by by_cases hp : p.1.2 ∈ Λ <;> simp [hp]
          _ = ∑' k : ℕ, (‖(errataVel hd k).val‖₊ : ℝ≥0∞) := by
              rw [← e.tsum_eq]; rfl
          _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := by
              refine tsum_le_tsum fun k ↦ ?_
              have heq : (‖(errataVel hd k).val‖₊ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
                rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_errataVel,
                  ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
                norm_num
              rw [heq, pow_succ]
              exact mul_le_of_le_one_right (by positivity) (by norm_num)
      exact hle.trans_lt
        (by rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (by norm_num))⟩

/-- **Erratum 4 (Definition 4.16, `main.tex` lines 1146–1153)**: for every `d > 0`, the pre-kernel
`conePreKernel` fails to be finite-valued on `ℬ_b(𝕂_0(ℝ^d)) × 𝕂(ℝ^d)`. Taking
`η = ∑_{k ≥ 1} 2^{-k} e₀ δ_{k⁻¹ e₀} ∈ 𝕂(ℝ^d)` and `A = 𝕂_0^{(1)}(ℝ^d) ∩ 𝕂_0(B̄_1(0))` gives
`IsBoundedFiniteConeSet A` while `conePreKernel A η = ⊤`. -/
theorem errata_def4_16_conePreKernel_eq_top_on_bounded {d : ℕ} (hd : 0 < d) :
    ∃ (A : Set (FiniteRadonCone d)) (η : DiscreteRadonCone d),
      IsBoundedFiniteConeSet A ∧ conePreKernel A η = ⊤ := by
  let γ := errataPlato hd
  let η : DiscreteRadonCone d := reflectToCone γ
  let A : Set (FiniteRadonCone d) :=
    coneNPoint d 1 ∩ coneSupportedIn d (Metric.closedBall 0 1)
  have hAbdd : IsBoundedFiniteConeSet A := isBoundedFiniteConeSet_iff.mpr
    ⟨(measurableSet_coneNPoint d 1).inter
        (measurableSet_coneSupportedIn measurableSet_closedBall),
      Metric.closedBall 0 1, isCompact_closedBall 0 1, 1,
      fun ξ hξ ↦ mem_iUnion₂.mpr ⟨1, le_rfl, hξ⟩⟩
  refine ⟨A, η, hAbdd, eq_top_iff.mpr ?_⟩
  let sub : ℕ → FinSubCone η := fun k ↦
    ⟨FiniteRadonCone.single (errataVel hd k) (errataPos hd k), by
      have hmem : errataPos hd k ∈ η.support := by
        rw [DiscreteRadonCone.support_reflectToCone γ, PlatoSpace.mem_spatialSupport]
        exact ⟨errataVel hd k, PlatoSpace.pts_def γ ▸ mem_range_self k⟩
      refine ⟨by simpa using hmem, fun x hx ↦ ?_⟩
      rw [FiniteRadonCone.support_single, mem_singleton_iff] at hx
      subst hx
      rw [FiniteRadonCone.velAt_single_self, DiscreteRadonCone.velAt_reflectToCone]
      exact (γ.velAt_eq_of_mem (PlatoSpace.pts_def γ ▸ mem_range_self k)).symm⟩
  have hsub_inj : Injective sub := fun k₁ k₂ h ↦ by
    have hsupp := congrArg (fun ξ : FinSubCone η ↦ ξ.1.support) h
    simp only [sub, FiniteRadonCone.support_single, singleton_eq_singleton_iff] at hsupp
    exact errataPos_injective hd hsupp
  have hmemA : ∀ k : ℕ, (sub k).1 ∈ A := fun k ↦
    ⟨mem_coneNPoint.mpr (FiniteRadonCone.card_single _ _), mem_coneSupportedIn.mpr fun x hx ↦ by
      rw [FiniteRadonCone.support_single, mem_singleton_iff] at hx
      rw [hx, Metric.mem_closedBall, dist_zero_right]
      exact norm_errataPos_le_one hd k⟩
  calc ⊤ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ = ∑' k : ℕ, A.indicator (1 : FiniteRadonCone d → ℝ≥0∞) (sub k).1 :=
        tsum_congr fun k ↦ by simp [hmemA k]
    _ ≤ ∑' ξ : FinSubCone η, A.indicator (1 : FiniteRadonCone d → ℝ≥0∞) ξ.1 :=
        tsum_comp_le_tsum_of_injective hsub_inj
          (fun ξ : FinSubCone η ↦ A.indicator (1 : FiniteRadonCone d → ℝ≥0∞) ξ.1)
    _ = kTransformKENN (A.indicator 1) η := (kTransformKENN_def _ _).symm
    _ = conePreKernel A η := (conePreKernel_def A η).symm

end PreKernel

/-! ### 2. Unique kernel extension `coneKernel` and integration (Lemma 4.17 & Proposition 4.18) -/

section ConeKernel

/-- The transition kernel `𝒦 : 𝕂(ℝ^d) ⇝ 𝕂_0(ℝ^d)` obtained by pushing `platoKernel` along the
reflection bijections `ℛ⁻¹ : 𝕂(ℝ^d) → Π(ℝ^d_0 × ℝ^d)` and `ℛ : Π_0 → 𝕂_0` (Lemma 4.17). -/
def coneKernel (d : ℕ) : Kernel (DiscreteRadonCone d) (FiniteRadonCone d) :=
  (platoKernel.comap reflectEquiv.symm measurable_reflectEquiv_symm).map reflectFiniteEquiv

theorem coneKernel_def (d : ℕ) :
    coneKernel d =
      (platoKernel.comap reflectEquiv.symm measurable_reflectEquiv_symm).map reflectFiniteEquiv :=
  (rfl)

/-- Measure-level description `coneKernel d η = (platoKernel (ℛ⁻¹ η)).map ℛ`. -/
theorem coneKernel_apply_eq_map {d : ℕ} (η : DiscreteRadonCone d) :
    coneKernel d η = (platoKernel (reflectEquiv.symm η)).map reflectFiniteEquiv := by
  rw [coneKernel_def, Kernel.map_apply _ measurable_reflectFiniteEquiv, Kernel.comap_apply]

/-- Evaluation of `coneKernel` on Borel sets in terms of `platoKernel`. -/
theorem coneKernel_apply_eq_platoKernel {d : ℕ} (η : DiscreteRadonCone d)
    {A : Set (FiniteRadonCone d)} (hA : MeasurableSet A) :
    coneKernel d η A = platoKernel (reflectEquiv.symm η) (reflectFiniteEquiv ⁻¹' A) := by
  rw [coneKernel_apply_eq_map, Measure.map_apply measurable_reflectFiniteEquiv hA]

/-- Evaluation of `coneKernel` on any Borel set `A ⊆ 𝕂_0(ℝ^d)` coincides with `conePreKernel`. -/
theorem coneKernel_apply {d : ℕ} (η : DiscreteRadonCone d) {A : Set (FiniteRadonCone d)}
    (hA : MeasurableSet A) : coneKernel d η A = conePreKernel A η := by
  rw [coneKernel_apply_eq_platoKernel η hA, conePreKernel_eq_platoKernel hA η]

/-- `coneKernel` extends `conePreKernel` from `ℬ_cm(𝕂_0(ℝ^d))` to `ℬ(𝕂_0(ℝ^d))`. -/
theorem coneKernel_apply_of_isCompactMarkConeSet {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : IsCompactMarkConeSet A) (η : DiscreteRadonCone d) :
    coneKernel d η A = conePreKernel A η :=
  coneKernel_apply η (isCompactMarkConeSet_measurableSet hA)

/-- Every `A ∈ ℬ_cm(𝕂_0(ℝ^d))` has finite `coneKernel d η` measure. -/
theorem coneKernel_lt_top_of_isCompactMarkConeSet {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : IsCompactMarkConeSet A) (η : DiscreteRadonCone d) : coneKernel d η A < ⊤ := by
  rw [coneKernel_apply_of_isCompactMarkConeSet hA]
  exact conePreKernel_lt_top_of_isCompactMarkConeSet hA η

/-- For every Borel set `A ⊆ 𝕂_0(ℝ^d)`, `η ↦ conePreKernel A η` is measurable on `𝕂(ℝ^d)`. -/
@[fun_prop]
theorem measurable_conePreKernel {d : ℕ} {A : Set (FiniteRadonCone d)} (hA : MeasurableSet A) :
    Measurable (conePreKernel A) := by
  have heq : conePreKernel A = fun η ↦ coneKernel d η A :=
    funext fun η ↦ (coneKernel_apply η hA).symm
  rw [heq]
  exact Kernel.measurable_coe (coneKernel d) hA

/-- Representation of `coneKernel d η` as the countable sum of Dirac measures over finite
submeasures `ξ ⋐ η`. -/
theorem coneKernel_eq_sum_dirac {d : ℕ} (η : DiscreteRadonCone d) :
    coneKernel d η = Measure.sum fun ξ : FinSubCone η ↦ Measure.dirac ξ.1 := by
  ext A hA
  rw [coneKernel_apply η hA, conePreKernel_def, kTransformKENN_def, Measure.sum_apply _ hA]
  exact tsum_congr fun ξ ↦ (Measure.dirac_apply' ξ.1 hA).symm

private def phaseCompactWindow (d k : ℕ) : Set (PhaseSpace d) :=
  {v : PuncturedEuclidean d | (1 / (k + 1 : ℝ)) ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ k + 1} ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k + 1)

private lemma isCompact_phaseCompactWindow (d k : ℕ) : IsCompact (phaseCompactWindow d k) :=
  (PuncturedEuclidean.isCompact_annulus (one_div_pos.mpr (Nat.cast_add_one_pos k))).prod
    (isCompact_closedBall 0 (k + 1))

private lemma monotone_phaseCompactWindow (d : ℕ) : Monotone (phaseCompactWindow d) := by
  intro j k hjk p hp
  have hle : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjk 1
  exact ⟨⟨(one_div_le_one_div_of_le (Nat.cast_add_one_pos j) hle).trans hp.1.1,
    hp.1.2.trans hle⟩, Metric.closedBall_subset_closedBall hle hp.2⟩

private lemma exists_mem_platoSupportedIn_phaseCompactWindow {d : ℕ} (γ : FinitePlatoSpace d) :
    ∃ k : ℕ, γ ∈ platoSupportedIn d (phaseCompactWindow d k) := by
  have hfin : γ.pts.Finite := by rw [FinitePlatoSpace.pts_def]; exact γ.finite_pts
  obtain ⟨a, b, ha, hab⟩ := PuncturedEuclidean.exists_norm_bounds_of_isCompact
    (hfin.isCompact.image continuous_fst)
  obtain ⟨R, hR⟩ := (hfin.isCompact.image continuous_snd).isBounded.subset_closedBall 0
  obtain ⟨k, hk⟩ := exists_nat_gt (max a⁻¹ (max b R))
  have hk1 : a⁻¹ < (k : ℝ) + 1 := (le_max_left _ _).trans_lt (hk.trans (lt_add_one (k : ℝ)))
  have hkb : b ≤ (k : ℝ) + 1 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  have hkR : R ≤ (k : ℝ) + 1 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans
      (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨k, mem_platoSupportedIn.mpr fun p hp ↦
    ⟨⟨?_, (hab p.1 (mem_image_of_mem _ hp)).2.trans hkb⟩,
      Metric.closedBall_subset_closedBall hkR (hR (mem_image_of_mem _ hp))⟩⟩
  have hinv : 1 / ((k : ℝ) + 1) ≤ a := by
    rw [one_div]; exact ((inv_lt_comm₀ ha (Nat.cast_add_one_pos k)).mp hk1).le
  exact hinv.trans (hab p.1 (mem_image_of_mem _ hp)).1

private def compactMarkBall (d k : ℕ) : Set (FiniteRadonCone d) :=
  reflectFiniteEquiv '' ⋃ n ≤ k, platoNPoint d n ∩ platoSupportedIn d (phaseCompactWindow d k)

private lemma isCompactMarkConeSet_compactMarkBall (d k : ℕ) :
    IsCompactMarkConeSet (compactMarkBall d k) := by
  rw [compactMarkBall, isCompactMarkConeSet_image_iff]
  refine isBoundedFinitePlatoSet_iff.mpr ⟨?_, phaseCompactWindow d k,
    isCompact_phaseCompactWindow d k, k, Subset.rfl⟩
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    (measurableSet_platoNPoint d _).inter
      (measurableSet_platoSupportedIn (isCompact_phaseCompactWindow d k).isClosed.measurableSet)

private lemma iUnion_compactMarkBall (d : ℕ) : (⋃ k : ℕ, compactMarkBall d k) = univ := by
  ext ξ
  simp only [mem_iUnion, mem_univ, iff_true]
  let γ := reflectFiniteEquiv.symm ξ
  obtain ⟨k₀, hk₀⟩ := exists_mem_platoSupportedIn_phaseCompactWindow γ
  refine ⟨max γ.card k₀, γ, mem_iUnion₂.mpr ⟨γ.card, le_max_left _ _, mem_platoNPoint.mpr rfl, ?_⟩,
    reflectFiniteEquiv.apply_symm_apply ξ⟩
  exact mem_platoSupportedIn.mpr
    ((mem_platoSupportedIn.mp hk₀).trans (monotone_phaseCompactWindow d (le_max_right _ _)))

private def disjointCompactMarkExhaustion (d : ℕ) : ℕ → Set (FiniteRadonCone d) :=
  disjointed (compactMarkBall d)

private lemma isCompactMarkConeSet_disjointCompactMarkExhaustion (d k : ℕ) :
    IsCompactMarkConeSet (disjointCompactMarkExhaustion d k) := by
  have hm : MeasurableSet (disjointCompactMarkExhaustion d k) := by
    rw [disjointCompactMarkExhaustion, disjointed_eq_inter_compl]
    exact (isCompactMarkConeSet_measurableSet (isCompactMarkConeSet_compactMarkBall d k)).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (isCompactMarkConeSet_measurableSet (isCompactMarkConeSet_compactMarkBall d j)).compl)
  exact isCompactMarkConeSet_of_subset hm (isCompactMarkConeSet_compactMarkBall d k)
    (disjointed_subset _ k)

/-- **Lemma 4.17**: `coneKernel d` is the unique transition kernel `𝕂(ℝ^d) ⇝ 𝕂_0(ℝ^d)` agreeing
with `conePreKernel` on all sets in `ℬ_cm(𝕂_0(ℝ^d))`. -/
theorem coneKernel_unique_of_eq_on_isCompactMarkConeSet {d : ℕ}
    {κ : Kernel (DiscreteRadonCone d) (FiniteRadonCone d)}
    (hκ : ∀ (η : DiscreteRadonCone d) (A : Set (FiniteRadonCone d)),
      IsCompactMarkConeSet A → κ η A = conePreKernel A η) :
    κ = coneKernel d := by
  rw [Kernel.ext_iff']
  intro η A hA
  let D := disjointCompactMarkExhaustion d
  have hD_meas : ∀ k, MeasurableSet (A ∩ D k) := fun k ↦
    hA.inter (isCompactMarkConeSet_measurableSet
      (isCompactMarkConeSet_disjointCompactMarkExhaustion d k))
  have hD_disj : Pairwise (Disjoint on fun k ↦ A ∩ D k) := fun i j hij ↦
    (disjoint_disjointed (compactMarkBall d) hij).mono inter_subset_right inter_subset_right
  have hD_cm : ∀ k, IsCompactMarkConeSet (A ∩ D k) := fun k ↦
    isCompactMarkConeSet_of_subset (hD_meas k)
      (isCompactMarkConeSet_disjointCompactMarkExhaustion d k) inter_subset_right
  have hA_eq : A = ⋃ k, A ∩ D k := by
    rw [← inter_iUnion,
      show (⋃ k, D k) = univ from iUnion_disjointed.trans (iUnion_compactMarkBall d), inter_univ]
  conv_lhs => rw [hA_eq]
  conv_rhs => rw [hA_eq]
  rw [measure_iUnion hD_disj hD_meas, measure_iUnion hD_disj hD_meas]
  exact tsum_congr fun k ↦
    (hκ η _ (hD_cm k)).trans (coneKernel_apply_of_isCompactMarkConeSet (hD_cm k) η).symm

/-- **Proposition 4.18** (Lebesgue integral form): for every measurable `G : 𝕂_0(ℝ^d) → ℝ≥0∞` and
`η ∈ 𝕂(ℝ^d)`, `∫⁻ ξ, G ξ ∂(coneKernel d η) = kTransformKENN G η`. -/
theorem lintegral_coneKernel {d : ℕ} (η : DiscreteRadonCone d) {G : FiniteRadonCone d → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ξ, G ξ ∂(coneKernel d η) = kTransformKENN G η := by
  rw [coneKernel_apply_eq_map, lintegral_map hG measurable_reflectFiniteEquiv]
  change ∫⁻ ξ, (G ∘ reflectFiniteEquiv) ξ ∂(platoKernel (reflectEquiv.symm η)) = _
  rw [lintegral_platoKernel _ (hG.comp measurable_reflectFiniteEquiv),
    ← kTransformKENN_eq_kTransformPiENN]

/-- Lebesgue integration of `ENNReal.ofReal ∘ G` against `coneKernel d η` for measurable
`G : 𝕂_0(ℝ^d) → ℝ`. -/
theorem lintegral_ofReal_coneKernel {d : ℕ} (η : DiscreteRadonCone d) {G : FiniteRadonCone d → ℝ}
    (hGm : Measurable G) :
    ∫⁻ ξ, ENNReal.ofReal (G ξ) ∂(coneKernel d η) =
      kTransformKENN (fun ξ ↦ ENNReal.ofReal (G ξ)) η :=
  lintegral_coneKernel η hGm.ennreal_ofReal

/-- For a nonnegative measurable function `G : 𝕂_0(ℝ^d) → ℝ`, the `eNorm` Lebesgue integral against
`coneKernel d η` equals `kTransformKENN (ENNReal.ofReal ∘ G) η`. -/
theorem lintegral_enorm_coneKernel_of_nonneg {d : ℕ} (η : DiscreteRadonCone d)
    {G : FiniteRadonCone d → ℝ} (hGm : Measurable G) (hG : ∀ ξ, 0 ≤ G ξ) :
    ∫⁻ ξ, ‖G ξ‖ₑ ∂(coneKernel d η) = kTransformKENN (fun ξ ↦ ENNReal.ofReal (G ξ)) η := by
  simp_rw [Real.eNorm_eq_ofReal (hG _)]
  exact lintegral_ofReal_coneKernel η hGm

/-- Characterization of Bochner integrability against `coneKernel d η` by absolute summability over
finite submeasures `ξ ⋐ η`. -/
theorem integrable_coneKernel_iff {d : ℕ} {η : DiscreteRadonCone d} {G : FiniteRadonCone d → ℝ} :
    Integrable G (coneKernel d η) ↔ Summable (fun ξ : FinSubCone η ↦ ‖G ξ.1‖) := by
  have := countable_finSubCone η
  rw [coneKernel_eq_sum_dirac, integrable_sum_measure_iff]
  simp_rw [integral_dirac]
  exact and_iff_right fun _ ↦ integrable_dirac (by simp)

/-- Bochner integral of a `coneKernel d η`-integrable function `G : 𝕂_0(ℝ^d) → ℝ` equals
`kTransformK G η` (Proposition 4.18). -/
theorem integral_coneKernel_of_integrable {d : ℕ} {η : DiscreteRadonCone d}
    {G : FiniteRadonCone d → ℝ} (hG : Integrable G (coneKernel d η)) :
    ∫ ξ, G ξ ∂(coneKernel d η) = kTransformK G η := by
  rw [coneKernel_eq_sum_dirac] at hG ⊢
  rw [integral_sum_measure hG, kTransformK_def]
  exact tsum_congr fun ξ ↦ integral_dirac G ξ.1

/-- Unconditional Bochner identity `∫ G d(coneKernel d η) = (K_𝕂 G)(η)` (both sides vanish when
not summable). -/
theorem integral_coneKernel_eq_kTransformK {d : ℕ} (G : FiniteRadonCone d → ℝ)
    (η : DiscreteRadonCone d) :
    ∫ ξ, G ξ ∂(coneKernel d η) = kTransformK G η := by
  by_cases hG : Integrable G (coneKernel d η)
  · exact integral_coneKernel_of_integrable hG
  · have hns : ¬ Summable (fun ξ : FinSubCone η ↦ G ξ.1) :=
      fun hs ↦ hG (integrable_coneKernel_iff.mpr hs.norm)
    rw [integral_undef hG, kTransformK_def, tsum_eq_zero_of_not_summable hns]

/-- Every function `G ∈ B_ls(𝕂_0(ℝ^d))` is Bochner integrable against `coneKernel d η` for every
`η ∈ 𝕂(ℝ^d)` (Proposition 4.18). -/
theorem integrable_coneKernel_of_isBoundedLocalSupportK {d : ℕ} {G : FiniteRadonCone d → ℝ}
    (hG : IsBoundedLocalSupportK G) (η : DiscreteRadonCone d) :
    Integrable G (coneKernel d η) :=
  integrable_coneKernel_iff.mpr (summable_norm_finSubCone_of_isBoundedLocalSupportK hG η)

/-- **Proposition 4.18** (for `G ∈ B_ls(𝕂_0(ℝ^d))`): `∫ G d(coneKernel d η) = (K_𝕂 G)(η)`. -/
theorem integral_coneKernel_of_isBoundedLocalSupportK {d : ℕ} {G : FiniteRadonCone d → ℝ}
    (hG : IsBoundedLocalSupportK G) (η : DiscreteRadonCone d) :
    ∫ ξ, G ξ ∂(coneKernel d η) = kTransformK G η :=
  integral_coneKernel_of_integrable (integrable_coneKernel_of_isBoundedLocalSupportK hG η)

/-- A nonnegative function `G : 𝕂_0(ℝ^d) → ℝ` whose submeasure sum converges is integrable
against `coneKernel d η`. -/
theorem integrable_coneKernel_of_nonneg {d : ℕ} {η : DiscreteRadonCone d}
    {G : FiniteRadonCone d → ℝ} (hG : ∀ ξ, 0 ≤ G ξ)
    (hs : Summable fun ξ : FinSubCone η ↦ G ξ.1) :
    Integrable G (coneKernel d η) :=
  integrable_coneKernel_iff.mpr (hs.congr fun ξ ↦ (Real.norm_of_nonneg (hG ξ.1)).symm)

/-- **Proposition 4.18** (nonnegative Bochner form): for `G ≥ 0` summable over `FinSubCone η`,
`∫ G d(coneKernel d η) = (K_𝕂 G)(η)`. -/
theorem integral_coneKernel_of_nonneg {d : ℕ} {η : DiscreteRadonCone d}
    {G : FiniteRadonCone d → ℝ} (hG : ∀ ξ, 0 ≤ G ξ)
    (hs : Summable fun ξ : FinSubCone η ↦ G ξ.1) :
    ∫ ξ, G ξ ∂(coneKernel d η) = kTransformK G η :=
  integral_coneKernel_of_integrable (integrable_coneKernel_of_nonneg hG hs)

end ConeKernel

/-! ### 3. Correlation measures `coneCorrelationMeasure` and Proposition 4.20 -/

section CorrelationMeasures

/-- Correlation measure `ρ_μ = μ.bind (coneKernel d)` on `𝕂_0(ℝ^d)` associated to a measure `μ`
on `𝕂(ℝ^d)` (Definition 4.19). -/
def coneCorrelationMeasure {d : ℕ} (μ : Measure (DiscreteRadonCone d)) :
    Measure (FiniteRadonCone d) :=
  μ.bind (coneKernel d)

/-- Defining equation for `coneCorrelationMeasure`. -/
theorem coneCorrelationMeasure_def {d : ℕ} (μ : Measure (DiscreteRadonCone d)) :
    coneCorrelationMeasure μ = μ.bind (coneKernel d) := (rfl)

@[simp, grind =]
theorem coneCorrelationMeasure_apply {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    {A : Set (FiniteRadonCone d)} (hA : MeasurableSet A) :
    coneCorrelationMeasure μ A = ∫⁻ η, coneKernel d η A ∂μ :=
  Measure.bind_apply hA (coneKernel d).aemeasurable

/-- Evaluation of `coneCorrelationMeasure μ` on Borel sets in terms of `conePreKernel`. -/
theorem coneCorrelationMeasure_apply_conePreKernel {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    {A : Set (FiniteRadonCone d)} (hA : MeasurableSet A) :
    coneCorrelationMeasure μ A = ∫⁻ η, conePreKernel A η ∂μ := by
  rw [coneCorrelationMeasure_apply μ hA]
  exact lintegral_congr fun η ↦ coneKernel_apply η hA

/-- Reflection correspondence between cone correlation measures and Plato correlation measures:
`coneCorrelationMeasure μ = (platoCorrMeasure (μ.map ℛ⁻¹)).map ℛ`. -/
theorem coneCorrelationMeasure_eq_map_platoCorrelationMeasure {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) :
    coneCorrelationMeasure μ =
      (platoCorrMeasure (μ.map reflectEquiv.symm)).map reflectFiniteEquiv := by
  ext A hA
  rw [coneCorrelationMeasure_apply μ hA,
    Measure.map_apply measurable_reflectFiniteEquiv hA,
    platoCorrMeasure_apply _ (measurable_reflectFiniteEquiv hA),
    lintegral_map (Kernel.measurable_coe platoKernel (measurable_reflectFiniteEquiv hA))
      measurable_reflectEquiv_symm]
  exact lintegral_congr fun η ↦ coneKernel_apply_eq_platoKernel η hA

/-- Inverse reflection pushforward of `coneCorrelationMeasure μ` to `Π_0(ℝ^d_0 × ℝ^d)`. -/
theorem platoCorrelationMeasure_map_reflectEquiv_symm {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) :
    platoCorrMeasure (μ.map reflectEquiv.symm) =
      (coneCorrelationMeasure μ).map reflectFiniteEquiv.symm := by
  rw [coneCorrelationMeasure_eq_map_platoCorrelationMeasure,
    Measure.map_map measurable_reflectFiniteEquiv_symm measurable_reflectFiniteEquiv,
    show (reflectFiniteEquiv.symm ∘ reflectFiniteEquiv : FinitePlatoSpace d → FinitePlatoSpace d) =
      id from funext reflectFiniteEquiv.symm_apply_apply,
    Measure.map_id]

/-- Image evaluation `coneCorrelationMeasure μ (ℛ '' A) = platoCorrMeasure (μ.map ℛ⁻¹) A` on Borel
sets `A ⊆ Π_0(ℝ^d_0 × ℝ^d)`. -/
theorem coneCorrelationMeasure_image_reflectFiniteEquiv {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) {A : Set (FinitePlatoSpace d)} (hA : MeasurableSet A) :
    coneCorrelationMeasure μ (reflectFiniteEquiv '' A) =
      platoCorrMeasure (μ.map reflectEquiv.symm) A := by
  have himg : MeasurableSet (reflectFiniteEquiv '' A) :=
    reflectFiniteMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hA
  rw [coneCorrelationMeasure_eq_map_platoCorrelationMeasure,
    Measure.map_apply measurable_reflectFiniteEquiv himg,
    preimage_image_eq A reflectFiniteEquiv.injective]

/-- Preimage evaluation `(coneCorrelationMeasure μ) (ℛ⁻¹ ⁻¹' A) = platoCorrMeasure (μ.map ℛ⁻¹) A`
on Borel sets `A ⊆ Π_0(ℝ^d_0 × ℝ^d)`. -/
theorem coneCorrelationMeasure_preimage_reflectFiniteEquiv {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) {A : Set (FinitePlatoSpace d)} (hA : MeasurableSet A) :
    coneCorrelationMeasure μ (reflectFiniteEquiv.symm ⁻¹' A) =
      platoCorrMeasure (μ.map reflectEquiv.symm) A := by
  rw [← reflectFiniteEquiv.image_eq_preimage_symm]
  exact coneCorrelationMeasure_image_reflectFiniteEquiv μ hA

/-- Preimage evaluation `platoCorrMeasure (μ.map ℛ⁻¹) (ℛ ⁻¹' B) = coneCorrelationMeasure μ B`
on Borel sets `B ⊆ 𝕂_0(ℝ^d)`. -/
theorem platoCorrMeasure_preimage_reflectFiniteEquiv {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) {B : Set (FiniteRadonCone d)} (hB : MeasurableSet B) :
    platoCorrMeasure (μ.map reflectEquiv.symm) (reflectFiniteEquiv ⁻¹' B) =
      coneCorrelationMeasure μ B := by
  rw [coneCorrelationMeasure_eq_map_platoCorrelationMeasure,
    Measure.map_apply measurable_reflectFiniteEquiv hB]

/-- Correlation measure of a reflected measure `ν.map reflectToCone` equals the reflected Plato
correlation measure `(platoCorrMeasure ν).map reflectFiniteEquiv`. -/
theorem coneCorrelationMeasure_map_reflectToCone {d : ℕ} (ν : Measure (PlatoSpace d)) :
    coneCorrelationMeasure (ν.map reflectToCone) =
      (platoCorrMeasure ν).map reflectFiniteEquiv := by
  rw [coneCorrelationMeasure_eq_map_platoCorrelationMeasure,
    Measure.map_map measurable_reflectEquiv_symm measurable_reflectToCone,
    show (reflectEquiv.symm ∘ reflectToCone : PlatoSpace d → PlatoSpace d) = id from
      funext reflectEquiv_symm_reflectToCone,
    Measure.map_id]

/-- Lebesgue integration against `coneCorrelationMeasure μ` equals the `μ`-integral of
`kTransformKENN G`. -/
theorem lintegral_coneCorrelationMeasure {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    {G : FiniteRadonCone d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ξ, G ξ ∂(coneCorrelationMeasure μ) = ∫⁻ η, kTransformKENN G η ∂μ := by
  rw [coneCorrelationMeasure_def,
    Measure.lintegral_bind (coneKernel d).aemeasurable hG.aemeasurable]
  exact lintegral_congr fun η ↦ lintegral_coneKernel η hG

/-- Lebesgue integration of `ENNReal.ofReal ∘ G` against `coneCorrelationMeasure μ`. -/
theorem lintegral_ofReal_coneCorrelationMeasure {d : ℕ} (μ : Measure (DiscreteRadonCone d))
    {G : FiniteRadonCone d → ℝ} (hGm : Measurable G) :
    ∫⁻ ξ, ENNReal.ofReal (G ξ) ∂(coneCorrelationMeasure μ) =
      ∫⁻ η, kTransformKENN (fun ξ ↦ ENNReal.ofReal (G ξ)) η ∂μ :=
  lintegral_coneCorrelationMeasure μ hGm.ennreal_ofReal

/-- For a nonnegative measurable function `G : 𝕂_0(ℝ^d) → ℝ`, the `eNorm` Lebesgue integral against
`coneCorrelationMeasure μ` equals `∫⁻ η, kTransformKENN (ENNReal.ofReal ∘ G) η ∂μ`. -/
theorem lintegral_enorm_coneCorrelationMeasure_of_nonneg {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) {G : FiniteRadonCone d → ℝ} (hGm : Measurable G)
    (hG : ∀ ξ, 0 ≤ G ξ) :
    ∫⁻ ξ, ‖G ξ‖ₑ ∂(coneCorrelationMeasure μ) =
      ∫⁻ η, kTransformKENN (fun ξ ↦ ENNReal.ofReal (G ξ)) η ∂μ := by
  simp_rw [Real.eNorm_eq_ofReal (hG _)]
  exact lintegral_ofReal_coneCorrelationMeasure μ hGm

/-- Finite local moments property on `𝕂(ℝ^d)` (Proposition 4.20): for every compact `Λ ⊆ ℝ^d` and
every `N : ℕ`, `∫ |τ(η) ∩ Λ|^N dμ < ∞`. Using `.encard : ℕ∞` coerced to `ℝ≥0∞` faithfully
assigns `∞` whenever `τ(η) ∩ Λ` is infinite. -/
def HasFiniteLocalMomentsK {d : ℕ} (μ : Measure (DiscreteRadonCone d)) : Prop :=
  ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Λ →
    ∀ N : ℕ, ∫⁻ η, ((η.support ∩ Λ).encard : ℝ≥0∞) ^ N ∂μ < ⊤

@[simp, grind =]
theorem hasFiniteLocalMomentsK_iff {d : ℕ} {μ : Measure (DiscreteRadonCone d)} :
    HasFiniteLocalMomentsK μ ↔
      ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Λ →
        ∀ N : ℕ, ∫⁻ η, ((η.support ∩ Λ).encard : ℝ≥0∞) ^ N ∂μ < ⊤ := Iff.rfl

private lemma finSubCone_injective_support_local {d : ℕ} {η : DiscreteRadonCone d}
    {ξ₁ ξ₂ : FinSubCone η} (h : ξ₁.1.support = ξ₂.1.support) : ξ₁ = ξ₂ := by
  refine Subtype.ext (FiniteRadonCone.ext_velAt fun x ↦ ?_)
  by_cases hx : x ∈ ξ₁.1.support
  · rw [ξ₁.2.2 x hx, ξ₂.2.2 x (h ▸ hx)]
  · rw [FiniteRadonCone.velAt_eq_zero_of_notMem hx,
      FiniteRadonCone.velAt_eq_zero_of_notMem (h ▸ hx)]

private def finSubConeOfFinsetLocal {d : ℕ} (η : DiscreteRadonCone d)
    (S : Finset η.support) : FinSubCone η := by
  classical
  let P : Finset (PhaseSpace d) := S.image fun x : η.support ↦ (η.puncturedVelAt x.2, x.1)
  have hpin : ∀ ⦃p₁⦄, p₁ ∈ P → ∀ ⦃p₂⦄, p₂ ∈ P → p₁.2 = p₂.2 → p₁.1 = p₂.1 := by
    rintro p₁ hp₁ p₂ hp₂ hx
    rcases Finset.mem_image.mp hp₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨x₂, -, rfl⟩
    have hx' : x₁ = x₂ := Subtype.ext hx
    subst hx'
    rfl
  refine finSubEquivFinSubCone η ⟨FinitePlatoSpace.ofFinset P hpin, fun p hp ↦ by
    rw [FinitePlatoSpace.pts_ofFinset, Finset.coe_image] at hp
    rcases hp with ⟨x, -, rfl⟩
    exact η.puncturedVelAt_mem_pts x.2⟩

private lemma mem_supportFinset_finSubConeOfFinsetLocal {d : ℕ} (η : DiscreteRadonCone d)
    (S : Finset η.support) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (finSubConeOfFinsetLocal η S).1.supportFinset ↔ ∃ y ∈ S, y.1 = x := by
  classical
  rw [FiniteRadonCone.mem_supportFinset]
  dsimp only [finSubConeOfFinsetLocal]
  rw [val_finSubEquivFinSubCone, support_reflectFiniteEquiv, PlatoSpace.mem_spatialSupport]
  dsimp only
  rw [← FinitePlatoSpace.pts_def, FinitePlatoSpace.pts_ofFinset, Finset.coe_image]
  exact ⟨fun ⟨_, y, hy, hvy⟩ ↦ ⟨y, hy, congrArg Prod.snd hvy⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨η.puncturedVelAt y.2, y, hy, by simp [hyx]⟩⟩

private def finsetEquivFinSubConeLocal {d : ℕ} (η : DiscreteRadonCone d) :
    Finset η.support ≃ FinSubCone η where
  toFun := finSubConeOfFinsetLocal η
  invFun ξ := ξ.1.supportFinset.preimage Subtype.val Subtype.val_injective.injOn
  left_inv S := by
    ext x
    rw [Finset.mem_preimage, mem_supportFinset_finSubConeOfFinsetLocal]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv ξ := by
    refine finSubCone_injective_support_local ?_
    ext x
    rw [← FiniteRadonCone.mem_supportFinset, mem_supportFinset_finSubConeOfFinsetLocal]
    simp only [Finset.mem_preimage, FiniteRadonCone.mem_supportFinset]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, ξ.2.1 hx⟩, hx, rfl⟩⟩

private lemma mem_finsetEquiv_inter_iff {d : ℕ} (η : DiscreteRadonCone d)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) (S : Finset η.support) :
    (finsetEquivFinSubConeLocal η S).1 ∈ coneNPoint d n ∩ coneSupportedIn d Λ ↔
      S.card = n ∧ ∀ x ∈ S, x.1 ∈ Λ := by
  classical
  let ζ := (finsetEquivFinSubConeLocal η S).1
  have hsupp : ζ.supportFinset = S.image Subtype.val := by
    ext x
    rw [Finset.mem_image]
    exact mem_supportFinset_finSubConeOfFinsetLocal η S x
  have hcard : ζ.card = S.card := by
    rw [FiniteRadonCone.card_def, hsupp,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hsub : ζ ∈ coneSupportedIn d Λ ↔ ∀ x ∈ S, x.1 ∈ Λ := by
    rw [mem_coneSupportedIn, ← FiniteRadonCone.coe_supportFinset, hsupp, Finset.coe_image,
      image_subset_iff]
    exact Iff.rfl
  exact ⟨fun ⟨hc, hs⟩ ↦ ⟨hcard.symm.trans (mem_coneNPoint.mp hc), hsub.mp hs⟩,
    fun ⟨hc, hs⟩ ↦ ⟨mem_coneNPoint.mpr (hcard.trans hc), hsub.mpr hs⟩⟩

private lemma coneKernel_eq_tsum_finsetSupport {d : ℕ} (η : DiscreteRadonCone d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛm : MeasurableSet Λ) (n : ℕ) :
    coneKernel d η (coneNPoint d n ∩ coneSupportedIn d Λ) =
      ∑' S : Finset η.support,
        (coneNPoint d n ∩ coneSupportedIn d Λ).indicator
          (1 : FiniteRadonCone d → ℝ≥0∞) (finsetEquivFinSubConeLocal η S).1 := by
  rw [coneKernel_apply η
      ((measurableSet_coneNPoint d n).inter (measurableSet_coneSupportedIn hΛm)),
    conePreKernel_def, kTransformKENN_def, ← (finsetEquivFinSubConeLocal η).tsum_eq]

/-- When `τ(η) ∩ Λ` is finite, `coneKernel d η (𝕂_0^{(n)} ∩ 𝕂_0(Λ))` equals the binomial
coefficient `(|τ(η) ∩ Λ|).choose n`. -/
theorem coneKernel_coneNPoint_inter_coneSupportedIn_of_finite {d : ℕ} (η : DiscreteRadonCone d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛm : MeasurableSet Λ)
    (hfin : (η.support ∩ Λ).Finite) (n : ℕ) :
    coneKernel d η (coneNPoint d n ∩ coneSupportedIn d Λ) =
      (((η.support ∩ Λ).ncard).choose n : ℝ≥0∞) := by
  classical
  rw [coneKernel_eq_tsum_finsetSupport η hΛm n]
  let T : Finset η.support := (hfin.preimage Subtype.val_injective.injOn).toFinset
  have hT_mem : ∀ x : η.support, x ∈ T ↔ x.1 ∈ Λ := fun x ↦ by
    simp [T]
  have hT_card : T.card = (η.support ∩ Λ).ncard := by
    have himg : T.image Subtype.val = hfin.toFinset := by
      ext x
      simp only [Finset.mem_image, Set.Finite.mem_toFinset, mem_inter_iff]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, (hT_mem y).mp hy⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, hx1⟩, (hT_mem ⟨x, hx1⟩).mpr hx2, rfl⟩⟩
    rw [← Finset.card_image_of_injective T Subtype.val_injective, himg,
      ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hmem_iff : ∀ S : Finset η.support,
      (finsetEquivFinSubConeLocal η S).1 ∈ coneNPoint d n ∩ coneSupportedIn d Λ ↔
        S ∈ T.powersetCard n := fun S ↦ by
    rw [mem_finsetEquiv_inter_iff, Finset.mem_powersetCard, Finset.subset_iff, and_comm]
    exact and_congr_left fun _ ↦ forall₂_congr fun x _ ↦ (hT_mem x).symm
  rw [tsum_eq_sum (s := T.powersetCard n) fun S hS ↦
    indicator_of_notMem (mt (hmem_iff S).mp hS) _]
  calc ∑ S ∈ T.powersetCard n,
        (coneNPoint d n ∩ coneSupportedIn d Λ).indicator
          (1 : FiniteRadonCone d → ℝ≥0∞) (finsetEquivFinSubConeLocal η S).1
      = ∑ _S ∈ T.powersetCard n, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun S hS ↦ by simp [(hmem_iff S).mpr hS]
    _ = ((T.powersetCard n).card : ℝ≥0∞) := by simp
    _ = (((η.support ∩ Λ).ncard).choose n : ℝ≥0∞) := by
        rw [Finset.card_powersetCard, hT_card]

/-- When `τ(η) ∩ Λ` is infinite and `1 ≤ n`, `coneKernel d η (𝕂_0^{(n)} ∩ 𝕂_0(Λ)) = ⊤`. -/
theorem coneKernel_coneNPoint_inter_coneSupportedIn_of_infinite {d : ℕ} (η : DiscreteRadonCone d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛm : MeasurableSet Λ)
    (hinf : (η.support ∩ Λ).Infinite) {n : ℕ} (hn : 1 ≤ n) :
    coneKernel d η (coneNPoint d n ∩ coneSupportedIn d Λ) = ⊤ := by
  classical
  rw [coneKernel_eq_tsum_finsetSupport η hΛm n]
  let e : ℕ ↪ ↥(η.support ∩ Λ) := hinf.natEmbedding
  let f : ℕ → Fin n → η.support := fun k i ↦ ⟨(e (k * n + i.1)).1, (e (k * n + i.1)).2.1⟩
  have hf_inj : ∀ k : ℕ, Injective (f k) := fun k i₁ i₂ h ↦ by
    have hv : (f k i₁).1 = (f k i₂).1 := congrArg Subtype.val h
    have he := e.injective (Subtype.ext hv)
    exact Fin.ext (Nat.add_left_cancel he)
  let S : ℕ → Finset η.support := fun k ↦ Finset.univ.image (f k)
  have hS_inj : Injective S := fun k₁ k₂ h ↦ by
    have hmem : f k₁ ⟨0, hn⟩ ∈ S k₂ := by
      rw [← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases Finset.mem_image.mp hmem with ⟨i₂, -, hi₂⟩
    have hv : (f k₂ i₂).1 = (f k₁ ⟨0, hn⟩).1 := congrArg Subtype.val hi₂
    have he : k₂ * n + i₂.1 = k₁ * n + 0 := e.injective (Subtype.ext hv)
    have hdiv := congrArg (· / n) he
    rw [add_zero, mul_comm k₂ n, mul_comm k₁ n, Nat.mul_add_div hn, Nat.mul_div_right k₁ hn,
      Nat.div_eq_of_lt i₂.isLt, add_zero] at hdiv
    exact hdiv.symm
  have hS_mem : ∀ k : ℕ,
      (finsetEquivFinSubConeLocal η (S k)).1 ∈ coneNPoint d n ∩ coneSupportedIn d Λ := fun k ↦ by
    rw [mem_finsetEquiv_inter_iff]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ (hf_inj k), Finset.card_univ, Fintype.card_fin]
    · rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact (e (k * n + i.1)).2.2
  refine eq_top_iff.mpr ?_
  calc ⊤ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ = ∑' k : ℕ, (coneNPoint d n ∩ coneSupportedIn d Λ).indicator
          (1 : FiniteRadonCone d → ℝ≥0∞) (finsetEquivFinSubConeLocal η (S k)).1 :=
        tsum_congr fun k ↦ by simp [hS_mem k]
    _ ≤ ∑' T : Finset η.support,
          (coneNPoint d n ∩ coneSupportedIn d Λ).indicator
            (1 : FiniteRadonCone d → ℝ≥0∞) (finsetEquivFinSubConeLocal η T).1 :=
        tsum_comp_le_tsum_of_injective hS_inj
          (fun T : Finset η.support ↦ (coneNPoint d n ∩ coneSupportedIn d Λ).indicator
            (1 : FiniteRadonCone d → ℝ≥0∞) (finsetEquivFinSubConeLocal η T).1)

/-- On the `0`-point slice `𝕂_0^{(0)} = {0}`, `coneKernel d η (𝕂_0^{(0)} ∩ 𝕂_0(Λ)) = 1` for
every measurable `Λ ⊆ ℝ^d` and every `η ∈ 𝕂(ℝ^d)`. -/
theorem coneKernel_coneNPoint_zero_inter_coneSupportedIn {d : ℕ} (η : DiscreteRadonCone d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛm : MeasurableSet Λ) :
    coneKernel d η (coneNPoint d 0 ∩ coneSupportedIn d Λ) = 1 := by
  classical
  rw [coneKernel_eq_tsum_finsetSupport η hΛm 0,
    tsum_eq_single (∅ : Finset η.support)]
  · have hmem : (finsetEquivFinSubConeLocal η ∅).1 ∈ coneNPoint d 0 ∩ coneSupportedIn d Λ :=
      (mem_finsetEquiv_inter_iff η Λ 0 ∅).mpr ⟨rfl, fun _ h ↦ by simp at h⟩
    rw [indicator_of_mem hmem, Pi.one_apply]
  · intro S hSne
    have hnot : (finsetEquivFinSubConeLocal η S).1 ∉ coneNPoint d 0 ∩ coneSupportedIn d Λ := by
      rw [mem_finsetEquiv_inter_iff]
      exact fun ⟨hc, _⟩ ↦ hSne (Finset.card_eq_zero.mp hc)
    rw [indicator_of_notMem hnot]

/-- Exact formula `|τ(η) ∩ Λ| = 𝒦(𝕂_0^{(1)} ∩ 𝕂_0(Λ), η)` in `ℝ≥0∞` for any measurable `Λ ⊆ ℝ^d`
and `η ∈ 𝕂(ℝ^d)`. -/
theorem encard_inter_eq_coneKernel_one {d : ℕ} (η : DiscreteRadonCone d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛm : MeasurableSet Λ) :
    ((η.support ∩ Λ).encard : ℝ≥0∞) =
      coneKernel d η (coneNPoint d 1 ∩ coneSupportedIn d Λ) := by
  by_cases hfin : (η.support ∩ Λ).Finite
  · rw [coneKernel_coneNPoint_inter_coneSupportedIn_of_finite η hΛm hfin 1,
      Nat.choose_one_right, ← hfin.cast_ncard_eq, ENat.toENNReal_coe]
  · rw [coneKernel_coneNPoint_inter_coneSupportedIn_of_infinite η hΛm hfin le_rfl,
      Set.Infinite.encard_eq hfin, ENat.toENNReal_top]

/-- For every Borel set `Λ ⊆ ℝ^d`, the `ℝ≥0∞`-valued cardinality `η ↦ |τ(η) ∩ Λ|` is Borel
measurable on `𝕂(ℝ^d)`. -/
@[fun_prop]
theorem measurable_toENNReal_encard_inter_cone {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛm : MeasurableSet Λ) :
    Measurable fun η : DiscreteRadonCone d ↦ ((η.support ∩ Λ).encard : ℝ≥0∞) := by
  have heq : (fun η : DiscreteRadonCone d ↦ ((η.support ∩ Λ).encard : ℝ≥0∞)) =
      fun η ↦ coneKernel d η (coneNPoint d 1 ∩ coneSupportedIn d Λ) :=
    funext fun η ↦ encard_inter_eq_coneKernel_one η hΛm
  rw [heq]
  exact Kernel.measurable_coe (coneKernel d)
    ((measurableSet_coneNPoint d 1).inter (measurableSet_coneSupportedIn hΛm))

/-- `HasFiniteLocalMomentsK μ` is equivalent to finiteness of all `∫ |τ(η) ∩ Λ|^N dμ` over all
relatively compact Borel sets `Λ ∈ ℬ_c(ℝ^d)`. -/
theorem hasFiniteLocalMomentsK_iff_relCompact {d : ℕ} {μ : Measure (DiscreteRadonCone d)} :
    HasFiniteLocalMomentsK μ ↔
      ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Λ → IsCompact (closure Λ) →
        ∀ N : ℕ, ∫⁻ η, ((η.support ∩ Λ).encard : ℝ≥0∞) ^ N ∂μ < ⊤ := by
  rw [hasFiniteLocalMomentsK_iff]
  refine ⟨fun h Λ _ hΛc N ↦ ?_, fun h Λ hΛc N ↦
    h Λ hΛc.isClosed.measurableSet (hΛc.isClosed.closure_eq.symm ▸ hΛc) N⟩
  refine (lintegral_mono fun η ↦ ?_).trans_lt (h (closure Λ) hΛc N)
  exact pow_le_pow_left' (ENat.toENNReal_mono
    (Set.encard_le_encard (inter_subset_inter_right _ subset_closure))) N

/-- Every Dirac measure `δ_ξ` concentrated at a finite measure `ξ ∈ 𝕂_0(ℝ^d)` has finite local
moments of all orders. -/
theorem hasFiniteLocalMomentsK_dirac_toCone {d : ℕ} (ξ : FiniteRadonCone d) :
    HasFiniteLocalMomentsK (Measure.dirac ξ.toCone) := by
  intro Λ hΛc N
  have hm : Measurable fun η : DiscreteRadonCone d ↦ ((η.support ∩ Λ).encard : ℝ≥0∞) ^ N :=
    (measurable_toENNReal_encard_inter_cone hΛc.isClosed.measurableSet).pow_const N
  rw [lintegral_dirac' _ hm]
  have hfin : (ξ.toCone.support ∩ Λ).Finite := ξ.finite_support.inter_of_left Λ
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe]
  exact ENNReal.pow_lt_top (ENNReal.natCast_lt_top _)

/-- For every `d > 0`, there exists a probability measure on `𝕂(ℝ^d)` failing
`HasFiniteLocalMomentsK` (namely `δ_η` for the Erratum 4 configuration `η`). -/
theorem exists_probabilityMeasure_not_hasFiniteLocalMomentsK {d : ℕ} (hd : 0 < d) :
    ∃ μ : Measure (DiscreteRadonCone d), IsProbabilityMeasure μ ∧ ¬ HasFiniteLocalMomentsK μ := by
  let η : DiscreteRadonCone d := reflectToCone (errataPlato hd)
  refine ⟨Measure.dirac η, inferInstance, fun hmom ↦ ?_⟩
  have hlt := hmom (Metric.closedBall 0 1) (isCompact_closedBall 0 1) 1
  have hm : Measurable fun ζ : DiscreteRadonCone d ↦
      ((ζ.support ∩ Metric.closedBall 0 1).encard : ℝ≥0∞) ^ 1 :=
    (measurable_toENNReal_encard_inter_cone measurableSet_closedBall).pow_const 1
  rw [lintegral_dirac' _ hm, pow_one] at hlt
  have hinf : (η.support ∩ Metric.closedBall 0 1).Infinite := by
    have hinj : Injective (errataPos hd) := errataPos_injective hd
    refine Set.infinite_of_injective_forall_mem hinj fun k ↦ ⟨?_, ?_⟩
    · rw [DiscreteRadonCone.support_reflectToCone (errataPlato hd),
        PlatoSpace.mem_spatialSupport]
      exact ⟨errataVel hd k, PlatoSpace.pts_def (errataPlato hd) ▸ mem_range_self k⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_errataPos_le_one hd k
  rw [Set.Infinite.encard_eq hinf, ENat.toENNReal_top] at hlt
  exact hlt.ne rfl

private lemma pow_le_const_add_mul_choose_k (k N : ℕ) :
    k ^ N ≤ N ^ N + N ^ N * N.factorial * k.choose N := by
  rcases eq_zero_or_pos N with rfl | hNpos
  · simp
  · by_cases hk : k < N
    · exact (Nat.pow_le_pow_left hk.le N).trans (Nat.le_add_right _ _)
    · push Not at hk
      have hdesc : ∀ m ≤ N, k ^ m ≤ N ^ m * k.descFactorial m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
            intro hmN
            have step1 : k ^ m ≤ N ^ m * k.descFactorial m := ih (Nat.le_of_succ_le hmN)
            have step2 : k ≤ N * (k - m) := by
              set r := k - N
              set s := N - (m + 1)
              have hk_eq : k = m + 1 + s + r := by omega
              have hN_eq : N = m + 1 + s := by omega
              have hkm_eq : k - m = 1 + s + r := by omega
              rw [hkm_eq, hk_eq, hN_eq]
              nlinarith
            calc k ^ (m + 1)
                = k ^ m * k := pow_succ k m
              _ ≤ (N ^ m * k.descFactorial m) * (N * (k - m)) := Nat.mul_le_mul step1 step2
              _ = N ^ (m + 1) * ((k - m) * k.descFactorial m) := by rw [pow_succ]; ring
              _ = N ^ (m + 1) * k.descFactorial (m + 1) := by rw [Nat.descFactorial_succ]
      have hN := hdesc N le_rfl
      rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc] at hN
      exact hN.trans (Nat.le_add_left _ _)

/-- **Proposition 4.20**: for a probability measure `μ` on `𝕂(ℝ^d)`, its
correlation measure `ρ_μ` is locally finite (`ρ_μ ∈ ℳ_lf(𝕂_0(ℝ^d))`) if and only if `μ` has
finite local moments of all orders (`μ ∈ ℳ^1_fm(𝕂(ℝ^d))`). -/
theorem isLocallyFiniteMeasureK0_coneCorrelationMeasure_iff {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) [IsProbabilityMeasure μ] :
    IsLocallyFiniteMeasureK0 (coneCorrelationMeasure μ) ↔ HasFiniteLocalMomentsK μ := by
  rw [isLocallyFiniteMeasureK0_iff, hasFiniteLocalMomentsK_iff]
  constructor
  · intro hρ Λ hΛc N
    have hΛm : MeasurableSet Λ := hΛc.isClosed.measurableSet
    have hΛcl : IsCompact (closure Λ) := hΛc.isClosed.closure_eq.symm ▸ hΛc
    have hρ1 := hρ Λ hΛm hΛcl 1
    rw [coneCorrelationMeasure_apply μ
      ((measurableSet_coneNPoint d 1).inter (measurableSet_coneSupportedIn hΛm))] at hρ1
    have hae_lt : ∀ᵐ η ∂μ, coneKernel d η (coneNPoint d 1 ∩ coneSupportedIn d Λ) < ⊤ :=
      ae_lt_top (Kernel.measurable_coe (coneKernel d)
        ((measurableSet_coneNPoint d 1).inter (measurableSet_coneSupportedIn hΛm))) hρ1.ne
    have hae_fin : ∀ᵐ η ∂μ, (η.support ∩ Λ).Finite := by
      filter_upwards [hae_lt] with η hη
      by_contra hinf
      rw [coneKernel_coneNPoint_inter_coneSupportedIn_of_infinite η hΛm hinf le_rfl] at hη
      exact hη.ne rfl
    rcases eq_zero_or_pos N with rfl | hNpos
    · simp only [pow_zero, lintegral_const, measure_univ, mul_one, ENNReal.one_lt_top]
    · have hmN : MeasurableSet (coneNPoint d N ∩ coneSupportedIn d Λ) :=
        (measurableSet_coneNPoint d N).inter (measurableSet_coneSupportedIn hΛm)
      have hρN := hρ Λ hΛm hΛcl N
      rw [coneCorrelationMeasure_apply μ hmN] at hρN
      have hbound : ∀ᵐ η ∂μ, ((η.support ∩ Λ).encard : ℝ≥0∞) ^ N ≤
          (N ^ N : ℝ≥0∞) + (N ^ N * N.factorial : ℝ≥0∞) *
            coneKernel d η (coneNPoint d N ∩ coneSupportedIn d Λ) := by
        filter_upwards [hae_fin] with η hfin
        rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe,
          coneKernel_coneNPoint_inter_coneSupportedIn_of_finite η hΛm hfin N]
        exact_mod_cast pow_le_const_add_mul_choose_k (η.support ∩ Λ).ncard N
      refine (lintegral_mono_ae hbound).trans_lt ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ (Kernel.measurable_coe (coneKernel d) hmN)]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top (ENNReal.natCast_lt_top N),
        ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top N))
            (ENNReal.natCast_lt_top _)) hρN⟩
  · intro hmom Λ hΛm hΛc m
    rw [coneCorrelationMeasure_apply μ
      ((measurableSet_coneNPoint d m).inter (measurableSet_coneSupportedIn hΛm))]
    have hpoint : ∀ η : DiscreteRadonCone d,
        coneKernel d η (coneNPoint d m ∩ coneSupportedIn d Λ) ≤
          ((η.support ∩ closure Λ).encard : ℝ≥0∞) ^ m := fun η ↦ by
      rcases eq_zero_or_pos m with rfl | hmpos
      · rw [coneKernel_coneNPoint_zero_inter_coneSupportedIn η hΛm, pow_zero]
      · by_cases hfin : (η.support ∩ closure Λ).Finite
        · have hfinΛ : (η.support ∩ Λ).Finite :=
            hfin.subset (inter_subset_inter_right _ subset_closure)
          rw [coneKernel_coneNPoint_inter_coneSupportedIn_of_finite η hΛm hfinΛ m,
            ← hfin.cast_ncard_eq, ENat.toENNReal_coe]
          have hchoose : (η.support ∩ Λ).ncard.choose m ≤ (η.support ∩ closure Λ).ncard ^ m :=
            calc (η.support ∩ Λ).ncard.choose m
                ≤ m.factorial * (η.support ∩ Λ).ncard.choose m :=
                  Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)
              _ = (η.support ∩ Λ).ncard.descFactorial m :=
                  (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
              _ ≤ (η.support ∩ Λ).ncard ^ m := Nat.descFactorial_le_pow _ _
              _ ≤ (η.support ∩ closure Λ).ncard ^ m :=
                  Nat.pow_le_pow_left
                    (Set.ncard_le_ncard (inter_subset_inter_right _ subset_closure) hfin) m
          exact_mod_cast hchoose
        · rw [Set.Infinite.encard_eq hfin, ENat.toENNReal_top, ENNReal.top_pow hmpos.ne']
          exact le_top
    exact (lintegral_mono hpoint).trans_lt (hmom (closure Λ) hΛc m)

/-- Every probability measure `μ ∈ ℳ^1_fm(𝕂(ℝ^d))` has a locally finite correlation measure
`ρ_μ ∈ ℳ_lf(𝕂_0(ℝ^d))`. -/
theorem isLocallyFiniteMeasureK0_coneCorrelationMeasure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} [IsProbabilityMeasure μ]
    (hμ : HasFiniteLocalMomentsK μ) :
    IsLocallyFiniteMeasureK0 (coneCorrelationMeasure μ) :=
  (isLocallyFiniteMeasureK0_coneCorrelationMeasure_iff μ).mpr hμ

/-- Every probability measure `μ ∈ ℳ^1_fm(𝕂(ℝ^d))` has a mark-locally finite correlation measure
`ρ_μ ∈ ℳ_mlf(𝕂_0(ℝ^d))`. -/
theorem isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} [IsProbabilityMeasure μ]
    (hμ : HasFiniteLocalMomentsK μ) :
    IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ) :=
  (isLocallyFiniteMeasureK0_coneCorrelationMeasure hμ).isMarkLocallyFiniteMeasureK0

end CorrelationMeasures

end Papers.arxiv_2212_11902
