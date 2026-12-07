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

public import Papers.arxiv_2212_11902.ConeKTransform

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2212_11902.PlatoCorrelation

/-!
# Operations on the `K`-Transform, Coherent States, and `⋆`-Convolution on `𝕂_0(ℝ^d)`

This module formalizes Section 4.1 (cont.) of *Classical gases with singular densities*
(`arXiv:2212.11902v3`), developing finite submeasures on `𝕂(ℝ^d)`, well-definedness, infinite-
product estimates, measurability, coherent states, difference identities, and `⋆`-convolution for
the cone `K`-transform under standard Lean axioms.

## Main declarations

- `FinSubCone`, `finSubEquivFinSubCone`, `countable_finSubCone`, `kTransformK`, `kTransformKENN`,
  `kTransformK_eq_kTransformPi_unreflectFun`, `kTransformK_reflectFun`
- `summable_norm_velAt_inter`, `multipliable_one_add_norm_velAt`,
  `summable_norm_finSubCone_of_isBoundedLocalSupportK`, `abs_kTransformK_le_tprod`,
  `kTransformK_add`, `measurable_kTransformK`
- `coneCoherentState`, `summable_finSubCone_coneCoherentState`, `kTransformK_coneCoherentState`,
  `isBoundedLocalSupportK_coneCoherentState`, `errata_example4_8_coneCoherentState_not_bdd`
- `shiftConeFun`, `kTransformK_erasePt_sub`, `kTransformK_insertPt_sub`, `starConvK`,
  `starConvKENN`, `threePartitionsCone`, `kTransformK_starConvK`

## Source correspondence

- `main.tex` (`arXiv:2212.11902v3`, Section 4.1, lines 909–998):
  - Definition 4.6 (lines 910–916): `FinSubCone`, `kTransformK`, `kTransformKENN`.
  - Lemma 4.7 (lines 918–936): `abs_kTransformK_le_tprod`, `measurable_kTransformK`.
  - Example 4.8 (lines 939–954): `coneCoherentState`, `kTransformK_coneCoherentState`,
    `isBoundedLocalSupportK_coneCoherentState`, `errata_example4_8_coneCoherentState_not_bdd`.
  - Proposition 4.9 (`\label{ktrf_rel_pi_k}`, lines 959–977):
    `kTransformK_eq_kTransformPi_unreflectFun`, `kTransformK_reflectFun`.
  - Lemma 4.10 (`\label{combi}`, lines 981–998): `shiftConeFun`, `kTransformK_erasePt_sub`,
    `kTransformK_insertPt_sub`, `starConvK`, `kTransformK_starConvK`.

## Formalization Notes

- Example 4.8 (`arXiv:2212.11902v3`, lines 939–954): `e_𝕂^h(φ)` satisfies the uniform bound
  `C` of `IsBoundedLocalSupportK` (`B_ls(𝕂_0)`) when `∀ x, ‖h‖ * |φ x| ≤ 1`, but need not belong
  to `B_ls(𝕂_0)` when `‖h‖ ‖φ‖_∞ > 1`; see `errata_example4_8_coneCoherentState_not_bdd`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped CompactlySupported ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### 1. Finite submeasures `FinSubCone` and the cone `K`-transform (Def. 4.6 & Prop. 4.9) -/

section ConeKTransform

/-- Finite submeasures `ξ ⋐ η` of a discrete vector-valued Radon measure `η ∈ 𝕂(ℝ^d)`
(Definition 4.6). -/
abbrev FinSubCone {d : ℕ} (η : DiscreteRadonCone d) :=
  {ξ : FiniteRadonCone d // ξ.support ⊆ η.support ∧ ∀ x ∈ ξ.support, ξ.velAt x = η.velAt x}

/-- Canonical bijection `FinSub (ℛ⁻¹ η) ≃ FinSubCone η` induced by the reflection mapping. -/
def finSubEquivFinSubCone {d : ℕ} (η : DiscreteRadonCone d) :
    FinSub (reflectEquiv.symm η) ≃ FinSubCone η where
  toFun γ :=
    ⟨reflectFiniteEquiv γ.1, by
      have hsupp : (reflectFiniteEquiv γ.1).support ⊆ η.support := by
        rw [support_reflectFiniteEquiv, DiscreteRadonCone.support_eq_spatialSupport,
          PlatoSpace.spatialSupport_def, PlatoSpace.spatialSupport_def,
          ← FinitePlatoSpace.pts_def]
        exact image_mono γ.2
      refine ⟨hsupp, fun x hx ↦ ?_⟩
      rw [support_reflectFiniteEquiv, PlatoSpace.mem_spatialSupport] at hx
      obtain ⟨v, hv⟩ := hx
      rw [velAt_reflectFiniteEquiv, γ.1.toPlato.velAt_eq_of_mem hv, DiscreteRadonCone.velAt_eq,
        (reflectEquiv.symm η).velAt_eq_of_mem (γ.2 (γ.1.pts_def ▸ hv))]⟩
  invFun ξ :=
    ⟨reflectFiniteEquiv.symm ξ.1, fun p hp ↦ by
      rw [pts_reflectFiniteEquiv_symm] at hp
      have hxξ : p.2 ∈ ξ.1.support := by
        rw [FiniteRadonCone.support_def, DiscreteRadonCone.support_eq_spatialSupport,
          PlatoSpace.mem_spatialSupport]
        exact ⟨p.1, hp⟩
      have hxη := ξ.2.1 hxξ
      have hvel : η.velAt p.2 = p.1.val := by
        rw [← ξ.2.2 p.2 hxξ, FiniteRadonCone.velAt_def, DiscreteRadonCone.velAt_eq,
          (reflectEquiv.symm ξ.1.toCone).velAt_eq_of_mem hp]
      have hp' := η.puncturedVelAt_mem_pts hxη
      rwa [show η.puncturedVelAt hxη = p.1 from PuncturedEuclidean.ext
        (by rw [DiscreteRadonCone.val_puncturedVelAt, hvel])] at hp'⟩
  left_inv γ := Subtype.ext (reflectFiniteEquiv.symm_apply_apply γ.1)
  right_inv ξ := Subtype.ext (reflectFiniteEquiv.apply_symm_apply ξ.1)

@[simp, grind =]
theorem val_finSubEquivFinSubCone {d : ℕ} (η : DiscreteRadonCone d)
    (γ : FinSub (reflectEquiv.symm η)) :
    (finSubEquivFinSubCone η γ).1 = reflectFiniteEquiv γ.1 := (rfl)

@[simp, grind =]
theorem val_finSubEquivFinSubCone_symm {d : ℕ} (η : DiscreteRadonCone d) (ξ : FinSubCone η) :
    ((finSubEquivFinSubCone η).symm ξ).1 = reflectFiniteEquiv.symm ξ.1 := (rfl)

/-- Every discrete vector-valued Radon measure has at most countably many finite submeasures. -/
theorem countable_finSubCone {d : ℕ} (η : DiscreteRadonCone d) : Countable (FinSubCone η) :=
  have := countable_finSub (reflectEquiv.symm η)
  (finSubEquivFinSubCone η).symm.injective.countable

/-- Real-valued `K`-transform `(K_𝕂 G)(η) = ∑_{ξ ⋐ η} G(ξ)` on `𝕂_0(ℝ^d)` (Definition 4.6). -/
def kTransformK {d : ℕ} (G : FiniteRadonCone d → ℝ) (η : DiscreteRadonCone d) : ℝ :=
  ∑' ξ : FinSubCone η, G ξ.1

/-- Defining equation for `kTransformK`. -/
theorem kTransformK_def {d : ℕ} (G : FiniteRadonCone d → ℝ) (η : DiscreteRadonCone d) :
    kTransformK G η = ∑' ξ : FinSubCone η, G ξ.1 := (rfl)

/-- Extended nonnegative `K`-transform on `𝕂_0(ℝ^d)` taking values in `ℝ≥0∞`. -/
def kTransformKENN {d : ℕ} (G : FiniteRadonCone d → ℝ≥0∞) (η : DiscreteRadonCone d) : ℝ≥0∞ :=
  ∑' ξ : FinSubCone η, G ξ.1

/-- Defining equation for `kTransformKENN`. -/
theorem kTransformKENN_def {d : ℕ} (G : FiniteRadonCone d → ℝ≥0∞) (η : DiscreteRadonCone d) :
    kTransformKENN G η = ∑' ξ : FinSubCone η, G ξ.1 := (rfl)

/-- Positivity preservation of `kTransformK`. -/
theorem kTransformK_nonneg {d : ℕ} {G : FiniteRadonCone d → ℝ} (hG : ∀ ξ, 0 ≤ G ξ)
    (η : DiscreteRadonCone d) : 0 ≤ kTransformK G η :=
  tsum_nonneg fun ξ ↦ hG ξ.1

/-- Scalar homogeneity of `kTransformK`. -/
theorem kTransformK_smul {d : ℕ} (G : FiniteRadonCone d → ℝ) (c : ℝ) (η : DiscreteRadonCone d) :
    kTransformK (fun ξ ↦ c * G ξ) η = c * kTransformK G η := by
  rw [kTransformK_def, kTransformK_def, tsum_mul_left]

/-- **Proposition 4.9**: `(K_𝕂 G)(η) = (K_Π (ℛ⁻¹ G))(ℛ⁻¹ η)` for every `G : 𝕂_0 → ℝ` and
`η ∈ 𝕂(ℝ^d)`. -/
theorem kTransformK_eq_kTransformPi_unreflectFun {d : ℕ} (G : FiniteRadonCone d → ℝ)
    (η : DiscreteRadonCone d) :
    kTransformK G η = kTransformPi (unreflectFun G) (reflectEquiv.symm η) := by
  rw [kTransformK_def, kTransformPi_def, ← (finSubEquivFinSubCone η).tsum_eq]
  exact tsum_congr fun γ ↦ by rw [val_finSubEquivFinSubCone, unreflectFun_apply]

/-- Extended nonnegative **Proposition 4.9**:
`kTransformKENN G η = kTransformPiENN (G ∘ reflectFiniteEquiv) (reflectEquiv.symm η)`. -/
theorem kTransformKENN_eq_kTransformPiENN {d : ℕ} (G : FiniteRadonCone d → ℝ≥0∞)
    (η : DiscreteRadonCone d) :
    kTransformKENN G η = kTransformPiENN (G ∘ reflectFiniteEquiv) (reflectEquiv.symm η) := by
  rw [kTransformKENN_def, kTransformPiENN_def, ← (finSubEquivFinSubCone η).tsum_eq]; rfl

/-- Reflection pull-back identity `(K_𝕂 (ℛ F))(ℛ γ) = (K_Π F)(γ)` (Proposition 4.9). -/
theorem kTransformK_reflectFun {d : ℕ} (F : FinitePlatoSpace d → ℝ) (γ : PlatoSpace d) :
    kTransformK (reflectFun F) (reflectToCone γ) = kTransformPi F γ := by
  rw [kTransformK_eq_kTransformPi_unreflectFun, unreflectFun_reflectFun,
    reflectEquiv_symm_reflectToCone]

end ConeKTransform

/-! ### 2. Well-definedness, infinite-product estimate & measurability (Lemma 4.7) -/

section WellDefinedAndMeasurable

private lemma finSubCone_injective_support {d : ℕ} {η : DiscreteRadonCone d}
    {ξ₁ ξ₂ : FinSubCone η} (h : ξ₁.1.support = ξ₂.1.support) : ξ₁ = ξ₂ := by
  refine Subtype.ext (FiniteRadonCone.ext_velAt fun x ↦ ?_)
  by_cases hx : x ∈ ξ₁.1.support
  · rw [ξ₁.2.2 x hx, ξ₂.2.2 x (h ▸ hx)]
  · rw [FiniteRadonCone.velAt_eq_zero_of_notMem hx,
      FiniteRadonCone.velAt_eq_zero_of_notMem (h ▸ hx)]

private lemma prod_le_tprod_of_one_le {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 1 ≤ f i)
    (hm : Multipliable f) (T : Finset ι) : ∏ i ∈ T, f i ≤ ∏' i, f i :=
  ge_of_tendsto hm.hasProd <| by
    rw [SummationFilter.unconditional_filter, eventually_atTop]
    exact ⟨T, fun S hTS ↦
      Finset.prod_le_prod_of_subset_of_one_le₀ hTS (fun i _ ↦ zero_le_one.trans (hf i))
        fun i _ _ ↦ hf i⟩

/-- For any `η ∈ 𝕂(ℝ^d)` and bounded spatial region `Λ ⊆ ℝ^d`, the velocities `‖η({x})‖` are
summable over `x ∈ τ(η) ∩ Λ`. -/
theorem summable_norm_velAt_inter {d : ℕ} (η : DiscreteRadonCone d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) :
    Summable fun x : (η.support ∩ Λ : Set _) ↦ ‖η.velAt x.1‖ := by
  let γ := reflectEquiv.symm η
  have hlt := (isPlatoConfig_iff_isBounded.mp γ.isPlato).2 Λ hΛb
  rw [localVelFunctional_def] at hlt
  let ι : (η.support ∩ Λ : Set _) → γ.toConfig.pts := fun x ↦
    ⟨(η.puncturedVelAt x.2.1, x.1), γ.pts_def ▸ η.puncturedVelAt_mem_pts x.2.1⟩
  have hinj : Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (fun p : γ.toConfig.pts ↦ p.1.2) h)
  have hle : (∑' x : (η.support ∩ Λ : Set _), (‖η.velAt x.1‖₊ : ℝ≥0∞)) ≤
      ∑' p : γ.toConfig.pts, Λ.indicator (fun _ ↦ (‖p.1.1.val‖₊ : ℝ≥0∞)) p.1.2 := by
    refine le_of_eq_of_le (tsum_congr fun x ↦ by simp [ι, x.2.2])
      (tsum_comp_le_tsum_of_injective hinj _)
  exact (ENNReal.summable_toReal (hle.trans_lt hlt).ne).congr fun x ↦ by simp

/-- For any `η ∈ 𝕂(ℝ^d)` and bounded spatial region `Λ ⊆ ℝ^d`, the infinite product
`∏_{x ∈ τ(η) ∩ Λ} (1 + ‖η({x})‖)` converges. -/
theorem multipliable_one_add_norm_velAt {d : ℕ} (η : DiscreteRadonCone d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) :
    Multipliable fun x : (η.support ∩ Λ : Set _) ↦ 1 + ‖η.velAt x.1‖ :=
  Real.multipliable_one_add_of_summable (summable_norm_velAt_inter η hΛb)

/-- The infinite product `∏_{x ∈ τ(η) ∩ Λ} (1 + ‖η({x})‖)` is at least `1`. -/
theorem one_le_tprod_one_add_norm_velAt {d : ℕ} (η : DiscreteRadonCone d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ) :
    1 ≤ ∏' x : (η.support ∩ Λ : Set _), (1 + ‖η.velAt x.1‖) := by
  simpa using prod_le_tprod_of_one_le (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _))
    (multipliable_one_add_norm_velAt η hΛb) ∅

private lemma sum_finSubCone_norm_le_tprod {d : ℕ} {G : FiniteRadonCone d → ℝ} {C : ℝ}
    (hC : 0 < C) {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ)
    (hbd : ∀ ξ : FiniteRadonCone d,
      |G ξ| ≤ C * (coneSupportedIn d Λ).indicator 1 ξ * velNormProd ξ)
    (η : DiscreteRadonCone d) (F : Finset (FinSubCone η)) :
    ∑ ξ ∈ F, ‖G ξ.1‖ ≤ C * ∏' x : (η.support ∩ Λ : Set _), (1 + ‖η.velAt x.1‖) := by
  classical
  let F₀ := F.filter fun ξ : FinSubCone η ↦ ξ.1 ∈ coneSupportedIn d Λ
  let S : FinSubCone η → Finset (η.support ∩ Λ : Set _) := fun ξ ↦
    ξ.1.supportFinset.preimage Subtype.val Subtype.val_injective.injOn
  have hx_iff : ∀ ξ ∈ F₀, ∀ x,
      x ∈ ξ.1.support ↔ ∃ hx : x ∈ η.support ∩ Λ, ⟨x, hx⟩ ∈ S ξ := fun ξ hξ x ↦ by
    rw [← FiniteRadonCone.mem_supportFinset]
    exact ⟨fun hx ↦ have hx' := FiniteRadonCone.mem_supportFinset.mp hx
      ⟨⟨ξ.2.1 hx', mem_coneSupportedIn.mp (Finset.mem_filter.mp hξ).2 hx'⟩,
        Finset.mem_preimage.mpr hx⟩, fun ⟨_, hx⟩ ↦ Finset.mem_preimage.mp hx⟩
  have hS_inj : Set.InjOn S (F₀ : Set (FinSubCone η)) := fun ξ₁ h₁ ξ₂ h₂ heq ↦
    finSubCone_injective_support (by ext x; simp [hx_iff ξ₁ h₁ x, hx_iff ξ₂ h₂ x, heq])
  have hvel : ∀ ξ ∈ F₀, velNormProd ξ.1 = ∏ x ∈ S ξ, ‖η.velAt x.1‖ := fun ξ hξ ↦ by
    rw [velNormProd_def]
    refine (Finset.prod_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_preimage.mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦
        have hx' := FiniteRadonCone.mem_supportFinset.mp hx
        ⟨⟨x, ξ.2.1 hx', mem_coneSupportedIn.mp (Finset.mem_filter.mp hξ).2 hx'⟩,
          Finset.mem_preimage.mpr hx, rfl⟩)
      (fun x hx ↦ by rw [← FiniteRadonCone.velAt_def,
        ξ.2.2 x.1 (FiniteRadonCone.mem_supportFinset.mp (Finset.mem_preimage.mp hx))])).symm
  let T : Finset (η.support ∩ Λ : Set _) := F₀.biUnion S
  have hF_split : ∑ ξ ∈ F, ‖G ξ.1‖ = ∑ ξ ∈ F₀, |G ξ.1| := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    by_cases hξ : ξ.1 ∈ coneSupportedIn d Λ
    · simp [hξ, Real.norm_eq_abs]
    · simp [hξ, abs_nonpos_iff.mp (show |G ξ.1| ≤ 0 by simpa [hξ] using hbd ξ.1)]
  have hle_sum : ∑ ξ ∈ F₀, |G ξ.1| ≤ C * ∑ ξ ∈ F₀, ∏ x ∈ S ξ, ‖η.velAt x.1‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ξ hξ ↦ ?_
    have h1 := hbd ξ.1
    simp only [(Finset.mem_filter.mp hξ).2, indicator_of_mem, Pi.one_apply, mul_one] at h1
    rwa [hvel ξ hξ] at h1
  calc ∑ ξ ∈ F, ‖G ξ.1‖ = ∑ ξ ∈ F₀, |G ξ.1| := hF_split
    _ ≤ C * ∑ ξ ∈ F₀, ∏ x ∈ S ξ, ‖η.velAt x.1‖ := hle_sum
    _ = C * ∑ s ∈ F₀.image S, ∏ x ∈ s, ‖η.velAt x.1‖ := by rw [Finset.sum_image hS_inj]
    _ ≤ C * ∑ s ∈ T.powerset, ∏ x ∈ s, ‖η.velAt x.1‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_)
          fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hC.le
        rcases Finset.mem_image.mp hs with ⟨ξ, hξ, rfl⟩
        exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem S hξ)
    _ = C * ∏ x ∈ T, (1 + ‖η.velAt x.1‖) := by
        congr 1; simpa only [add_comm] using
          (Finset.prod_one_add (f := fun x : (η.support ∩ Λ : Set _) ↦ ‖η.velAt x.1‖) T).symm
    _ ≤ C * ∏' x : (η.support ∩ Λ : Set _), (1 + ‖η.velAt x.1‖) := by
        gcongr; exact prod_le_tprod_of_one_le (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _))
          (multipliable_one_add_norm_velAt η hΛb) T

/-- For `G ∈ B_ls(𝕂_0(ℝ^d))` and `η ∈ 𝕂(ℝ^d)`, the defining submeasure series for `(K_𝕂 G)(η)`
is absolutely summable. -/
theorem summable_norm_finSubCone_of_isBoundedLocalSupportK {d : ℕ} {G : FiniteRadonCone d → ℝ}
    (hG : IsBoundedLocalSupportK G) (η : DiscreteRadonCone d) :
    Summable fun ξ : FinSubCone η ↦ ‖G ξ.1‖ := by
  rcases isBoundedLocalSupportK_iff.mp hG with ⟨_, C, hC, Λ, _, hΛc, hbd⟩
  exact summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (sum_finSubCone_norm_le_tprod hC (hΛc.isBounded.subset subset_closure) hbd η)

/-- **Lemma 4.7** (infinite-product bound): if `|G ξ| ≤ C · 1_{𝕂_0(Λ)}(ξ) ∏_{x ∈ τ(ξ)} ‖v_x‖`
with `C > 0` and bounded `Λ ⊆ ℝ^d`, then
`|(K_𝕂 G)(η)| ≤ C ∏_{x ∈ τ(η) ∩ Λ} (1 + ‖η({x})‖)`. -/
theorem abs_kTransformK_le_tprod {d : ℕ} {G : FiniteRadonCone d → ℝ} {C : ℝ} (hC : 0 < C)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛb : IsBounded Λ)
    (hbd : ∀ ξ : FiniteRadonCone d,
      |G ξ| ≤ C * (coneSupportedIn d Λ).indicator 1 ξ * velNormProd ξ)
    (η : DiscreteRadonCone d) :
    |kTransformK G η| ≤ C * ∏' x : (η.support ∩ Λ : Set _), (1 + ‖η.velAt x.1‖) := by
  have hs : Summable fun ξ : FinSubCone η ↦ ‖G ξ.1‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (sum_finSubCone_norm_le_tprod hC hΛb hbd η)
  rw [kTransformK_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans
    (le_of_tendsto hs.hasSum (Eventually.of_forall (sum_finSubCone_norm_le_tprod hC hΛb hbd η)))

/-- Additivity of `kTransformK` on `B_ls(𝕂_0(ℝ^d))`. -/
theorem kTransformK_add {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : IsBoundedLocalSupportK G₁) (h₂ : IsBoundedLocalSupportK G₂)
    (η : DiscreteRadonCone d) :
    kTransformK (fun ξ ↦ G₁ ξ + G₂ ξ) η = kTransformK G₁ η + kTransformK G₂ η := by
  have hs₁ := (summable_norm_finSubCone_of_isBoundedLocalSupportK h₁ η).of_norm
  have hs₂ := (summable_norm_finSubCone_of_isBoundedLocalSupportK h₂ η).of_norm
  rw [kTransformK_def, kTransformK_def, kTransformK_def, hs₁.tsum_add hs₂]

private lemma measurableSet_card_le_cone (d n : ℕ) :
    MeasurableSet {ζ : FiniteRadonCone d | ζ.card ≤ n} := by
  rw [show {ζ : FiniteRadonCone d | ζ.card ≤ n} =
      ⋃ k ∈ Finset.range (n + 1), coneNPoint d k from by
    ext ζ
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, mem_coneNPoint, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨ζ.card, h, rfl⟩, fun ⟨_, hk, hc⟩ ↦ hc ▸ hk⟩]
  exact Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_coneNPoint d k

/-- **Lemma 4.7** (measurability): for every `G ∈ B_ls(𝕂_0(ℝ^d))`, `K_𝕂 G` is Borel measurable
on `𝕂(ℝ^d)`. -/
@[fun_prop]
theorem measurable_kTransformK {d : ℕ} {G : FiniteRadonCone d → ℝ}
    (hG : IsBoundedLocalSupportK G) : Measurable (kTransformK G) := by
  rcases isBoundedLocalSupportK_iff.mp hG with ⟨hmG, C, hC, Λ, hΛm, hΛc, hbd⟩
  let I : ℕ → Set (PuncturedEuclidean d) := fun n ↦
    {v | 1 / (n + 1 : ℝ) ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ n + 1}
  have hIc : ∀ n, IsCompact (I n) := fun n ↦
    PuncturedEuclidean.isCompact_annulus (one_div_pos.mpr (Nat.cast_add_one_pos n))
  let Gₙ : ℕ → FiniteRadonCone d → ℝ := fun n ξ ↦ G ξ * markIndicatorProd (I n) ξ *
    ({ζ : FiniteRadonCone d | ζ.card ≤ n}.indicator (1 : FiniteRadonCone d → ℝ) ξ)
  have hmGn : ∀ n, Measurable (Gₙ n) := fun n ↦
    (hmG.mul (measurable_markIndicatorProd (hIc n).isClosed.measurableSet)).mul
      (measurable_const.indicator (measurableSet_card_le_cone d n))
  have hcm : ∀ n, IsCompactMarkSupportK (Gₙ n) := fun n ↦ by
    let Cₙ := C * (n + 1 : ℝ) ^ n; have hCₙ : 0 < Cₙ := mul_pos hC (pow_pos (by positivity) n)
    have hbdₙ : ∀ ξ, |Gₙ n ξ| ≤ Cₙ * (coneSupportedIn d Λ).indicator 1 ξ *
        {ζ : FiniteRadonCone d | ζ.card ≤ n}.indicator 1 ξ *
        markIndicatorProd (I n) ξ := fun ξ ↦ by
      by_cases hc : ξ.card ≤ n
      · by_cases hΛ : ξ ∈ coneSupportedIn d Λ
        · by_cases hmark : markIndicatorProd (I n) ξ = 0
          · simp [Gₙ, hmark]
          · have hall : ∀ x : ξ.supportFinset,
                ξ.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2) ∈ I n := fun x ↦ by
              by_contra hnot
              exact hmark (markIndicatorProd_def (I n) ξ ▸
                Finset.prod_eq_zero (Finset.mem_attach _ x) (indicator_of_notMem hnot _))
            have hmark1 : markIndicatorProd (I n) ξ = 1 :=
              markIndicatorProd_def (I n) ξ ▸ Finset.prod_eq_one fun x _ ↦ by simp [hall x]
            have hvel_le : velNormProd ξ ≤ (n + 1 : ℝ) ^ n := by
              rw [velNormProd_def]
              have hle : ∏ x ∈ ξ.supportFinset, ‖ξ.toCone.velAt x‖ ≤
                  ∏ _x ∈ ξ.supportFinset, (n + 1 : ℝ) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x hx ↦ by
                  have hx' : ‖(ξ.velAtPunctured
                      (FiniteRadonCone.mem_supportFinset.mp hx)).val‖ ≤ n + 1 := (hall ⟨x, hx⟩).2
                  rwa [FiniteRadonCone.val_velAtPunctured, FiniteRadonCone.velAt_def] at hx'
              rw [Finset.prod_const, ← FiniteRadonCone.card_def] at hle
              exact hle.trans (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n + 1) hc)
            simp only [Gₙ, hmark1, hc, mem_ofPred_eq, indicator_of_mem, Pi.one_apply, mul_one,
              hΛ, Cₙ]
            exact (by simpa [hΛ] using hbd ξ : |G ξ| ≤ C * velNormProd ξ).trans
              (mul_le_mul_of_nonneg_left hvel_le hC.le)
        · simp [Gₙ, abs_nonpos_iff.mp (by simpa [hΛ] using hbd ξ : |G ξ| ≤ 0), hΛ]
      · simp [Gₙ, hc]
    refine isCompactMarkSupportK_iff.mpr ⟨isBoundedBoundedSupportK_iff.mpr
      ⟨hmGn n, Λ, hΛm, hΛc, n, Cₙ, hCₙ, fun ξ ↦ (hbdₙ ξ).trans ?_⟩,
      I n, hIc n, Λ, hΛm, hΛc, n, Cₙ, hCₙ, hbdₙ⟩
    have hnn : 0 ≤ Cₙ * (coneSupportedIn d Λ).indicator 1 ξ *
        {ζ : FiniteRadonCone d | ζ.card ≤ n}.indicator 1 ξ :=
      mul_nonneg (mul_nonneg hCₙ.le (by by_cases h : ξ ∈ coneSupportedIn d Λ <;> simp [h]))
        (by by_cases h : ξ.card ≤ n <;> simp [h])
    simpa using mul_le_mul_of_nonneg_left (markIndicatorProd_le_one (I n) ξ) hnn
  have hmKn : ∀ n, Measurable (kTransformK (Gₙ n)) := fun n ↦ by
    have hloc : IsLocallySupportedPi (unreflectFun (Gₙ n)) :=
      (isCompactMarkSupportK_iff_isBoundedBoundedSupportPi.mp
        (hcm n)).isBoundedLocalSupportPi.isLocallySupportedPi
    rw [show kTransformK (Gₙ n) = kTransformPi (unreflectFun (Gₙ n)) ∘ reflectEquiv.symm from
      funext fun η ↦ kTransformK_eq_kTransformPi_unreflectFun (Gₙ n) η]
    exact (measurable_kTransformPi hloc).comp measurable_reflectEquiv_symm
  have htend : Tendsto (fun n ↦ kTransformK (Gₙ n)) atTop (𝓝 (kTransformK G)) := by
    rw [tendsto_pi_nhds]; intro η
    have hbound : ∀ n : ℕ, ∀ ξ : FinSubCone η, ‖Gₙ n ξ.1‖ ≤ ‖G ξ.1‖ := fun n ξ ↦ by
      have hm_nn := markIndicatorProd_nonneg (I n) ξ.1
      have hc_nn : 0 ≤ ({ζ : FiniteRadonCone d | ζ.card ≤ n}.indicator
          (1 : FiniteRadonCone d → ℝ) ξ.1) := indicator_nonneg (fun _ _ ↦ zero_le_one) ξ.1
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [Gₙ, abs_mul, abs_of_nonneg hm_nn, abs_of_nonneg hc_nn]
      calc |G ξ.1| * markIndicatorProd (I n) ξ.1 *
            ({ζ : FiniteRadonCone d | ζ.card ≤ n}.indicator 1 ξ.1)
          ≤ |G ξ.1| * 1 * 1 := by
            gcongr; exacts [markIndicatorProd_le_one (I n) ξ.1,
              by by_cases hc : ξ.1.card ≤ n <;> simp [hc]]
        _ = |G ξ.1| := by ring
    have hpt : ∀ ξ : FinSubCone η, Tendsto (fun n ↦ Gₙ n ξ.1) atTop (𝓝 (G ξ.1)) := fun ξ ↦ by
      let M₁ := ξ.1.supportFinset.sup fun x ↦ Nat.ceil ‖ξ.1.velAt x‖
      let M₂ := ξ.1.supportFinset.sup fun x ↦ Nat.ceil ‖ξ.1.velAt x‖⁻¹
      refine tendsto_const_nhds.congr'
        (eventually_atTop.mpr ⟨max ξ.1.card (max M₁ M₂), fun n hn ↦ ?_⟩)
      have hcn : ξ.1.card ≤ n := (le_max_left _ _).trans hn
      have hmark : markIndicatorProd (I n) ξ.1 = 1 := by
        rw [markIndicatorProd_def]; refine Finset.prod_eq_one fun x _ ↦ indicator_of_mem ?_ 1
        have hpos : 0 < ‖ξ.1.velAt x.1‖ := norm_pos_iff.mpr
          ((ξ.1.velAt_ne_zero_iff x.1).mpr (FiniteRadonCone.mem_supportFinset.mp x.2))
        have hm₁ : ‖ξ.1.velAt x.1‖ ≤ n + 1 := (Nat.le_ceil _).trans <| by
          exact_mod_cast ((Finset.le_sup (f := fun y ↦ Nat.ceil ‖ξ.1.velAt y‖) x.2).trans
            ((le_max_left M₁ M₂).trans (le_max_right _ _))).trans (hn.trans (Nat.le_succ n))
        have hm₂ : ‖ξ.1.velAt x.1‖⁻¹ ≤ n + 1 := (Nat.le_ceil _).trans <| by
          exact_mod_cast ((Finset.le_sup (f := fun y ↦ Nat.ceil ‖ξ.1.velAt y‖⁻¹) x.2).trans
            ((le_max_right M₁ M₂).trans (le_max_right _ _))).trans (hn.trans (Nat.le_succ n))
        simpa [I, one_div] using ⟨(inv_le_comm₀ (Nat.cast_add_one_pos n) hpos).mpr hm₂, hm₁⟩
      simp [Gₙ, hmark, hcn]
    exact tendsto_tsum_of_dominated_convergence
      (summable_norm_finSubCone_of_isBoundedLocalSupportK hG η) hpt (Eventually.of_forall hbound)
  exact measurable_of_tendsto_metrizable hmKn htend

end WellDefinedAndMeasurable

/-! ### 3. Coherent states on `𝕂_0(ℝ^d)` (Example 4.8) -/

section CoherentStates

/-- Coherent state `e_𝕂^h(φ)(η) = ∏_{x ∈ τ(η)} ⟨h, v_x⟩ φ(x)` on `𝕂_0(ℝ^d)` (Example 4.8). -/
def coneCoherentState {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : FiniteRadonCone d) : ℝ :=
  ∏ x ∈ η.supportFinset, inner ℝ h (η.velAt x) * φ x

/-- Defining equation for `coneCoherentState`. -/
theorem coneCoherentState_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : FiniteRadonCone d) :
    coneCoherentState h φ η = ∏ x ∈ η.supportFinset, inner ℝ h (η.velAt x) * φ x := (rfl)

@[simp, grind =]
theorem coneCoherentState_zero {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    coneCoherentState h φ 0 = 1 := by simp [coneCoherentState_def]

@[simp, grind =]
theorem coneCoherentState_single {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d)) :
    coneCoherentState h φ (FiniteRadonCone.single v x) =
      inner ℝ h v.val * φ x := by simp [coneCoherentState_def]

/-- Coherent states pull back to Lebesgue–Poisson coherent states under `ℛ⁻¹` (Example 4.8). -/
theorem coneCoherentState_eq_lebesguePoissonExp {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (η : FiniteRadonCone d) :
    coneCoherentState h φ η =
      lebesguePoissonExp (fun p : PhaseSpace d ↦ inner ℝ h p.1.1 * φ p.2)
        (reflectFiniteEquiv.symm η) := by
  rw [coneCoherentState_def, lebesguePoissonExp_def]; simp_rw [FiniteRadonCone.velAt_def]
  exact prod_supportFinset_velAt η fun v x ↦ inner ℝ h v * φ x

/-- Coherent states evaluated at `ℛ γ` agree with `lebesguePoissonExp` (Example 4.8). -/
theorem coneCoherentState_reflectFiniteEquiv {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (γ : FinitePlatoSpace d) :
    coneCoherentState h φ (reflectFiniteEquiv γ) =
      lebesguePoissonExp (fun p : PhaseSpace d ↦ inner ℝ h p.1.1 * φ p.2) γ := by
  rw [coneCoherentState_eq_lebesguePoissonExp, reflectFiniteEquiv.symm_apply_apply]

/-- Continuity of `coneCoherentState h φ` on `𝕂_0(ℝ^d)` for continuous `φ`. -/
@[fun_prop]
theorem continuous_coneCoherentState {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) :
    Continuous (coneCoherentState h φ) := by
  rw [show coneCoherentState h φ =
      lebesguePoissonExp (fun p : PhaseSpace d ↦ inner ℝ h p.1.1 * φ p.2) ∘
        reflectFiniteHomeomorph.symm from
      funext (coneCoherentState_eq_lebesguePoissonExp h φ)]
  exact (continuous_lebesguePoissonExp ((continuous_const.inner
    (PuncturedEuclidean.continuous_val.comp continuous_fst)).mul
    (hφ.comp continuous_snd))).comp reflectFiniteHomeomorph.symm.continuous

/-- Borel measurability of `coneCoherentState h φ` on `𝕂_0(ℝ^d)` for measurable `φ`. -/
@[fun_prop]
theorem measurable_coneCoherentState {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Measurable φ) :
    Measurable (coneCoherentState h φ) := by
  rw [show coneCoherentState h φ =
      lebesguePoissonExp (fun p : PhaseSpace d ↦ inner ℝ h p.1.1 * φ p.2) ∘
        reflectFiniteEquiv.symm from
      funext (coneCoherentState_eq_lebesguePoissonExp h φ)]
  exact (measurable_lebesguePoissonExp ((continuous_const.inner
    (PuncturedEuclidean.continuous_val.comp continuous_fst)).measurable.mul
    (hφ.comp measurable_snd))).comp measurable_reflectFiniteEquiv_symm

/-- **Example 4.8** (sharp boundedness): if `φ ∈ C_c(ℝ^d)` satisfies `∀ x, ‖h‖ * |φ x| ≤ 1`,
then `e_𝕂^h(φ) ∈ B_ls(𝕂_0(ℝ^d))`. -/
theorem isBoundedLocalSupportK_coneCoherentState {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (hφ : ∀ x, ‖h‖ * |φ x| ≤ 1) :
    IsBoundedLocalSupportK (coneCoherentState h φ) := by
  refine isBoundedLocalSupportK_iff.mpr
    ⟨measurable_coneCoherentState h φ.continuous.measurable, 1, zero_lt_one, tsupport φ,
      (isClosed_tsupport φ).measurableSet,
      (isClosed_tsupport φ).closure_eq.symm ▸ φ.hasCompactSupport, fun η ↦ ?_⟩
  by_cases hη : η ∈ coneSupportedIn d (tsupport φ)
  · simp only [hη, indicator_of_mem, Pi.one_apply, one_mul, mul_one,
      coneCoherentState_def, velNormProd_def, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun x _ ↦ ?_
    rw [abs_mul, FiniteRadonCone.velAt_def]
    calc |inner ℝ h (η.toCone.velAt x)| * |φ x|
        ≤ (‖h‖ * ‖η.toCone.velAt x‖) * |φ x| :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm h _) (abs_nonneg _)
      _ = (‖h‖ * |φ x|) * ‖η.toCone.velAt x‖ := by ring
      _ ≤ 1 * ‖η.toCone.velAt x‖ := mul_le_mul_of_nonneg_right (hφ x) (norm_nonneg _)
      _ = ‖η.toCone.velAt x‖ := one_mul _
  · obtain ⟨x, hxη, hxφ⟩ := not_subset.mp fun hsub ↦ hη (mem_coneSupportedIn.mpr hsub)
    have h0 : coneCoherentState h φ η = 0 := coneCoherentState_def h φ η ▸ Finset.prod_eq_zero
      (FiniteRadonCone.mem_supportFinset.mpr hxη)
      (by rw [image_eq_zero_of_notMem_tsupport hxφ, mul_zero])
    simp [h0, indicator_of_notMem hη]

/-- When `d > 0` and `φ` is continuous with `1 < ‖h‖ * |φ x₀|` at some point `x₀`,
`e_𝕂^h(φ) ∉ B_ls(𝕂_0(ℝ^d))`. -/
theorem not_isBoundedLocalSupportK_coneCoherentState_of_one_lt {d : ℕ} (hd : 0 < d)
    {h : EuclideanSpace ℝ (Fin d)} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hcont : Continuous φ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : 1 < ‖h‖ * |φ x₀|) :
    ¬ IsBoundedLocalSupportK (coneCoherentState h φ) := by
  classical
  intro hbd
  rcases isBoundedLocalSupportK_iff.mp hbd with ⟨_, C, hC, Λ, _, _, hle⟩
  have hnorm_ne : ‖h‖ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hx₀; linarith
  have hh0 : h ≠ 0 := norm_ne_zero_iff.mp hnorm_ne
  let v₀ : PuncturedEuclidean d := ⟨‖h‖⁻¹ • h, smul_ne_zero (inv_ne_zero hnorm_ne) hh0⟩
  have hv₀_norm : ‖v₀.val‖ = 1 := by simp [v₀, norm_smul, inv_mul_cancel₀ hnorm_ne]
  have hv₀_inner : inner ℝ h v₀.val = ‖h‖ := by
    simp only [v₀, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul]
  let r : ℝ := (1 + ‖h‖ * |φ x₀|) / 2; have hr1 : 1 < r := by dsimp [r]; linarith
  have hca : ContinuousAt (fun x ↦ ‖h‖ * |φ x|) x₀ :=
    (continuous_const.mul (continuous_abs.comp hcont)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hca
    (‖h‖ * |φ x₀| - r) (sub_pos.mpr (by dsimp [r]; linarith))
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hr1).eventually_gt_atTop C |>.exists
  let u : PinpointedTuple d n :=
    ⟨fun i ↦ (v₀, x₀ + (((i : ℝ) / (n + 1 : ℝ)) * (δ / 2)) •
        EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)), fun i j hij ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) hij
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, mul_one, add_right_inj] at h0
      have hi : (i : ℝ) = (j : ℝ) := by
        have := congrArg (· * (n + 1 : ℝ)) (mul_right_cancel₀ (half_pos hδ).ne' h0)
        rwa [div_mul_cancel₀ _ (by positivity : (n + 1 : ℝ) ≠ 0),
          div_mul_cancel₀ _ (by positivity : (n + 1 : ℝ) ≠ 0)] at this
      exact Fin.ext (by exact_mod_cast hi)⟩
  let η : FiniteRadonCone d := reflectFiniteEquiv (tupleToFinitePlato n u)
  have hvel : velNormProd η = 1 := by
    rw [velNormProd_eq_lebesguePoissonExp, lebesguePoissonExp_def]
    simp only [η, reflectFiniteEquiv.symm_apply_apply, toFinset_tupleToFinitePlato]
    rw [Finset.prod_image fun _ _ _ _ h ↦ u.injective h]
    exact Finset.prod_eq_one fun i _ ↦ by simpa [u] using hv₀_norm
  have hcoh : r ^ n ≤ |coneCoherentState h φ η| := by
    rw [coneCoherentState_reflectFiniteEquiv, lebesguePoissonExp_def,
      toFinset_tupleToFinitePlato, Finset.prod_image fun _ _ _ _ h ↦ u.injective h,
      Finset.abs_prod, show r ^ n = ∏ _i : Fin n, r by simp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (zero_lt_one.trans hr1).le) fun i _ ↦ ?_
    have hdist : dist (u.1 i).2 x₀ < δ := by
      rw [dist_eq_norm, show (u.1 i).2 - x₀ = (((i : ℝ) / (n + 1 : ℝ)) * (δ / 2)) •
          EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) from add_sub_cancel_left _ _,
        norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have hle1 : (i : ℝ) / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
        (by exact_mod_cast le_trans i.isLt.le (Nat.le_succ n))
      linarith [mul_le_mul_of_nonneg_right hle1 (half_pos hδ).le]
    have hball_i := hball hdist; rw [Real.dist_eq, abs_sub_lt_iff] at hball_i
    simpa [u, abs_mul, hv₀_inner, abs_of_pos (norm_pos_iff.mpr hh0)] using
      (show r < ‖h‖ * |φ (u.1 i).2| by linarith).le
  have hbd_η : |coneCoherentState h φ η| ≤ C := by
    have h1 := hle η; rw [hvel, mul_one] at h1
    exact h1.trans (by by_cases hmem : η ∈ coneSupportedIn d Λ <;> simp [hmem, hC.le])
  linarith

/-- Source erratum witness for **Example 4.8** (`arXiv:2212.11902v3`, lines 939–954): for every
`d > 0`, there exist `h ∈ ℝ^d` and `φ ∈ C_c(ℝ^d)` such that `e_𝕂^h(φ) ∉ B_ls(𝕂_0(ℝ^d))`. -/
theorem errata_example4_8_coneCoherentState_not_bdd {d : ℕ} (hd : 0 < d) :
    ∃ (h : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)),
      ¬ IsBoundedLocalSupportK (coneCoherentState h φ) := by
  let h : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  obtain ⟨g, hg1, hgcomp, -, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) isOpen_univ (subset_univ _)
  let φ : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨(2 : ℝ) • g, HasCompactSupport.smul_left hgcomp⟩
  refine ⟨h, φ,
    not_isBoundedLocalSupportK_coneCoherentState_of_one_lt hd φ.continuous (x₀ := 0) ?_⟩
  have hh : ‖h‖ = 1 := by simp [h, PiLp.norm_single]
  have hφ0 : φ 0 = 2 := by
    change (2 : ℝ) * g 0 = 2
    rw [hg1 (Metric.mem_closedBall_self zero_le_one), Pi.one_apply, mul_one]
  rw [hh, hφ0, one_mul]; norm_num

private def finSubConeOfFinset {d : ℕ} (η : DiscreteRadonCone d)
    (S : Finset η.support) : FinSubCone η := by
  classical
  let P : Finset (PhaseSpace d) := S.image fun x : η.support ↦ (η.puncturedVelAt x.2, x.1)
  have hpin : ∀ ⦃p₁⦄, p₁ ∈ P → ∀ ⦃p₂⦄, p₂ ∈ P → p₁.2 = p₂.2 → p₁.1 = p₂.1 := by
    rintro p₁ hp₁ p₂ hp₂ hx
    rcases Finset.mem_image.mp hp₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨x₂, -, rfl⟩
    have hx' : x₁ = x₂ := Subtype.ext hx; subst hx'; rfl
  refine finSubEquivFinSubCone η ⟨FinitePlatoSpace.ofFinset P hpin, fun p hp ↦ by
    rw [FinitePlatoSpace.pts_ofFinset, Finset.coe_image] at hp
    rcases hp with ⟨x, -, rfl⟩; exact η.puncturedVelAt_mem_pts x.2⟩

private lemma supportFinset_finSubConeOfFinset {d : ℕ} (η : DiscreteRadonCone d)
    (S : Finset η.support) :
    (finSubConeOfFinset η S).1.supportFinset = by classical exact S.image Subtype.val := by
  classical
  ext x; rw [FiniteRadonCone.mem_supportFinset, Finset.mem_image]
  dsimp only [finSubConeOfFinset]
  rw [val_finSubEquivFinSubCone, support_reflectFiniteEquiv, PlatoSpace.mem_spatialSupport]
  dsimp only; rw [← FinitePlatoSpace.pts_def, FinitePlatoSpace.pts_ofFinset, Finset.coe_image]
  exact ⟨fun ⟨_, y, hy, hvy⟩ ↦ ⟨y, hy, congrArg Prod.snd hvy⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨η.puncturedVelAt y.2, y, hy, by simp [hyx]⟩⟩

/-- Bijection `Finset η.support ≃ FinSubCone η` selecting finite submeasures by support finset. -/
def finsetSupportEquivFinSubCone {d : ℕ} (η : DiscreteRadonCone d) :
    Finset η.support ≃ FinSubCone η where
  toFun := finSubConeOfFinset η
  invFun ξ := ξ.1.supportFinset.preimage Subtype.val Subtype.val_injective.injOn
  left_inv S := by
    classical ext x; rw [Finset.mem_preimage, supportFinset_finSubConeOfFinset, Finset.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv ξ := by
    classical refine finSubCone_injective_support ?_; ext x
    rw [← FiniteRadonCone.mem_supportFinset, supportFinset_finSubConeOfFinset, Finset.mem_image]
    simp only [Finset.mem_preimage, FiniteRadonCone.mem_supportFinset]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, ξ.2.1 hx⟩, hx, rfl⟩⟩

private lemma coneCoherentState_finsetSupportEquivFinSubCone {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : DiscreteRadonCone d) (S : Finset η.support) :
    coneCoherentState h φ (finsetSupportEquivFinSubCone η S).1 =
      ∏ x ∈ S, inner ℝ h (η.velAt x.1) * φ x.1 := by
  classical change coneCoherentState h φ (finSubConeOfFinset η S).1 = _
  rw [coneCoherentState_def, supportFinset_finSubConeOfFinset,
    Finset.prod_image fun _ _ _ _ heq ↦ Subtype.ext heq]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [(finSubConeOfFinset η S).2.2 x.1 (by
    rw [← FiniteRadonCone.mem_supportFinset, supportFinset_finSubConeOfFinset]
    exact Finset.mem_image_of_mem _ hx)]

private lemma summable_norm_coherent_support {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (η : DiscreteRadonCone d) :
    Summable fun x : η.support ↦ ‖inner ℝ h (η.velAt x.1) * φ x.1‖ := by
  let Λ : Set (EuclideanSpace ℝ (Fin d)) := tsupport φ
  let M : ℝ := ‖φ.toBoundedContinuousFunction‖
  let s : Set η.support := {x | x.1 ∈ Λ}
  let heq : s ≃ (η.support ∩ Λ : Set _) :=
    ⟨fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hind : Summable (s.indicator fun x : η.support ↦ (‖h‖ * M) * ‖η.velAt x.1‖) :=
    summable_subtype_iff_indicator.mp <| heq.summable_iff.mpr
      ((summable_norm_velAt_inter η φ.hasCompactSupport.isBounded).mul_left (‖h‖ * M))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hind
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
    calc |inner ℝ h (η.velAt x.1)| * |φ x.1|
        ≤ (‖h‖ * ‖η.velAt x.1‖) * M := mul_le_mul (abs_real_inner_le_norm h _)
          (φ.toBoundedContinuousFunction.norm_coe_le_norm x.1) (abs_nonneg _) (by positivity)
      _ = (‖h‖ * M) * ‖η.velAt x.1‖ := by ring
  · simp [hx, image_eq_zero_of_notMem_tsupport hx]

/-- Absolute summability of `coneCoherentState h φ` over `FinSubCone η` for every
`φ ∈ C_c(ℝ^d)` (even when `‖h‖ ‖φ‖_∞ > 1`). -/
theorem summable_finSubCone_coneCoherentState {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (η : DiscreteRadonCone d) :
    Summable fun ξ : FinSubCone η ↦ ‖coneCoherentState h φ ξ.1‖ := by
  refine (finsetSupportEquivFinSubCone η).summable_iff.mp <|
    (summable_finsetProd_of_summable_nonneg (fun _ ↦ norm_nonneg _)
      (summable_norm_coherent_support h φ η)).congr fun S ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coneCoherentState_finsetSupportEquivFinSubCone, Real.norm_eq_abs, Finset.abs_prod]; rfl

/-- **Example 4.8**: `(K_𝕂 e_𝕂^h(φ))(η) = ∏_{x ∈ τ(η)} (1 + ⟨h, v_x⟩ φ(x))` for every
`h ∈ ℝ^d`, `φ ∈ C_c(ℝ^d)`, and `η ∈ 𝕂(ℝ^d)`. -/
theorem kTransformK_coneCoherentState {d : ℕ} (h : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (η : DiscreteRadonCone d) :
    kTransformK (coneCoherentState h φ) η =
      ∏' x : η.support, (1 + inner ℝ h (η.velAt x.1) * φ x.1) := by
  rw [kTransformK_def, ← (finsetSupportEquivFinSubCone η).tsum_eq]
  simp_rw [coneCoherentState_finsetSupportEquivFinSubCone]
  exact (tprod_one_add (summable_finsetProd_of_summable_norm
    (summable_norm_coherent_support h φ η))).symm

end CoherentStates

/-! ### 4. Difference identities and `⋆`-convolution on `𝕂_0(ℝ^d)` (Lemma 4.10) -/

section DifferenceAndStarConv

private lemma discreteRadonCone_pts_reflectEquiv_symm_erasePt {d : ℕ} (p : PhaseSpace d)
    (η : DiscreteRadonCone d) :
    (reflectEquiv.symm (η.erasePt p)).pts = (reflectEquiv.symm η).pts \ {p} := by
  obtain ⟨γ, rfl⟩ := reflectToCone_surjective η; simp

private lemma discreteRadonCone_pts_reflectEquiv_symm_insertPt {d : ℕ} {p : PhaseSpace d}
    {η : DiscreteRadonCone d} (hp : p.2 ∉ η.support ∨ p ∈ (reflectEquiv.symm η).pts) :
    (reflectEquiv.symm (η.insertPt hp)).pts = insert p (reflectEquiv.symm η).pts := by
  revert hp; obtain ⟨γ, rfl⟩ := reflectToCone_surjective η; intro hp; simp

private lemma discreteRadonCone_velAt_eq_of_pts_subset {d : ℕ} {η₁ η₂ : DiscreteRadonCone d}
    (hsub : (reflectEquiv.symm η₁).pts ⊆ (reflectEquiv.symm η₂).pts)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ η₁.support) : η₂.velAt x = η₁.velAt x := by
  rw [DiscreteRadonCone.velAt_eq, DiscreteRadonCone.velAt_eq]
  exact (PlatoSpace.velAt_eq_of_mem (hsub (η₁.puncturedVelAt_mem_pts hx))).trans
    (PlatoSpace.velAt_eq_of_mem (η₁.puncturedVelAt_mem_pts hx)).symm

@[simp, grind =]
theorem DiscreteRadonCone.support_insertPt {d : ℕ} {p : PhaseSpace d}
    {η : DiscreteRadonCone d} (hp : p.2 ∉ η.support ∨ p ∈ (reflectEquiv.symm η).pts) :
    (η.insertPt hp).support = insert p.2 η.support := by
  rw [DiscreteRadonCone.support_eq_spatialSupport, DiscreteRadonCone.support_eq_spatialSupport,
    PlatoSpace.spatialSupport_def, PlatoSpace.spatialSupport_def,
    discreteRadonCone_pts_reflectEquiv_symm_insertPt, image_insert_eq]

theorem DiscreteRadonCone.velAt_insertPt_self {d : ℕ} {p : PhaseSpace d}
    {η : DiscreteRadonCone d} (hp : p.2 ∉ η.support ∨ p ∈ (reflectEquiv.symm η).pts) :
    (η.insertPt hp).velAt p.2 = p.1.val := by
  rw [DiscreteRadonCone.velAt_eq]; exact PlatoSpace.velAt_eq_of_mem
    (by rw [discreteRadonCone_pts_reflectEquiv_symm_insertPt]; exact mem_insert _ _)

theorem DiscreteRadonCone.velAt_insertPt_of_ne {d : ℕ} {p : PhaseSpace d}
    {η : DiscreteRadonCone d} (hp : p.2 ∉ η.support ∨ p ∈ (reflectEquiv.symm η).pts)
    {x : EuclideanSpace ℝ (Fin d)} (hne : x ≠ p.2) :
    (η.insertPt hp).velAt x = η.velAt x := by
  by_cases hx : x ∈ η.support
  · exact discreteRadonCone_velAt_eq_of_pts_subset (fun q hq ↦ by
      rw [discreteRadonCone_pts_reflectEquiv_symm_insertPt]; exact mem_insert_of_mem _ hq) hx
  · rw [DiscreteRadonCone.velAt_eq, DiscreteRadonCone.velAt_eq,
      PlatoSpace.velAt_eq_zero_of_notMem (by
        rw [← DiscreteRadonCone.support_eq_spatialSupport, DiscreteRadonCone.support_insertPt,
          mem_insert_iff, not_or]; exact ⟨hne, hx⟩),
      PlatoSpace.velAt_eq_zero_of_notMem (by rwa [← DiscreteRadonCone.support_eq_spatialSupport])]

private lemma discreteRadonCone_support_erasePt_of_mem_pts {d : ℕ} {p : PhaseSpace d}
    {η : DiscreteRadonCone d} (hp : p ∈ (reflectEquiv.symm η).pts) :
    (η.erasePt p).support = η.support \ {p.2} := by
  ext x; simp only [DiscreteRadonCone.support_eq_spatialSupport, PlatoSpace.mem_spatialSupport,
    discreteRadonCone_pts_reflectEquiv_symm_erasePt, Set.mem_sdiff, mem_singleton_iff]
  refine ⟨fun ⟨v, hv, hne⟩ ↦ ⟨⟨v, hv⟩, fun hx ↦ hne (Prod.ext (isPinpointed_iff.mp
      (reflectEquiv.symm η).isPinpointed ((reflectEquiv.symm η).pts_def ▸ hv)
      ((reflectEquiv.symm η).pts_def ▸ hp) hx) hx)⟩,
    fun ⟨⟨v, hv⟩, hne⟩ ↦ ⟨v, hv, fun hvp ↦ hne (congrArg Prod.snd hvp)⟩⟩

theorem DiscreteRadonCone.support_erasePt_puncturedVelAt {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {η : DiscreteRadonCone d} (hx : x ∈ η.support) :
    (η.erasePt (η.puncturedVelAt hx, x)).support = η.support \ {x} :=
  discreteRadonCone_support_erasePt_of_mem_pts (η.puncturedVelAt_mem_pts hx)

theorem DiscreteRadonCone.velAt_erasePt_of_ne {d : ℕ} (p : PhaseSpace d)
    (η : DiscreteRadonCone d) {y : EuclideanSpace ℝ (Fin d)} (hne : y ≠ p.2) :
    (η.erasePt p).velAt y = η.velAt y := by
  by_cases hy : y ∈ η.support
  · refine (discreteRadonCone_velAt_eq_of_pts_subset (fun q hq ↦ by
      rw [discreteRadonCone_pts_reflectEquiv_symm_erasePt] at hq; exact hq.1) ?_).symm
    rw [DiscreteRadonCone.support_eq_spatialSupport, PlatoSpace.mem_spatialSupport]
    exact ⟨η.puncturedVelAt hy, by
      rw [discreteRadonCone_pts_reflectEquiv_symm_erasePt]
      exact ⟨η.puncturedVelAt_mem_pts hy, fun h ↦ hne (congrArg Prod.snd h)⟩⟩
  · rw [DiscreteRadonCone.velAt_eq, DiscreteRadonCone.velAt_eq,
      PlatoSpace.velAt_eq_zero_of_notMem (fun hmem ↦ hy <| by
        rcases PlatoSpace.mem_spatialSupport.mp hmem with ⟨v, hv⟩
        rw [discreteRadonCone_pts_reflectEquiv_symm_erasePt] at hv
        rw [DiscreteRadonCone.support_eq_spatialSupport, PlatoSpace.mem_spatialSupport]
        exact ⟨v, hv.1⟩),
      PlatoSpace.velAt_eq_zero_of_notMem (by rwa [← DiscreteRadonCone.support_eq_spatialSupport])]

theorem DiscreteRadonCone.insertPt_erasePt_puncturedVelAt {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {η : DiscreteRadonCone d} (hx : x ∈ η.support) :
    (η.erasePt (η.puncturedVelAt hx, x)).insertPt (p := (η.puncturedVelAt hx, x))
      (Or.inl (by rw [DiscreteRadonCone.support_erasePt_puncturedVelAt hx]; simp)) = η := by
  refine reflectEquiv.symm.injective (PlatoSpace.ext_pts ?_)
  rw [discreteRadonCone_pts_reflectEquiv_symm_insertPt,
    discreteRadonCone_pts_reflectEquiv_symm_erasePt, insert_sdiff_singleton,
    insert_eq_of_mem (η.puncturedVelAt_mem_pts hx)]

theorem FiniteRadonCone.velNormProd_insertPt {d : ℕ} {p : PhaseSpace d}
    {η : FiniteRadonCone d} (hx : p.2 ∉ η.support) :
    velNormProd (η.insertPt (Or.inl hx)) = ‖p.1.val‖ * velNormProd η := by
  classical
  have hsf : (η.insertPt (Or.inl hx)).supportFinset = insert p.2 η.supportFinset := by
    ext y; simp [FiniteRadonCone.mem_supportFinset, FiniteRadonCone.support_insertPt]
  rw [velNormProd_def, velNormProd_def, hsf,
    Finset.prod_insert (by simpa [FiniteRadonCone.mem_supportFinset] using hx)]
  refine congr_arg₂ (· * ·)
    (by rw [← FiniteRadonCone.velAt_def, FiniteRadonCone.velAt_insertPt_self])
    (Finset.prod_congr rfl fun y hy ↦ ?_)
  rw [← FiniteRadonCone.velAt_def, ← FiniteRadonCone.velAt_def,
    FiniteRadonCone.velAt_insertPt_of_ne (Or.inl hx)
      (fun h ↦ hx (h ▸ FiniteRadonCone.mem_supportFinset.mp hy))]

private lemma finiteRadonCone_support_erasePt {d : ℕ} {p : PhaseSpace d} {ξ : FiniteRadonCone d}
    (hp : p ∈ (reflectFiniteEquiv.symm ξ).pts) : (ξ.erasePt p).support = ξ.support \ {p.2} := by
  rw [FiniteRadonCone.support_def, FiniteRadonCone.toCone_erasePt,
    discreteRadonCone_support_erasePt_of_mem_pts (by rwa [← pts_reflectFiniteEquiv_symm])]; rfl

private lemma finiteRadonCone_erasePt_insertPt {d : ℕ} {p : PhaseSpace d} {ξ : FiniteRadonCone d}
    (hp : p.2 ∉ ξ.support) : (ξ.insertPt (p := p) (Or.inl hp)).erasePt p = ξ := by
  refine reflectFiniteEquiv.symm.injective (FinitePlatoSpace.ext_pts ?_)
  rw [FiniteRadonCone.pts_reflectFiniteEquiv_symm_erasePt,
    FiniteRadonCone.pts_reflectFiniteEquiv_symm_insertPt]
  exact insert_sdiff_self_of_notMem fun h ↦ hp <| by
    rw [FiniteRadonCone.support_def, DiscreteRadonCone.support_eq_spatialSupport,
      PlatoSpace.mem_spatialSupport, ← pts_reflectFiniteEquiv_symm]; exact ⟨p.1, h⟩

private lemma finiteRadonCone_insertPt_erasePt {d : ℕ} {p : PhaseSpace d} {ξ : FiniteRadonCone d}
    (hp : p ∈ (reflectFiniteEquiv.symm ξ).pts) :
    (ξ.erasePt p).insertPt (p := p)
      (Or.inl (by rw [finiteRadonCone_support_erasePt hp]; simp)) = ξ := by
  refine reflectFiniteEquiv.symm.injective (FinitePlatoSpace.ext_pts ?_)
  rw [FiniteRadonCone.pts_reflectFiniteEquiv_symm_insertPt,
    FiniteRadonCone.pts_reflectFiniteEquiv_symm_erasePt, insert_sdiff_singleton,
    insert_eq_of_mem hp]

private lemma finiteRadonCone_velAt_eq_of_pts_subset {d : ℕ} {ξ η : FiniteRadonCone d}
    (hsub : (reflectFiniteEquiv.symm ξ).pts ⊆ (reflectFiniteEquiv.symm η).pts)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ ξ.support) : η.velAt x = ξ.velAt x := by
  rw [FiniteRadonCone.velAt_def, DiscreteRadonCone.velAt_eq, FiniteRadonCone.velAt_def,
    DiscreteRadonCone.velAt_eq, ← toPlato_reflectFiniteEquiv_symm,
    ← toPlato_reflectFiniteEquiv_symm]
  have hp : (ξ.toCone.puncturedVelAt hx, x) ∈ (reflectFiniteEquiv.symm ξ).pts := by
    rw [pts_reflectFiniteEquiv_symm]; exact ξ.toCone.puncturedVelAt_mem_pts hx
  exact (PlatoSpace.velAt_eq_of_mem (by rw [← FinitePlatoSpace.pts_def]; exact hsub hp)).trans
    (PlatoSpace.velAt_eq_of_mem (by rwa [← FinitePlatoSpace.pts_def])).symm

theorem FiniteRadonCone.velAt_window_of_mem {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (η : FiniteRadonCone d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Λ) :
    (η.window Λ).velAt x = η.velAt x := by
  by_cases hxη : x ∈ η.support
  · exact (finiteRadonCone_velAt_eq_of_pts_subset (fun p hp ↦ by
      rw [FiniteRadonCone.reflectFiniteEquiv_symm_window, FinitePlatoSpace.pts_window] at hp
      exact hp.1) (by rw [FiniteRadonCone.support_window]; exact ⟨hxη, hx⟩)).symm
  · rw [FiniteRadonCone.velAt_eq_zero_of_notMem (by
        rw [FiniteRadonCone.support_window]; exact fun h ↦ hxη h.1),
      FiniteRadonCone.velAt_eq_zero_of_notMem hxη]

theorem FiniteRadonCone.velAt_union_left {d : ℕ} {η₁ η₂ : FiniteRadonCone d}
    (h : ∀ x ∈ η₁.support, x ∈ η₂.support → η₁.velAt x = η₂.velAt x)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ η₁.support) : (η₁.union η₂ h).velAt x = η₁.velAt x :=
  finiteRadonCone_velAt_eq_of_pts_subset (fun _ hp ↦ by
    rw [FiniteRadonCone.pts_reflectFiniteEquiv_symm_union]; exact Or.inl hp) hx

theorem FiniteRadonCone.velAt_union_right {d : ℕ} {η₁ η₂ : FiniteRadonCone d}
    (h : ∀ x ∈ η₁.support, x ∈ η₂.support → η₁.velAt x = η₂.velAt x)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ η₂.support) : (η₁.union η₂ h).velAt x = η₂.velAt x :=
  finiteRadonCone_velAt_eq_of_pts_subset (fun _ hp ↦ by
    rw [FiniteRadonCone.pts_reflectFiniteEquiv_symm_union]; exact Or.inr hp) hx

/-- Pointwise shifted function `G(· + v δ_x)` on `𝕂_0(ℝ^d)` (extended by `0` when `x ∈ τ(ξ)`,
Lemma 4.10). -/
def shiftConeFun {d : ℕ} (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d))
    (G : FiniteRadonCone d → ℝ) (ξ : FiniteRadonCone d) : ℝ := by
  classical
  exact if hx : x ∈ ξ.support then 0 else G (ξ.insertPt (p := (v, x)) (Or.inl hx))

theorem shiftConeFun_of_mem {d : ℕ} (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d))
    (G : FiniteRadonCone d → ℝ) {ξ : FiniteRadonCone d} (hx : x ∈ ξ.support) :
    shiftConeFun v x G ξ = 0 := by classical simp [shiftConeFun, hx]

theorem shiftConeFun_of_notMem {d : ℕ} (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d))
    (G : FiniteRadonCone d → ℝ) {ξ : FiniteRadonCone d} (hx : x ∉ ξ.support) :
    shiftConeFun v x G ξ = G (ξ.insertPt (p := (v, x)) (Or.inl hx)) := by
  classical simp [shiftConeFun, hx]

/-- Measurability of `shiftConeFun v x G` for every measurable `G : 𝕂_0(ℝ^d) → ℝ`. -/
@[fun_prop]
theorem measurable_shiftConeFun {d : ℕ} (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d))
    {G : FiniteRadonCone d → ℝ} (hG : Measurable G) :
    Measurable (shiftConeFun v x G) := by
  classical
  rw [show shiftConeFun v x G = (shiftConeFun v x G ∘ reflectFiniteEquiv) ∘
      reflectFiniteEquiv.symm from funext fun ξ ↦ by simp]
  refine Measurable.comp ?_ measurable_reflectFiniteEquiv_symm
  rw [FinitePlatoSpace.measurable_iff_comp_tuple]; intro n s hs
  let U : Set (PinpointedTuple d n) := {u | ∀ i : Fin n, (u.1 i).2 ≠ x}
  have hUo : IsOpen U := by
    rw [show U = ⋂ i : Fin n, {u : PinpointedTuple d n | (u.1 i).2 ≠ x} by ext u; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun
      (continuous_snd.comp ((continuous_apply i).comp continuous_subtype_val)) continuous_const
  let ins : U → PinpointedTuple d (n + 1) := fun u ↦
    ⟨Fin.cons (v, x) u.1.1, fun i j hij ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rfl
      · exact False.elim (u.2 j' (by simpa [Fin.cons_zero, Fin.cons_succ] using hij.symm))
      · exact False.elim (u.2 i' (by simpa [Fin.cons_zero, Fin.cons_succ] using hij))
      · exact congrArg Fin.succ (u.1.2 (by simpa [Fin.cons_succ] using hij))⟩
  have hins : Continuous ins := Continuous.subtype_mk (continuous_pi fun j ↦ Fin.cases
    continuous_const (fun i ↦
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)) j) _
  let mapCone : U → FiniteRadonCone d :=
    fun u ↦ reflectFiniteEquiv (tupleToFinitePlato (n + 1) (ins u))
  have hmap : Measurable mapCone := (continuous_reflectFiniteEquiv.comp
    ((FinitePlatoSpace.continuous_tupleToFinitePlato (n + 1)).comp hins)).measurable
  have hpre : ((shiftConeFun v x G ∘ reflectFiniteEquiv) ∘ tupleToFinitePlato n) ⁻¹' s =
      (Subtype.val '' ((G ∘ mapCone) ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then Uᶜ else ∅) := by
    ext u; simp only [mem_preimage, Function.comp_apply, mem_union, mem_image]
    by_cases hu : u ∈ U
    · have hx_not : x ∉ (reflectFiniteEquiv (tupleToFinitePlato n u)).support := by
        rw [support_reflectFiniteEquiv, PlatoSpace.mem_spatialSupport, ← FinitePlatoSpace.pts_def,
          pts_tupleToFinitePlato]
        rintro ⟨_, i, hi⟩; exact hu i (congrArg Prod.snd hi)
      have heq : (reflectFiniteEquiv (tupleToFinitePlato n u)).insertPt (p := (v, x))
          (Or.inl hx_not) = mapCone ⟨u, hu⟩ := by
        refine reflectFiniteEquiv.symm.injective (FinitePlatoSpace.ext_pts ?_)
        rw [FiniteRadonCone.pts_reflectFiniteEquiv_symm_insertPt,
          reflectFiniteEquiv.symm_apply_apply, reflectFiniteEquiv.symm_apply_apply,
          pts_tupleToFinitePlato, pts_tupleToFinitePlato]
        exact (Fin.range_cons (v, x) u.1).symm
      rw [shiftConeFun_of_notMem v x G hx_not, heq]
      refine ⟨fun hmem ↦ Or.inl ⟨⟨u, hu⟩, hmem, rfl⟩, ?_⟩
      rintro (⟨⟨u', _⟩, hmem, hval⟩ | h0)
      · subst hval; exact hmem
      · by_cases h0s : (0 : ℝ) ∈ s <;> simp [h0s, hu] at h0
    · have hmem : x ∈ (reflectFiniteEquiv (tupleToFinitePlato n u)).support := by
        have hnot : ¬ ∀ i : Fin n, (u.1 i).2 ≠ x := hu
        push Not at hnot; rcases hnot with ⟨i, hi⟩
        rw [support_reflectFiniteEquiv, PlatoSpace.mem_spatialSupport, ← FinitePlatoSpace.pts_def,
          pts_tupleToFinitePlato]
        exact ⟨(u.1 i).1, ⟨i, by simp [← hi]⟩⟩
      rw [shiftConeFun_of_mem v x G hmem]
      by_cases h0s : (0 : ℝ) ∈ s
      · simp [h0s, hu]
      · simp only [h0s, ↓reduceIte, mem_empty_iff_false, or_false]
        exact ⟨False.elim, fun ⟨⟨u', hu'⟩, _, h⟩ ↦ hu (h ▸ hu')⟩
  rw [hpre]; refine MeasurableSet.union
    (hUo.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
      ((hG.comp hmap) hs))
    (by by_cases h0s : (0 : ℝ) ∈ s <;> simp [h0s, hUo.isClosed_compl.measurableSet])

/-- Preservation of `B_ls(𝕂_0(ℝ^d))` under `shiftConeFun v x`. -/
theorem isBoundedLocalSupportK_shiftConeFun {d : ℕ} (v : PuncturedEuclidean d)
    (x : EuclideanSpace ℝ (Fin d)) {G : FiniteRadonCone d → ℝ}
    (hG : IsBoundedLocalSupportK G) : IsBoundedLocalSupportK (shiftConeFun v x G) := by
  rcases isBoundedLocalSupportK_iff.mp hG with ⟨hmG, C, hC, Λ, hΛm, hΛc, hbd⟩
  refine isBoundedLocalSupportK_iff.mpr ⟨measurable_shiftConeFun v x hmG, C * ‖v.val‖,
    mul_pos hC v.norm_pos, Λ, hΛm, hΛc, fun ξ ↦ ?_⟩
  by_cases hx : x ∈ ξ.support
  · rw [shiftConeFun_of_mem v x G hx, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_pos hC v.norm_pos).le
      (by by_cases hΛ : ξ ∈ coneSupportedIn d Λ <;> simp [hΛ])) (velNormProd_pos ξ).le
  · rw [shiftConeFun_of_notMem v x G hx]
    have hind : (coneSupportedIn d Λ).indicator (1 : FiniteRadonCone d → ℝ)
        (ξ.insertPt (p := (v, x)) (Or.inl hx)) ≤
        (coneSupportedIn d Λ).indicator (1 : FiniteRadonCone d → ℝ) ξ := by
      by_cases hΛ : ξ.insertPt (p := (v, x)) (Or.inl hx) ∈ coneSupportedIn d Λ
      · have hξ : ξ ∈ coneSupportedIn d Λ := mem_coneSupportedIn.mpr
          ((subset_insert x ξ.support).trans
            (by simpa [FiniteRadonCone.support_insertPt] using mem_coneSupportedIn.mp hΛ))
        simp [hΛ, hξ]
      · by_cases hξ : ξ ∈ coneSupportedIn d Λ <;> simp [hΛ, hξ]
    calc |G (ξ.insertPt (p := (v, x)) (Or.inl hx))|
        ≤ C * (coneSupportedIn d Λ).indicator 1 (ξ.insertPt (p := (v, x)) (Or.inl hx)) *
            velNormProd (ξ.insertPt (p := (v, x)) (Or.inl hx)) := hbd _
      _ ≤ C * (coneSupportedIn d Λ).indicator 1 ξ * (‖v.val‖ * velNormProd ξ) := by
          rw [FiniteRadonCone.velNormProd_insertPt (p := (v, x)) hx]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hind hC.le)
            (mul_nonneg (norm_nonneg _) (velNormProd_pos ξ).le)
      _ = C * ‖v.val‖ * (coneSupportedIn d Λ).indicator 1 ξ * velNormProd ξ := by ring

private lemma mem_pts_of_finSubCone_insertPt {d : ℕ} (v : PuncturedEuclidean d)
    {x : EuclideanSpace ℝ (Fin d)} {η : DiscreteRadonCone d} (hx : x ∉ η.support)
    {ξ : FinSubCone (η.insertPt (p := (v, x)) (Or.inl hx))} (hxξ : x ∈ ξ.1.support) :
    (v, x) ∈ (reflectFiniteEquiv.symm ξ.1).pts := by
  have hp0 := ξ.1.toCone.puncturedVelAt_mem_pts (FiniteRadonCone.support_def ξ.1 ▸ hxξ)
  rw [← pts_reflectFiniteEquiv_symm] at hp0
  rwa [show ξ.1.toCone.puncturedVelAt (FiniteRadonCone.support_def ξ.1 ▸ hxξ) = v from
    PuncturedEuclidean.ext (by
      rw [DiscreteRadonCone.val_puncturedVelAt, ← FiniteRadonCone.velAt_def, ξ.2.2 x hxξ,
        DiscreteRadonCone.velAt_insertPt_self])] at hp0

private def finSubConeInsertEquiv {d : ℕ} (v : PuncturedEuclidean d)
    {x : EuclideanSpace ℝ (Fin d)} {η : DiscreteRadonCone d} (hx : x ∉ η.support) :
    FinSubCone η ⊕ FinSubCone η ≃ FinSubCone (η.insertPt (p := (v, x)) (Or.inl hx)) where
  toFun s := match s with
    | Sum.inl ζ =>
        ⟨ζ.1, ζ.2.1.trans (by rw [DiscreteRadonCone.support_insertPt]; exact subset_insert _ _),
          fun y hy ↦ by
            have hne : y ≠ x := fun h ↦ hx (h ▸ ζ.2.1 hy)
            rw [ζ.2.2 y hy, DiscreteRadonCone.velAt_insertPt_of_ne _ hne]⟩
    | Sum.inr ζ =>
        have hxζ : x ∉ ζ.1.support := fun h ↦ hx (ζ.2.1 h)
        ⟨ζ.1.insertPt (p := (v, x)) (Or.inl hxζ), by
          rw [FiniteRadonCone.support_insertPt, DiscreteRadonCone.support_insertPt]
          exact insert_subset_insert ζ.2.1, fun y hy ↦ by
          rw [FiniteRadonCone.support_insertPt, mem_insert_iff] at hy
          rcases hy with rfl | hy
          · rw [FiniteRadonCone.velAt_insertPt_self, DiscreteRadonCone.velAt_insertPt_self]
          · have hne : y ≠ x := fun h ↦ hxζ (h ▸ hy)
            rw [FiniteRadonCone.velAt_insertPt_of_ne _ hne, ζ.2.2 y hy,
              DiscreteRadonCone.velAt_insertPt_of_ne _ hne]⟩
  invFun ξ := by
    classical
    exact if hxξ : x ∈ ξ.1.support then
      Sum.inr ⟨ξ.1.erasePt (v, x), by
        have hsupp := finiteRadonCone_support_erasePt (mem_pts_of_finSubCone_insertPt v hx hxξ)
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · rw [hsupp] at hy; have hy' := ξ.2.1 hy.1
          rw [DiscreteRadonCone.support_insertPt, mem_insert_iff] at hy'
          exact hy'.resolve_left hy.2
        · have hy_diff : y ∈ ξ.1.support ∧ y ≠ x := by
            simpa [hsupp, Set.mem_sdiff, mem_singleton_iff] using hy
          rw [FiniteRadonCone.velAt_def, FiniteRadonCone.toCone_erasePt,
            DiscreteRadonCone.velAt_erasePt_of_ne _ _ hy_diff.2, ← FiniteRadonCone.velAt_def,
            ξ.2.2 y hy_diff.1, DiscreteRadonCone.velAt_insertPt_of_ne _ hy_diff.2]⟩
    else
      Sum.inl ⟨ξ.1, fun y hy ↦ by
        have hy' := ξ.2.1 hy
        rw [DiscreteRadonCone.support_insertPt, mem_insert_iff] at hy'
        exact hy'.resolve_left fun (hyx : y = x) ↦ hxξ (hyx ▸ hy), fun y hy ↦ by
        have hne : y ≠ x := fun (hyx : y = x) ↦ hxξ (hyx ▸ hy)
        rw [ξ.2.2 y hy, DiscreteRadonCone.velAt_insertPt_of_ne _ hne]⟩
  left_inv s := by
    classical
    rcases s with ζ | ζ
    · simp [show x ∉ ζ.1.support from fun h ↦ hx (ζ.2.1 h)]
    · have hxζ : x ∉ ζ.1.support := fun h ↦ hx (ζ.2.1 h)
      have hxins : x ∈ (ζ.1.insertPt (p := (v, x)) (Or.inl hxζ)).support := by
        rw [FiniteRadonCone.support_insertPt]; exact mem_insert _ _
      simp only [hxins, ↓reduceDIte]
      exact congrArg Sum.inr (Subtype.ext (finiteRadonCone_erasePt_insertPt hxζ))
  right_inv ξ := by
    classical
    by_cases hxξ : x ∈ ξ.1.support
    · simp only [hxξ, ↓reduceDIte]
      exact Subtype.ext
        (finiteRadonCone_insertPt_erasePt (mem_pts_of_finSubCone_insertPt v hx hxξ))
    · simp [hxξ]

private lemma finSubConeInsertEquiv_inl {d : ℕ} (v : PuncturedEuclidean d)
    {x : EuclideanSpace ℝ (Fin d)} {η : DiscreteRadonCone d} (hx : x ∉ η.support)
    (ζ : FinSubCone η) : (finSubConeInsertEquiv v hx (Sum.inl ζ)).1 = ζ.1 := rfl

private lemma finSubConeInsertEquiv_inr {d : ℕ} (v : PuncturedEuclidean d)
    {x : EuclideanSpace ℝ (Fin d)} {η : DiscreteRadonCone d} (hx : x ∉ η.support)
    (ζ : FinSubCone η) :
    (finSubConeInsertEquiv v hx (Sum.inr ζ)).1 =
      ζ.1.insertPt (p := (v, x)) (Or.inl fun h ↦ hx (ζ.2.1 h)) := rfl

/-- **Lemma 4.10(1b)**: forward difference identity
`(K_𝕂 G)(η + v δ_x) - (K_𝕂 G)(η) = (K_𝕂 G(· + v δ_x))(η)` (`G ∈ B_ls(𝕂_0)`, `x ∉ τ(η)`). -/
theorem kTransformK_insertPt_sub {d : ℕ} {G : FiniteRadonCone d → ℝ}
    (hG : IsBoundedLocalSupportK G) (v : PuncturedEuclidean d)
    {x : EuclideanSpace ℝ (Fin d)} {η : DiscreteRadonCone d} (hx : x ∉ η.support) :
    kTransformK G (η.insertPt (p := (v, x)) (Or.inl hx)) - kTransformK G η =
      kTransformK (shiftConeFun v x G) η := by
  have hs' : Summable fun ξ : FinSubCone (η.insertPt (p := (v, x)) (Or.inl hx)) ↦ G ξ.1 :=
    (summable_norm_finSubCone_of_isBoundedLocalSupportK hG _).of_norm
  let f : FinSubCone η ⊕ FinSubCone η → ℝ := fun s ↦ G (finSubConeInsertEquiv v hx s).1
  have hsum : Summable f := (finSubConeInsertEquiv v hx).summable_iff.mpr hs'
  have htsum : (∑' s, f s) = (∑' ζ, f (Sum.inl ζ)) + ∑' ζ, f (Sum.inr ζ) :=
    Summable.tsum_sum (f := f) (hsum.comp_injective Sum.inl_injective)
      (hsum.comp_injective Sum.inr_injective)
  have hL : (∑' ζ : FinSubCone η, f (Sum.inl ζ)) = kTransformK G η := by
    rw [kTransformK_def]; exact tsum_congr fun ζ ↦ congrArg G (finSubConeInsertEquiv_inl v hx ζ)
  have hR : (∑' ζ : FinSubCone η, f (Sum.inr ζ)) = kTransformK (shiftConeFun v x G) η := by
    rw [kTransformK_def]; refine tsum_congr fun ζ ↦ ?_
    have hxζ : x ∉ ζ.1.support := fun h ↦ hx (ζ.2.1 h)
    dsimp only [f]; rw [finSubConeInsertEquiv_inr v hx ζ, shiftConeFun_of_notMem v x G hxζ]
  rw [kTransformK_def, ← (finSubConeInsertEquiv v hx).tsum_eq]
  change (∑' s, f s) - kTransformK G η = kTransformK (shiftConeFun v x G) η
  rw [htsum, hL, hR]; ring

/-- **Lemma 4.10(1a)**: backward difference identity
`(K_𝕂 G)(η - v_x δ_x) - (K_𝕂 G)(η) = -(K_𝕂 G(· + v_x δ_x))(η - v_x δ_x)`. -/
theorem kTransformK_erasePt_sub {d : ℕ} {G : FiniteRadonCone d → ℝ}
    (hG : IsBoundedLocalSupportK G) {x : EuclideanSpace ℝ (Fin d)}
    {η : DiscreteRadonCone d} (hx : x ∈ η.support) :
    kTransformK G (η.erasePt (η.puncturedVelAt hx, x)) - kTransformK G η =
      -kTransformK (shiftConeFun (η.puncturedVelAt hx) x G)
        (η.erasePt (η.puncturedVelAt hx, x)) := by
  have hnot : x ∉ (η.erasePt (η.puncturedVelAt hx, x)).support := by
    rw [DiscreteRadonCone.support_erasePt_puncturedVelAt hx]; simp
  have hsub := kTransformK_insertPt_sub hG (η.puncturedVelAt hx) hnot
  rw [DiscreteRadonCone.insertPt_erasePt_puncturedVelAt hx] at hsub; linarith

/-- Ordered 3-partitions `𝒫^3_∅(ζ)` of `ζ.supportFinset` into pairwise disjoint parts. -/
def threePartitionsCone {d : ℕ} (ζ : FiniteRadonCone d) :
    Finset (Finset (EuclideanSpace ℝ (Fin d)) × Finset (EuclideanSpace ℝ (Fin d)) ×
      Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact (ζ.supportFinset.powerset ×ˢ ζ.supportFinset.powerset ×ˢ
      ζ.supportFinset.powerset).filter
    fun p ↦ Disjoint p.1 p.2.1 ∧ Disjoint p.1 p.2.2 ∧ Disjoint p.2.1 p.2.2 ∧
      p.1 ∪ p.2.1 ∪ p.2.2 = ζ.supportFinset

/-- Real-valued `⋆`-convolution `(G₁ ⋆ G₂)(ζ)` on `𝕂_0(ℝ^d)` (Lemma 4.10(2)). -/
def starConvK {d : ℕ} (G₁ G₂ : FiniteRadonCone d → ℝ) (ζ : FiniteRadonCone d) : ℝ :=
  ∑ p ∈ threePartitionsCone ζ,
    G₁ (ζ.window ((p.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ p.2.1)) *
      G₂ (ζ.window ((p.2.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ p.2.2))

theorem starConvK_def {d : ℕ} (G₁ G₂ : FiniteRadonCone d → ℝ) (ζ : FiniteRadonCone d) :
    starConvK G₁ G₂ ζ = ∑ p ∈ threePartitionsCone ζ,
      G₁ (ζ.window ((p.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ p.2.1)) *
        G₂ (ζ.window ((p.2.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ p.2.2)) := (rfl)

/-- Extended nonnegative `⋆`-convolution on `𝕂_0(ℝ^d)` taking values in `ℝ≥0∞`. -/
def starConvKENN {d : ℕ} (G₁ G₂ : FiniteRadonCone d → ℝ≥0∞) (ζ : FiniteRadonCone d) : ℝ≥0∞ :=
  ∑ p ∈ threePartitionsCone ζ,
    G₁ (ζ.window ((p.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ p.2.1)) *
      G₂ (ζ.window ((p.2.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ p.2.2))

theorem starConvKENN_def {d : ℕ} (G₁ G₂ : FiniteRadonCone d → ℝ≥0∞) (ζ : FiniteRadonCone d) :
    starConvKENN G₁ G₂ ζ = ∑ p ∈ threePartitionsCone ζ,
      G₁ (ζ.window ((p.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ p.2.1)) *
        G₂ (ζ.window ((p.2.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ p.2.2)) := (rfl)

private def windowFinSubCone {d : ℕ} {η : DiscreteRadonCone d} (ζ : FinSubCone η)
    (S : Set (EuclideanSpace ℝ (Fin d))) : FinSubCone η :=
  ⟨ζ.1.window S, by rw [FiniteRadonCone.support_window]; exact inter_subset_left.trans ζ.2.1,
    fun x hx ↦ by
      rw [FiniteRadonCone.support_window] at hx
      rw [FiniteRadonCone.velAt_window_of_mem _ _ hx.2, ζ.2.2 x hx.1]⟩

private def unionFinSubCone {d : ℕ} {η : DiscreteRadonCone d} (ξ₁ ξ₂ : FinSubCone η) :
    FinSubCone η :=
  ⟨ξ₁.1.union ξ₂.1 (fun x hx₁ hx₂ ↦ (ξ₁.2.2 x hx₁).trans (ξ₂.2.2 x hx₂).symm),
    by rw [FiniteRadonCone.support_union]; exact union_subset ξ₁.2.1 ξ₂.2.1, fun x hx ↦ by
      rw [FiniteRadonCone.support_union, mem_union] at hx
      rcases hx with hx₁ | hx₂
      · rw [FiniteRadonCone.velAt_union_left _ hx₁, ξ₁.2.2 x hx₁]
      · rw [FiniteRadonCone.velAt_union_right _ hx₂, ξ₂.2.2 x hx₂]⟩

/-- Bijection `FinSubCone η × FinSubCone η ≃ Σ ζ : FinSubCone η, threePartitionsCone ζ.1`
identifying pairs of finite submeasures with ordered 3-partitions of their union. -/
def finSubConeProdEquivThreePartitions {d : ℕ} (η : DiscreteRadonCone d) :
    FinSubCone η × FinSubCone η ≃ Σ ζ : FinSubCone η, threePartitionsCone ζ.1 where
  toFun := by
    classical
    refine fun p ↦ ⟨unionFinSubCone p.1 p.2,
      ⟨(p.1.1.supportFinset \ p.2.1.supportFinset, p.1.1.supportFinset ∩ p.2.1.supportFinset,
        p.2.1.supportFinset \ p.1.1.supportFinset), by
        have hsup : (unionFinSubCone p.1 p.2).1.supportFinset =
            p.1.1.supportFinset ∪ p.2.1.supportFinset := by
          ext x; simp [unionFinSubCone, FiniteRadonCone.mem_supportFinset,
            FiniteRadonCone.support_union]
        simp only [threePartitionsCone, Finset.mem_filter, Finset.mem_product,
          Finset.mem_powerset, hsup]
        exact ⟨⟨Finset.sdiff_subset.trans Finset.subset_union_left,
            Finset.inter_subset_left.trans Finset.subset_union_left,
            Finset.sdiff_subset.trans Finset.subset_union_right⟩,
          disjoint_sdiff_self_left.mono_right Finset.inter_subset_right,
          Finset.disjoint_left.mpr fun x h1 h2 ↦
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1,
          disjoint_sdiff_self_right.mono_left Finset.inter_subset_left,
          by rw [Finset.sdiff_union_inter, Finset.union_sdiff_self_eq_union]⟩⟩⟩
  invFun q :=
    (windowFinSubCone q.1 ((q.2.1.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ q.2.1.2.1),
     windowFinSubCone q.1 ((q.2.1.2.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ q.2.1.2.2))
  left_inv p := by
    classical
    refine Prod.ext (finSubCone_injective_support ?_) (finSubCone_injective_support ?_)
    · simp only [windowFinSubCone, unionFinSubCone, FiniteRadonCone.support_window,
        FiniteRadonCone.support_union, ← Finset.coe_union, Finset.sdiff_union_inter,
        FiniteRadonCone.coe_supportFinset]
      exact inter_eq_right.mpr subset_union_left
    · simp only [windowFinSubCone, unionFinSubCone, FiniteRadonCone.support_window,
        FiniteRadonCone.support_union, ← Finset.coe_union]
      rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter,
        FiniteRadonCone.coe_supportFinset]
      exact inter_eq_right.mpr subset_union_right
  right_inv q := by
    classical
    rcases q with ⟨ζ, ⟨⟨S₁, S₂, S₃⟩, hp⟩⟩
    have hp' := hp
    simp only [threePartitionsCone, Finset.mem_filter, Finset.mem_product,
      Finset.mem_powerset] at hp'
    rcases hp' with ⟨⟨h1, h2, h3⟩, hd12, hd13, hd23, hun⟩
    let ξ₁ := windowFinSubCone ζ ((S₁ : Set (EuclideanSpace ℝ (Fin d))) ∪ S₂)
    let ξ₂ := windowFinSubCone ζ ((S₂ : Set (EuclideanSpace ℝ (Fin d))) ∪ S₃)
    have hζeq : unionFinSubCone ξ₁ ξ₂ = ζ := by
      refine finSubCone_injective_support ?_
      simp only [unionFinSubCone, ξ₁, ξ₂, windowFinSubCone, FiniteRadonCone.support_union,
        FiniteRadonCone.support_window]
      rw [← inter_union_distrib_left, ← Finset.coe_union, ← Finset.coe_union, ← Finset.coe_union,
        show (S₁ ∪ S₂) ∪ (S₂ ∪ S₃) = S₁ ∪ S₂ ∪ S₃ by ext x; simp only [Finset.mem_union]; tauto,
        hun, FiniteRadonCone.coe_supportFinset, inter_self]
    have hwinS : ∀ A B : Finset (EuclideanSpace ℝ (Fin d)),
        A ⊆ ζ.1.supportFinset → B ⊆ ζ.1.supportFinset →
        (windowFinSubCone ζ ((A : Set _) ∪ B)).1.supportFinset = A ∪ B := fun A B hA hB ↦ by
      ext x; simp only [windowFinSubCone, FiniteRadonCone.mem_supportFinset,
        FiniteRadonCone.support_window, mem_inter_iff, mem_union, Finset.mem_coe,
        Finset.mem_union]
      exact ⟨And.right, fun hx ↦
        ⟨FiniteRadonCone.mem_supportFinset.mp (hx.elim (fun h ↦ hA h) (fun h ↦ hB h)), hx⟩⟩
    have hS12 : ξ₁.1.supportFinset = S₁ ∪ S₂ := hwinS S₁ S₂ h1 h2
    have hS23 : ξ₂.1.supportFinset = S₂ ∪ S₃ := hwinS S₂ S₃ h2 h3
    have hsigma : ∀ (ζ' : FinSubCone η) (_ : ζ' = ζ)
        (hm' : (ξ₁.1.supportFinset \ ξ₂.1.supportFinset, ξ₁.1.supportFinset ∩ ξ₂.1.supportFinset,
          ξ₂.1.supportFinset \ ξ₁.1.supportFinset) ∈ threePartitionsCone ζ'.1),
        (⟨ζ', ⟨_, hm'⟩⟩ : Σ z : FinSubCone η, threePartitionsCone z.1) =
          ⟨ζ, ⟨(S₁, S₂, S₃), hp⟩⟩ := fun ζ' hζ hm' ↦ by
      subst hζ; refine congrArg (Sigma.mk ζ') (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
        · dsimp only; rw [hS12, hS23]; ext x
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
          have h12 : x ∈ S₁ → x ∉ S₂ := fun h ↦ Finset.disjoint_left.mp hd12 h
          have h13 : x ∈ S₁ → x ∉ S₃ := fun h ↦ Finset.disjoint_left.mp hd13 h
          have h23 : x ∈ S₂ → x ∉ S₃ := fun h ↦ Finset.disjoint_left.mp hd23 h
          tauto
    exact hsigma _ hζeq _

private abbrev starConvTerm {d : ℕ} {β : Type*} [Mul β] (G₁ G₂ : FiniteRadonCone d → β)
    {η : DiscreteRadonCone d} (q : Σ ζ : FinSubCone η, threePartitionsCone ζ.1) : β :=
  G₁ (q.1.1.window ((q.2.1.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ q.2.1.2.1)) *
    G₂ (q.1.1.window ((q.2.1.2.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ q.2.1.2.2))

private lemma finSubConeProdEquivThreePartitions_symm_fst {d : ℕ} (η : DiscreteRadonCone d)
    (q : Σ ζ : FinSubCone η, threePartitionsCone ζ.1) :
    ((finSubConeProdEquivThreePartitions η).symm q).1.1 =
      q.1.1.window ((q.2.1.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ q.2.1.2.1) := rfl

private lemma finSubConeProdEquivThreePartitions_symm_snd {d : ℕ} (η : DiscreteRadonCone d)
    (q : Σ ζ : FinSubCone η, threePartitionsCone ζ.1) :
    ((finSubConeProdEquivThreePartitions η).symm q).2.1 =
      q.1.1.window ((q.2.1.2.1 : Set (EuclideanSpace ℝ (Fin d))) ∪ q.2.1.2.2) := rfl

private lemma starConv_term_finSubConeProdEquiv {d : ℕ} {β : Type*} [Mul β]
    (G₁ G₂ : FiniteRadonCone d → β) (η : DiscreteRadonCone d) (p : FinSubCone η × FinSubCone η) :
    starConvTerm G₁ G₂ (finSubConeProdEquivThreePartitions η p) = G₁ p.1.1 * G₂ p.2.1 := by
  have heq := Equiv.symm_apply_apply (finSubConeProdEquivThreePartitions η) p
  dsimp only [starConvTerm]
  rw [← finSubConeProdEquivThreePartitions_symm_fst,
    ← finSubConeProdEquivThreePartitions_symm_snd, heq]

/-- Extended nonnegative multiplicativity `K_𝕂(G₁ ⋆ G₂) = K_𝕂 G₁ · K_𝕂 G₂`. -/
theorem kTransformKENN_starConvKENN {d : ℕ} (G₁ G₂ : FiniteRadonCone d → ℝ≥0∞)
    (η : DiscreteRadonCone d) :
    kTransformKENN (starConvKENN G₁ G₂) η = kTransformKENN G₁ η * kTransformKENN G₂ η := by
  rw [kTransformKENN_def, kTransformKENN_def, kTransformKENN_def, ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← tsum_prod' (f := fun p : FinSubCone η × FinSubCone η ↦ G₁ p.1.1 * G₂ p.2.1)]
  have hprod_eq : (∑' p : FinSubCone η × FinSubCone η, G₁ p.1.1 * G₂ p.2.1) =
      ∑' q : (Σ ζ : FinSubCone η, threePartitionsCone ζ.1), starConvTerm G₁ G₂ q := by
    rw [← (finSubConeProdEquivThreePartitions η).tsum_eq]
    exact tsum_congr fun p ↦ (starConv_term_finSubConeProdEquiv G₁ G₂ η p).symm
  rw [hprod_eq, tsum_sigma']
  refine tsum_congr fun ζ ↦ ?_; rw [tsum_fintype, starConvKENN_def]
  exact (Finset.sum_coe_sort (threePartitionsCone ζ.1) fun p ↦
    G₁ (ζ.1.window ((p.1 : Set _) ∪ p.2.1)) * G₂ (ζ.1.window ((p.2.1 : Set _) ∪ p.2.2))).symm

/-- Absolute summability of `starConvK G₁ G₂` over `FinSubCone η` for `G₁, G₂ ∈ B_ls(𝕂_0)`. -/
theorem summable_norm_finSubCone_starConvK {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : IsBoundedLocalSupportK G₁) (h₂ : IsBoundedLocalSupportK G₂)
    (η : DiscreteRadonCone d) : Summable fun ζ : FinSubCone η ↦ ‖starConvK G₁ G₂ ζ.1‖ := by
  have hprod : Summable fun p : FinSubCone η × FinSubCone η ↦ ‖G₁ p.1.1 * G₂ p.2.1‖ := by
    simpa [norm_mul] using (summable_norm_finSubCone_of_isBoundedLocalSupportK h₁ η).mul_of_nonneg
      (summable_norm_finSubCone_of_isBoundedLocalSupportK h₂ η)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hsig_norm : Summable fun q ↦ ‖starConvTerm G₁ G₂ q‖ :=
    (finSubConeProdEquivThreePartitions η).summable_iff.mp <| hprod.congr fun p ↦ by
      dsimp only [Function.comp_apply]; rw [starConv_term_finSubConeProdEquiv]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ζ ↦ ?_)
    ((summable_sigma_of_nonneg (fun q ↦ norm_nonneg (starConvTerm G₁ G₂ q))).mp hsig_norm).2
  rw [starConvK_def]; refine (norm_sum_le _ _).trans_eq ?_; rw [tsum_fintype]
  exact (Finset.sum_coe_sort (threePartitionsCone ζ.1) fun p ↦
    ‖G₁ (ζ.1.window ((p.1 : Set _) ∪ p.2.1)) * G₂ (ζ.1.window ((p.2.1 : Set _) ∪ p.2.2))‖).symm

private lemma kTransformK_starConvK_of_summable {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    {η : DiscreteRadonCone d}
    (hs₁ : Summable fun ξ : FinSubCone η ↦ ‖G₁ ξ.1‖)
    (hs₂ : Summable fun ξ : FinSubCone η ↦ ‖G₂ ξ.1‖) :
    kTransformK (starConvK G₁ G₂) η = kTransformK G₁ η * kTransformK G₂ η := by
  have hsig : Summable (starConvTerm G₁ G₂ (η := η)) :=
    (finSubConeProdEquivThreePartitions η).summable_iff.mp <|
      (summable_mul_of_summable_norm hs₁ hs₂).congr fun p ↦ by
        dsimp only [Function.comp_apply]; rw [starConv_term_finSubConeProdEquiv]
  rw [kTransformK_def, kTransformK_def, kTransformK_def, tsum_mul_tsum_of_summable_norm hs₁ hs₂]
  have hprod_eq : (∑' p : FinSubCone η × FinSubCone η, G₁ p.1.1 * G₂ p.2.1) =
      ∑' q : (Σ ζ : FinSubCone η, threePartitionsCone ζ.1), starConvTerm G₁ G₂ q := by
    rw [← (finSubConeProdEquivThreePartitions η).tsum_eq]
    exact tsum_congr fun p ↦ (starConv_term_finSubConeProdEquiv G₁ G₂ η p).symm
  rw [hprod_eq, hsig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun ζ ↦ ?_; rw [tsum_fintype, starConvK_def]
  exact (Finset.sum_coe_sort (threePartitionsCone ζ.1) fun p ↦
    G₁ (ζ.1.window ((p.1 : Set _) ∪ p.2.1)) * G₂ (ζ.1.window ((p.2.1 : Set _) ∪ p.2.2))).symm

/-- **Lemma 4.10(2)**: `K_𝕂(G₁ ⋆ G₂)(η) = (K_𝕂 G₁)(η) · (K_𝕂 G₂)(η)` for all
`G₁, G₂ ∈ B_ls(𝕂_0(ℝ^d))` and `η ∈ 𝕂(ℝ^d)`. -/
theorem kTransformK_starConvK {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : IsBoundedLocalSupportK G₁) (h₂ : IsBoundedLocalSupportK G₂)
    (η : DiscreteRadonCone d) :
    kTransformK (starConvK G₁ G₂) η = kTransformK G₁ η * kTransformK G₂ η :=
  kTransformK_starConvK_of_summable (summable_norm_finSubCone_of_isBoundedLocalSupportK h₁ η)
    (summable_norm_finSubCone_of_isBoundedLocalSupportK h₂ η)

/-- Reflection correspondence `(G₁ ⋆ G₂)(ℛ γ) = ((ℛ⁻¹ G₁) ⋆ (ℛ⁻¹ G₂))(γ)`. -/
theorem starConvK_reflectFiniteEquiv {d : ℕ} (G₁ G₂ : FiniteRadonCone d → ℝ)
    (γ : FinitePlatoSpace d) :
    starConvK G₁ G₂ (reflectFiniteEquiv γ) =
      starConvPi (unreflectFun G₁) (unreflectFun G₂) γ := by
  classical
  let trunc (F : FinitePlatoSpace d → ℝ) (ξ : FinitePlatoSpace d) : ℝ :=
    ∑ s ∈ γ.toFinset.powerset,
      ({γ.window (s : Set (PhaseSpace d))} : Set (FinitePlatoSpace d)).indicator
        (fun _ ↦ F (γ.window (s : Set (PhaseSpace d)))) ξ
  have htrunc_notMem : ∀ F {ξ}, ξ ∉ platoSupportedIn d γ.pts → trunc F ξ = 0 := fun F _ hξ ↦
    Finset.sum_eq_zero fun _ _ ↦ indicator_of_notMem (fun hmem ↦ hξ <| by
      rw [mem_singleton_iff.mp hmem, mem_platoSupportedIn, FinitePlatoSpace.pts_window]
      exact inter_subset_left) _
  have htrunc_eq : ∀ F {ξ}, ξ.pts ⊆ γ.pts → trunc F ξ = F ξ := fun F ξ hξ ↦ by
    have hs : ξ.toFinset ∈ γ.toFinset.powerset := Finset.mem_powerset.mpr fun p hp ↦
      FinitePlatoSpace.mem_toFinset.mpr (hξ (FinitePlatoSpace.mem_toFinset.mp hp))
    have hwin : γ.window (ξ.toFinset : Set (PhaseSpace d)) = ξ := FinitePlatoSpace.ext_pts
      (by rw [FinitePlatoSpace.pts_window, FinitePlatoSpace.coe_toFinset, inter_eq_right.mpr hξ])
    rw [show trunc F ξ = ∑ s ∈ γ.toFinset.powerset, _ from rfl,
      Finset.sum_eq_single ξ.toFinset (fun t ht hne ↦ indicator_of_notMem (fun hmem ↦ hne <| by
        rw [mem_singleton_iff.mp hmem,
          FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp ht)]) _)
      (fun h ↦ False.elim (h hs)), indicator_of_mem (mem_singleton_iff.mpr hwin.symm), hwin]
  have hfin : γ.pts.Finite := FinitePlatoSpace.pts_def γ ▸ γ.finite_pts
  have hloc : ∀ F, IsLocallySupportedPi (trunc F) := fun F ↦ isLocallySupportedPi_iff.mpr
    ⟨Finset.measurable_sum _ fun _ _ ↦
        measurable_const.indicator isClosed_singleton.measurableSet,
      γ.pts, hfin.isClosed.measurableSet, hfin.isClosed.closure_eq.symm ▸ hfin.isCompact,
      fun _ hξ ↦ htrunc_notMem F hξ⟩
  let F₁ := trunc (unreflectFun G₁); let F₂ := trunc (unreflectFun G₂)
  have hstar_trunc : starConvPi F₁ F₂ γ = starConvPi (unreflectFun G₁) (unreflectFun G₂) γ := by
    rw [starConvPi_eq_three_partitions, starConvPi_eq_three_partitions]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only [F₁, F₂]
    rw [htrunc_eq _ (by rw [FinitePlatoSpace.pts_window]; exact inter_subset_left),
      htrunc_eq _ (by rw [FinitePlatoSpace.pts_window]; exact inter_subset_left)]
  have hk_win : ∀ s ∈ γ.toFinset.powerset,
      kTransformPi (starConvPi F₁ F₂) (γ.toPlato.window (s : Set (PhaseSpace d))) =
        kTransformPi (fun ζ ↦ starConvK G₁ G₂ (reflectFiniteEquiv ζ))
          (γ.toPlato.window (s : Set (PhaseSpace d))) := fun s _ ↦ by
    let η := γ.window (s : Set (PhaseSpace d))
    have hη_sub : η.pts ⊆ γ.pts := by rw [FinitePlatoSpace.pts_window]; exact inter_subset_left
    have : Finite (reflectFiniteEquiv η).toCone.support :=
      (reflectFiniteEquiv η).finite_support.to_subtype
    have hfinSub : Finite (FinSubCone (reflectFiniteEquiv η).toCone) :=
      Finite.of_equiv _ (finsetSupportEquivFinSubCone _)
    have hkG : ∀ G : FiniteRadonCone d → ℝ, kTransformPi (trunc (unreflectFun G)) η.toPlato =
        kTransformK G (reflectFiniteEquiv η).toCone := fun G ↦ by
      have hpi : kTransformPi (trunc (unreflectFun G)) η.toPlato =
          kTransformPi (unreflectFun G) η.toPlato := by
        rw [kTransformPi_def, kTransformPi_def]
        exact tsum_congr fun ζ ↦ htrunc_eq _
          (ζ.2.trans (by rw [← FinitePlatoSpace.pts_def]; exact hη_sub))
      rw [hpi, kTransformK_eq_kTransformPi_unreflectFun, toCone_reflectFiniteEquiv,
        reflectEquiv_symm_reflectToCone]
    rw [← FinitePlatoSpace.toPlato_window, kTransformPi_starConvPi (hloc _) (hloc _),
      hkG G₁, hkG G₂, ← kTransformK_starConvK_of_summable Summable.of_finite Summable.of_finite,
      kTransformK_eq_kTransformPi_unreflectFun, toCone_reflectFiniteEquiv,
      reflectEquiv_symm_reflectToCone]; rfl
  have hinv : kTransformInvPi (kTransformPi (starConvPi F₁ F₂)) γ =
      kTransformInvPi (kTransformPi (fun ζ ↦ starConvK G₁ G₂ (reflectFiniteEquiv ζ))) γ := by
    rw [kTransformInvPi_def, kTransformInvPi_def]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [hk_win s hs]
  rw [kTransformInvPi_kTransformPi, kTransformInvPi_kTransformPi] at hinv
  exact hinv.symm.trans hstar_trunc

/-- Borel measurability of `starConvK G₁ G₂` for Borel measurable `G₁, G₂`. -/
@[fun_prop]
theorem measurable_starConvK {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) : Measurable (starConvK G₁ G₂) := by
  rw [show starConvK G₁ G₂ =
      starConvPi (unreflectFun G₁) (unreflectFun G₂) ∘ reflectFiniteEquiv.symm from
    funext fun η ↦ by simpa using starConvK_reflectFiniteEquiv G₁ G₂ (reflectFiniteEquiv.symm η)]
  exact (measurable_starConvPi (h₁.comp measurable_reflectFiniteEquiv)
    (h₂.comp measurable_reflectFiniteEquiv)).comp measurable_reflectFiniteEquiv_symm

private lemma window_reflectFiniteEquiv_tuple_image {d n : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] (u : PinpointedTuple d n) (S : Finset (Fin n)) :
    (reflectFiniteEquiv (tupleToFinitePlato n u)).window
        ((S.image fun i ↦ (u.1 i).2 : Finset _) : Set _) =
      reflectFiniteEquiv (FinitePlatoSpace.tupleSub S u) := by
  refine reflectFiniteEquiv.symm.injective (FinitePlatoSpace.ext_pts ?_)
  rw [FiniteRadonCone.reflectFiniteEquiv_symm_window, FinitePlatoSpace.pts_window,
    reflectFiniteEquiv.symm_apply_apply, ← FinitePlatoSpace.window_image_tupleToFinitePlato,
    reflectFiniteEquiv.symm_apply_apply, FinitePlatoSpace.pts_window, pts_tupleToFinitePlato]
  ext p; simp only [mem_inter_iff, mem_range, mem_prod, mem_univ, true_and, Finset.mem_coe,
    Finset.mem_image]
  exact ⟨fun ⟨⟨i, hi'⟩, j, hj, hji⟩ ↦
      ⟨⟨i, hi'⟩, i, (u.2 (hji.trans (congrArg Prod.snd hi'.symm))) ▸ hj, hi'⟩,
    fun ⟨hp, i, hi, hi'⟩ ↦ ⟨hp, i, hi, congrArg Prod.snd hi'⟩⟩

/-- Borel measurability of `starConvKENN G₁ G₂` for Borel measurable `G₁, G₂`. -/
@[fun_prop]
theorem measurable_starConvKENN {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ≥0∞}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂) : Measurable (starConvKENN G₁ G₂) := by
  classical
  rw [show starConvKENN G₁ G₂ = (starConvKENN G₁ G₂ ∘ reflectFiniteEquiv) ∘
      reflectFiniteEquiv.symm from funext fun η ↦ by simp]
  refine Measurable.comp ?_ measurable_reflectFiniteEquiv_symm
  rw [FinitePlatoSpace.measurable_iff_comp_tuple]; intro n
  let P₃ : Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p ↦ Disjoint p.1 p.2.1 ∧ Disjoint p.1 p.2.2 ∧
      Disjoint p.2.1 p.2.2 ∧ p.1 ∪ p.2.1 ∪ p.2.2 = Finset.univ
  have heq : (starConvKENN G₁ G₂ ∘ reflectFiniteEquiv) ∘ tupleToFinitePlato n = fun u ↦
      ∑ p ∈ P₃, G₁ (reflectFiniteEquiv (FinitePlatoSpace.tupleSub (p.1 ∪ p.2.1) u)) *
        G₂ (reflectFiniteEquiv (FinitePlatoSpace.tupleSub (p.2.1 ∪ p.2.2) u)) := by
    ext u; simp only [Function.comp_apply, starConvKENN_def]
    let x_u : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (u.1 i).2
    have hsup : (reflectFiniteEquiv (tupleToFinitePlato n u)).supportFinset =
        Finset.univ.image x_u := by
      rw [supportFinset_reflectFiniteEquiv, toFinset_tupleToFinitePlato, Finset.image_image]; rfl
    have hdj_img : ∀ {A B : Finset (Fin n)},
        Disjoint A B → Disjoint (A.image x_u) (B.image x_u) := fun hd ↦
      Finset.disjoint_left.mpr fun _ ha hb ↦ by
        rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨j, hj, hij⟩
        exact Finset.disjoint_left.mp hd hi (u.2 hij ▸ hj)
    refine (Finset.sum_bij (fun (p : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) _ ↦
        (p.1.image x_u, p.2.1.image x_u, p.2.2.image x_u)) ?_ ?_ ?_ ?_).symm
    · rintro ⟨A, B, C⟩ hp
      simp only [P₃, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [threePartitionsCone, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        hsup]
      exact ⟨⟨Finset.image_subset_image (Finset.subset_univ _),
          Finset.image_subset_image (Finset.subset_univ _),
          Finset.image_subset_image (Finset.subset_univ _)⟩,
        hdj_img hp.1, hdj_img hp.2.1, hdj_img hp.2.2.1,
        by rw [← Finset.image_union, ← Finset.image_union, hp.2.2.2]⟩
    · rintro ⟨A₁, B₁, C₁⟩ _ ⟨A₂, B₂, C₂⟩ _ heq'
      exact Prod.ext (Finset.image_injective u.2 (congrArg Prod.fst heq'))
        (Prod.ext (Finset.image_injective u.2 (congrArg (fun p ↦ p.2.1) heq'))
          (Finset.image_injective u.2 (congrArg (fun p ↦ p.2.2) heq')))
    · rintro ⟨S₁, S₂, S₃⟩ hp
      simp only [threePartitionsCone, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        hsup] at hp
      rcases hp with ⟨⟨h1, h2, h3⟩, hd12, hd13, hd23, hun⟩
      let pre : Finset (EuclideanSpace ℝ (Fin d)) → Finset (Fin n) :=
        fun S ↦ Finset.univ.filter fun i ↦ x_u i ∈ S
      have himg : ∀ {S}, S ⊆ Finset.univ.image x_u → (pre S).image x_u = S := fun {S} hS ↦ by
        ext x; simp only [pre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx ↦ by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hS hx); exact ⟨i, hx, rfl⟩⟩
      have hdj : ∀ {S T}, Disjoint S T → Disjoint (pre S) (pre T) := fun hd ↦
        Finset.disjoint_left.mpr fun i h1' h2' ↦ Finset.disjoint_left.mp hd
          (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2
      refine ⟨(pre S₁, pre S₂, pre S₃), ?_, Prod.ext (himg h1) (Prod.ext (himg h2) (himg h3))⟩
      simp only [P₃, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hdj hd12, hdj hd13, hdj hd23, ?_⟩
      ext i; simp only [pre, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      simpa only [Finset.mem_union] using
        (hun ▸ Finset.mem_image_of_mem x_u (Finset.mem_univ i) : x_u i ∈ S₁ ∪ S₂ ∪ S₃)
    · rintro ⟨A, B, C⟩ _
      rw [← Finset.coe_union, ← Finset.image_union, window_reflectFiniteEquiv_tuple_image,
        ← Finset.coe_union, ← Finset.image_union, window_reflectFiniteEquiv_tuple_image]
  rw [heq]; exact Finset.measurable_sum _ fun p _ ↦
    (h₁.comp (measurable_reflectFiniteEquiv.comp
      (FinitePlatoSpace.continuous_tupleSub (p.1 ∪ p.2.1)).measurable)).mul
      (h₂.comp (measurable_reflectFiniteEquiv.comp
        (FinitePlatoSpace.continuous_tupleSub (p.2.1 ∪ p.2.2)).measurable))

end DifferenceAndStarConv

end Papers.arxiv_2212_11902
