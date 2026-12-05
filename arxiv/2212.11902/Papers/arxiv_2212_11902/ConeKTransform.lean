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

public import Papers.arxiv_2212_11902.DiscreteRadonCone
public import Papers.arxiv_2212_11902.PlatoKTransform

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# The Finite Discrete Radon Cone `𝕂_0(ℝ^d)` and the `K`-Transform

This module formalizes Section 4.1 (Definitions 4.1–4.4, Propositions 4.2 and 4.5) of
*Classical gases with singular densities* (`arXiv:2212.11902v1`):

- **Definition 4.1 & Proposition 4.2**: the space `FiniteRadonCone d` (`𝕂_0(ℝ^d)`) of discrete
  vector-valued Radon measures with finite spatial support, its homeomorphism and Borel isomorphism
  `reflectFiniteHomeomorph` / `reflectFiniteMeasurableEquiv` with `FinitePlatoSpace d`, Borel
  embedding into `DiscreteRadonCone d`, `StandardBorelSpace` instance, subspaces `coneNPoint`,
  `coneSupportedIn`, `IsBoundedFiniteConeSet`, `IsCompactMarkConeSet`, and reflection relations.
- **Definitions 4.3–4.4 & Proposition 4.5**: velocity norm products `velNormProd` / `invVelProd`,
  mark-indicator product `markIndicatorProd`, function and measure classes `IsBoundedLocalSupportK`
  (`B_ls(𝕂_0)`), `IsBoundedBoundedSupportK` (`B_bs(𝕂_0)`), `IsModifiedBoundedSupportK`
  (`B̃_bs(𝕂_0)`), `IsCompactMarkSupportK` (`B_cm(𝕂_0)`), `IsLocallyFiniteMeasureK0` (`ℳ_lf(𝕂_0)`),
  `IsMarkLocallyFiniteMeasureK0` (`ℳ_mlf(𝕂_0)`), reflection pullbacks `reflectFun` / `unreflectFun`,
  incomparability of `B_ls` under `ℛ`, and `ℛ(B_bs(Π_0)) = B_cm(𝕂_0)`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v1`, Section 4.1, lines 758–907).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped CompactlySupported ENNReal NNReal

namespace Papers.arxiv_2212_11902

private lemma mem_pts_iff_velAt_eq {d : ℕ} (γ : PlatoSpace d) (p : PhaseSpace d) :
    p ∈ γ.pts ↔ γ.velAt p.2 = p.1.val :=
  ⟨fun hp ↦ γ.velAt_eq_of_mem hp, fun hv ↦ by
    have hx : p.2 ∈ γ.spatialSupport := γ.velAt_ne_zero_iff.mp (hv.symm ▸ p.1.ne_zero)
    have hp := γ.velAtPunctured_mem hx
    rwa [PuncturedEuclidean.ext ((γ.velAt_eq_of_mem hp).symm.trans hv)] at hp⟩

/-- Extensionality on `DiscreteRadonCone d` via pointwise velocities `velAt`. -/
theorem DiscreteRadonCone.ext_velAt {d : ℕ} {η₁ η₂ : DiscreteRadonCone d}
    (h : ∀ x : EuclideanSpace ℝ (Fin d), η₁.velAt x = η₂.velAt x) : η₁ = η₂ := by
  refine reflectEquiv.symm.injective (PlatoSpace.ext_pts (Set.ext fun p ↦ ?_))
  rw [mem_pts_iff_velAt_eq, mem_pts_iff_velAt_eq, ← DiscreteRadonCone.velAt_eq,
    ← DiscreteRadonCone.velAt_eq, h]

/-- Transparent punctured velocity `v_x ∈ ℝ^d_0` of `η ∈ 𝕂(ℝ^d)` at `x ∈ τ(η)`. -/
@[expose] def DiscreteRadonCone.puncturedVelAt {d : ℕ} (η : DiscreteRadonCone d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ η.support) : PuncturedEuclidean d :=
  ⟨η.velAt x, (η.velAt_ne_zero_iff x).mpr hx⟩

@[simp, grind =]
theorem DiscreteRadonCone.val_puncturedVelAt {d : ℕ} (η : DiscreteRadonCone d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ η.support) :
    (η.puncturedVelAt hx).val = η.velAt x := (rfl)

theorem DiscreteRadonCone.puncturedVelAt_mem_pts {d : ℕ} (η : DiscreteRadonCone d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ η.support) :
    (η.puncturedVelAt hx, x) ∈ (reflectEquiv.symm η).pts := by
  rw [mem_pts_iff_velAt_eq, val_puncturedVelAt, DiscreteRadonCone.velAt_eq]

/-! ### 1. Finite discrete Radon cone `𝕂_0(ℝ^d)` and reflection correspondence -/

section FiniteRadonCone

/-- The space `𝕂_0(ℝ^d)` of discrete vector-valued Radon measures with finite spatial support
(Definition 4.1(1)). -/
@[ext]
structure FiniteRadonCone (d : ℕ) where
  /-- Underlying discrete vector-valued Radon measure in `𝕂(ℝ^d)`. -/
  toCone : DiscreteRadonCone d
  /-- Finiteness of the spatial support `τ(η)`. -/
  finite_support : toCone.support.Finite

namespace FiniteRadonCone

variable {d : ℕ}

/-- `FiniteRadonCone.toCone` is injective. -/
theorem toCone_injective : Injective (FiniteRadonCone.toCone (d := d)) :=
  fun _ _ h ↦ FiniteRadonCone.ext h

/-- Spatial support `τ(η) ⊆ ℝ^d` of `η ∈ 𝕂_0(ℝ^d)`. -/
@[expose] def support (η : FiniteRadonCone d) : Set (EuclideanSpace ℝ (Fin d)) :=
  η.toCone.support

theorem support_def (η : FiniteRadonCone d) : η.support = η.toCone.support := (rfl)

/-- Spatial support of `η ∈ 𝕂_0(ℝ^d)` as a `Finset`. -/
def supportFinset (η : FiniteRadonCone d) : Finset (EuclideanSpace ℝ (Fin d)) :=
  η.finite_support.toFinset

theorem supportFinset_def (η : FiniteRadonCone d) :
    η.supportFinset = η.finite_support.toFinset := (rfl)

@[simp, grind =]
theorem coe_supportFinset (η : FiniteRadonCone d) :
    (η.supportFinset : Set (EuclideanSpace ℝ (Fin d))) = η.support :=
  η.finite_support.coe_toFinset

@[simp, grind =]
theorem mem_supportFinset {η : FiniteRadonCone d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ η.supportFinset ↔ x ∈ η.support :=
  η.finite_support.mem_toFinset

/-- Number of atoms `|τ(η)|` of `η ∈ 𝕂_0(ℝ^d)`. -/
def card (η : FiniteRadonCone d) : ℕ := η.supportFinset.card

theorem card_def (η : FiniteRadonCone d) : η.card = η.supportFinset.card := (rfl)

theorem card_eq_ncard (η : FiniteRadonCone d) : η.card = η.support.ncard := by
  rw [card_def, ← Set.ncard_coe_finset, coe_supportFinset]

/-- Velocity vector `v_x = η({x}) ∈ ℝ^d` of `η ∈ 𝕂_0(ℝ^d)` at `x`. -/
@[expose] def velAt (η : FiniteRadonCone d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  η.toCone.velAt x

theorem velAt_def (η : FiniteRadonCone d) (x : EuclideanSpace ℝ (Fin d)) :
    η.velAt x = η.toCone.velAt x := (rfl)

theorem velAt_ne_zero_iff (η : FiniteRadonCone d) (x : EuclideanSpace ℝ (Fin d)) :
    η.velAt x ≠ 0 ↔ x ∈ η.support :=
  η.toCone.velAt_ne_zero_iff x

theorem velAt_eq_zero_of_notMem {η : FiniteRadonCone d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ η.support) : η.velAt x = 0 :=
  not_ne_iff.mp (mt (η.velAt_ne_zero_iff x).mp hx)

/-- Extensionality on `FiniteRadonCone d` via pointwise velocities `velAt`. -/
theorem ext_velAt {η₁ η₂ : FiniteRadonCone d}
    (h : ∀ x : EuclideanSpace ℝ (Fin d), η₁.velAt x = η₂.velAt x) : η₁ = η₂ :=
  FiniteRadonCone.ext (DiscreteRadonCone.ext_velAt h)

/-- Punctured velocity `v_x ∈ ℝ^d_0` at `x ∈ τ(η)`. -/
@[expose] def velAtPunctured (η : FiniteRadonCone d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ η.support) : PuncturedEuclidean d :=
  η.toCone.puncturedVelAt hx

theorem velAtPunctured_def (η : FiniteRadonCone d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ η.support) : η.velAtPunctured hx = η.toCone.puncturedVelAt hx := (rfl)

@[simp, grind =]
theorem val_velAtPunctured (η : FiniteRadonCone d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ η.support) : (η.velAtPunctured hx).val = η.velAt x := (rfl)

end FiniteRadonCone

private lemma finite_pts_iff_finite_support {d : ℕ} (γ : PlatoSpace d) :
    γ.pts.Finite ↔ (reflectToCone γ).support.Finite := by
  rw [DiscreteRadonCone.support_reflectToCone]
  exact (Set.finite_coe_iff.trans γ.ptsEquivSpatialSupport.finite_iff).trans
    Set.finite_coe_iff.symm

/-- Bijection `ℛ : Π_0(ℝ^d_0 × ℝ^d) ≃ 𝕂_0(ℝ^d)` induced by the reflection mapping. -/
def reflectFiniteEquiv {d : ℕ} : FinitePlatoSpace d ≃ FiniteRadonCone d where
  toFun γ := ⟨reflectToCone γ.toPlato, (finite_pts_iff_finite_support γ.toPlato).mp γ.finite_pts⟩
  invFun η := ⟨reflectEquiv.symm η.toCone, (finite_pts_iff_finite_support _).mpr
    (by simpa [reflectToCone_reflectEquiv_symm] using η.finite_support)⟩
  left_inv γ := FinitePlatoSpace.ext (reflectEquiv_symm_reflectToCone γ.toPlato)
  right_inv η := FiniteRadonCone.ext (reflectToCone_reflectEquiv_symm η.toCone)

@[simp, grind =]
theorem toCone_reflectFiniteEquiv {d : ℕ} (γ : FinitePlatoSpace d) :
    (reflectFiniteEquiv γ).toCone = reflectToCone γ.toPlato := (rfl)

@[simp, grind =]
theorem toPlato_reflectFiniteEquiv_symm {d : ℕ} (η : FiniteRadonCone d) :
    (reflectFiniteEquiv.symm η).toPlato = reflectEquiv.symm η.toCone := (rfl)

@[simp, grind =]
theorem pts_reflectFiniteEquiv_symm {d : ℕ} (η : FiniteRadonCone d) :
    (reflectFiniteEquiv.symm η).pts = (reflectEquiv.symm η.toCone).pts := by
  rw [FinitePlatoSpace.pts_def, toPlato_reflectFiniteEquiv_symm]

@[simp, grind =]
theorem support_reflectFiniteEquiv {d : ℕ} (γ : FinitePlatoSpace d) :
    (reflectFiniteEquiv γ).support = γ.toPlato.spatialSupport := by
  rw [FiniteRadonCone.support_def, toCone_reflectFiniteEquiv,
    DiscreteRadonCone.support_reflectToCone]

theorem supportFinset_reflectFiniteEquiv {d : ℕ} (γ : FinitePlatoSpace d) :
    (reflectFiniteEquiv γ).supportFinset = by classical exact γ.toFinset.image Prod.snd := by
  classical
  ext x
  simp [FiniteRadonCone.mem_supportFinset, support_reflectFiniteEquiv,
    PlatoSpace.spatialSupport_def, FinitePlatoSpace.pts_def]

@[simp, grind =]
theorem velAt_reflectFiniteEquiv {d : ℕ} (γ : FinitePlatoSpace d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (reflectFiniteEquiv γ).velAt x = γ.toPlato.velAt x := by
  rw [FiniteRadonCone.velAt_def, toCone_reflectFiniteEquiv, DiscreteRadonCone.velAt_reflectToCone]

private lemma snd_injOn_pts {d : ℕ} (γ : FinitePlatoSpace d) :
    Set.InjOn Prod.snd (γ.toFinset : Set (PhaseSpace d)) := fun _ hp₁ _ hp₂ hx ↦
  Prod.ext (isPinpointed_iff.mp γ.isPinpointed
    (γ.toPlato.pts_def ▸ γ.pts_def ▸ FinitePlatoSpace.mem_toFinset.mp hp₁)
    (γ.toPlato.pts_def ▸ γ.pts_def ▸ FinitePlatoSpace.mem_toFinset.mp hp₂) hx) hx

@[simp, grind =]
theorem card_reflectFiniteEquiv {d : ℕ} (γ : FinitePlatoSpace d) :
    (reflectFiniteEquiv γ).card = γ.card := by
  classical
  rw [FiniteRadonCone.card_def, supportFinset_reflectFiniteEquiv,
    Finset.card_image_of_injOn (snd_injOn_pts γ), FinitePlatoSpace.card_def]

@[simp, grind =]
theorem card_reflectFiniteEquiv_symm {d : ℕ} (η : FiniteRadonCone d) :
    (reflectFiniteEquiv.symm η).card = η.card := by
  simpa using (card_reflectFiniteEquiv (reflectFiniteEquiv.symm η)).symm

/-- Disjoint-union topology on `FiniteRadonCone d`, induced along `reflectFiniteEquiv.symm`. -/
instance FiniteRadonCone.instTopologicalSpace {d : ℕ} : TopologicalSpace (FiniteRadonCone d) :=
  TopologicalSpace.induced reflectFiniteEquiv.symm inferInstance

@[fun_prop]
theorem continuous_reflectFiniteEquiv_symm {d : ℕ} :
    Continuous (reflectFiniteEquiv (d := d)).symm :=
  continuous_induced_dom

@[fun_prop]
theorem continuous_reflectFiniteEquiv {d : ℕ} : Continuous (reflectFiniteEquiv (d := d)) :=
  continuous_induced_rng.mpr <| by
    rw [show reflectFiniteEquiv.symm ∘ reflectFiniteEquiv =
      (id : FinitePlatoSpace d → FinitePlatoSpace d) from
      funext reflectFiniteEquiv.symm_apply_apply]
    exact continuous_id

/-- Homeomorphism `Π_0(ℝ^d_0 × ℝ^d) ≃ₜ 𝕂_0(ℝ^d)` induced by `ℛ`. -/
@[expose] def reflectFiniteHomeomorph {d : ℕ} : FinitePlatoSpace d ≃ₜ FiniteRadonCone d where
  toEquiv := reflectFiniteEquiv
  continuous_toFun := continuous_reflectFiniteEquiv
  continuous_invFun := continuous_reflectFiniteEquiv_symm

@[simp]
theorem reflectFiniteHomeomorph_toEquiv {d : ℕ} :
    (reflectFiniteHomeomorph (d := d)).toEquiv = reflectFiniteEquiv := (rfl)

@[simp]
theorem reflectFiniteHomeomorph_apply {d : ℕ} (γ : FinitePlatoSpace d) :
    reflectFiniteHomeomorph γ = reflectFiniteEquiv γ := (rfl)

@[simp]
theorem reflectFiniteHomeomorph_symm_apply {d : ℕ} (η : FiniteRadonCone d) :
    reflectFiniteHomeomorph.symm η = reflectFiniteEquiv.symm η := (rfl)

instance FiniteRadonCone.instT2Space {d : ℕ} : T2Space (FiniteRadonCone d) :=
  reflectFiniteHomeomorph.symm.isEmbedding.t2Space

instance FiniteRadonCone.instSecondCountableTopology {d : ℕ} :
    SecondCountableTopology (FiniteRadonCone d) :=
  reflectFiniteHomeomorph.symm.isEmbedding.secondCountableTopology

/-- Borel measurable space on `FiniteRadonCone d`. -/
instance FiniteRadonCone.instMeasurableSpace {d : ℕ} : MeasurableSpace (FiniteRadonCone d) :=
  borel (FiniteRadonCone d)

/-- `FiniteRadonCone d` is a `BorelSpace`. -/
instance FiniteRadonCone.instBorelSpace {d : ℕ} : BorelSpace (FiniteRadonCone d) := ⟨rfl⟩

@[fun_prop]
theorem measurable_reflectFiniteEquiv {d : ℕ} : Measurable (reflectFiniteEquiv (d := d)) :=
  continuous_reflectFiniteEquiv.measurable

@[fun_prop]
theorem measurable_reflectFiniteEquiv_symm {d : ℕ} :
    Measurable (reflectFiniteEquiv (d := d)).symm :=
  continuous_reflectFiniteEquiv_symm.measurable

/-- Borel isomorphism `Π_0(ℝ^d_0 × ℝ^d) ≃ᵐ 𝕂_0(ℝ^d)` induced by `ℛ`. -/
@[expose] def reflectFiniteMeasurableEquiv {d : ℕ} : FinitePlatoSpace d ≃ᵐ FiniteRadonCone d where
  toEquiv := reflectFiniteEquiv
  measurable_toFun := measurable_reflectFiniteEquiv
  measurable_invFun := measurable_reflectFiniteEquiv_symm

@[simp]
theorem reflectFiniteMeasurableEquiv_toEquiv {d : ℕ} :
    (reflectFiniteMeasurableEquiv (d := d)).toEquiv = reflectFiniteEquiv := (rfl)

namespace FiniteRadonCone

variable {d : ℕ}

private lemma toCone_eq_comp :
    (FiniteRadonCone.toCone (d := d)) =
      reflectToCone ∘ FinitePlatoSpace.toPlato ∘ reflectFiniteEquiv.symm := by
  ext η : 1
  exact (reflectToCone_reflectEquiv_symm η.toCone).symm

/-- Inclusion `toCone : 𝕂_0(ℝ^d) → 𝕂(ℝ^d)` is Borel measurable. -/
@[fun_prop]
theorem measurable_toCone : Measurable (FiniteRadonCone.toCone (d := d)) := by
  rw [toCone_eq_comp]
  exact measurable_reflectToCone.comp
    (FinitePlatoSpace.measurable_toPlato.comp measurable_reflectFiniteEquiv_symm)

private lemma measurableEmbedding_reflectToCone_local :
    MeasurableEmbedding (reflectToCone (d := d)) where
  injective := reflectToCone_injective
  measurable := measurable_reflectToCone
  measurableSet_image' s hs := by
    have himg : reflectToCone '' s = reflectEquiv.symm ⁻¹' s := by
      ext η; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨γ, hγ, hη⟩ ↦ by rwa [← hη, reflectEquiv_symm_reflectToCone],
        fun hη ↦ ⟨reflectEquiv.symm η, hη, reflectToCone_reflectEquiv_symm η⟩⟩
    rw [himg]; exact measurable_reflectEquiv_symm hs

/-- Inclusion `toCone : 𝕂_0(ℝ^d) → 𝕂(ℝ^d)` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_toCone : MeasurableEmbedding (FiniteRadonCone.toCone (d := d)) := by
  rw [toCone_eq_comp]
  exact measurableEmbedding_reflectToCone_local.comp
    (FinitePlatoSpace.measurableEmbedding_toPlato.comp
      reflectFiniteMeasurableEquiv.symm.measurableEmbedding)

/-- The Borel σ-algebra on `𝕂_0(ℝ^d)` equals the subspace σ-algebra pulled back from `𝕂(ℝ^d)`. -/
theorem borel_eq_comap_toCone :
    (instMeasurableSpace (d := d)) =
      MeasurableSpace.comap (FiniteRadonCone.toCone (d := d)) inferInstance :=
  measurableEmbedding_toCone.comap_eq.symm

/-- `FiniteRadonCone d` is a `StandardBorelSpace`. -/
instance instStandardBorelSpace : StandardBorelSpace (FiniteRadonCone d) := by
  obtain ⟨τ, hB, hP⟩ := (inferInstance : StandardBorelSpace (FinitePlatoSpace d)).polish
  let e := reflectFiniteMeasurableEquiv (d := d)
  let τk : TopologicalSpace (FiniteRadonCone d) := TopologicalSpace.induced e.symm τ
  exact ⟨⟨τk,
    @MeasurableEmbedding.borelSpace _ _ _ τk _ τ hB e.symm e.symm.measurableEmbedding ⟨rfl⟩,
    @Equiv.polishSpace_induced _ _ τ hP e.symm.toEquiv⟩⟩

/-- The zero measure `0 ∈ 𝕂_0(ℝ^d)`. -/
def zero : FiniteRadonCone d := ⟨0, by simp⟩

instance instZero : Zero (FiniteRadonCone d) := ⟨zero⟩
instance instInhabited : Inhabited (FiniteRadonCone d) := ⟨0⟩

@[simp, grind =] theorem toCone_zero : (0 : FiniteRadonCone d).toCone = 0 := (rfl)

@[simp, grind =] theorem support_zero : (0 : FiniteRadonCone d).support = ∅ :=
  DiscreteRadonCone.support_zero

@[simp, grind =] theorem supportFinset_zero : (0 : FiniteRadonCone d).supportFinset = ∅ := by
  ext x; simp

@[simp, grind =] theorem card_zero : (0 : FiniteRadonCone d).card = 0 := by
  rw [card_def, supportFinset_zero, Finset.card_empty]

@[simp] theorem reflectFiniteEquiv_empty :
    reflectFiniteEquiv (FinitePlatoSpace.empty (d := d)) = 0 := by
  refine FiniteRadonCone.ext (DiscreteRadonCone.ext ?_)
  rw [toCone_reflectFiniteEquiv, FinitePlatoSpace.toPlato_empty, toCone_zero,
    DiscreteRadonCone.toMeasure_zero, toMeasure_reflectToCone]
  refine LocalVectorMeasure.ext fun s hsb hsm ↦ ?_
  rw [reflect_apply_of_isBounded _ hsb hsm, LocalVectorMeasure.zero_apply]
  have : IsEmpty (PlatoSpace.empty (d := d)).pts := ⟨fun p ↦ by have := p.2; simp at this⟩
  exact tsum_empty

@[simp] theorem reflectFiniteEquiv_symm_zero :
    reflectFiniteEquiv.symm (0 : FiniteRadonCone d) = FinitePlatoSpace.empty :=
  reflectFiniteEquiv.injective (by simp)

theorem card_eq_zero_iff {η : FiniteRadonCone d} : η.card = 0 ↔ η = 0 := by
  rw [← card_reflectFiniteEquiv_symm, FinitePlatoSpace.card_eq_zero_iff]
  exact ⟨fun h ↦ reflectFiniteEquiv.symm.injective (h.trans reflectFiniteEquiv_symm_zero.symm),
    fun h ↦ h ▸ reflectFiniteEquiv_symm_zero⟩

/-- Single-atom finite discrete Radon measure `v δ_x ∈ 𝕂_0(ℝ^d)`. -/
def single (v : PuncturedEuclidean d) (x : EuclideanSpace ℝ (Fin d)) : FiniteRadonCone d :=
  ⟨DiscreteRadonCone.single v x, by simp⟩

@[simp, grind =] theorem toCone_single (v : PuncturedEuclidean d)
    (x : EuclideanSpace ℝ (Fin d)) : (single v x).toCone = DiscreteRadonCone.single v x := (rfl)

@[simp, grind =] theorem support_single (v : PuncturedEuclidean d)
    (x : EuclideanSpace ℝ (Fin d)) : (single v x).support = {x} :=
  DiscreteRadonCone.support_single v x

@[simp, grind =] theorem supportFinset_single (v : PuncturedEuclidean d)
    (x : EuclideanSpace ℝ (Fin d)) : (single v x).supportFinset = {x} := by
  ext y; simp

@[simp, grind =] theorem card_single (v : PuncturedEuclidean d)
    (x : EuclideanSpace ℝ (Fin d)) : (single v x).card = 1 := by
  rw [card_def, supportFinset_single, Finset.card_singleton]

@[simp, grind =] theorem velAt_single_self (v : PuncturedEuclidean d)
    (x : EuclideanSpace ℝ (Fin d)) : (single v x).velAt x = v.val :=
  DiscreteRadonCone.velAt_single_self v x

@[simp] theorem reflectFiniteEquiv_singleton (p : PhaseSpace d) :
    reflectFiniteEquiv (FinitePlatoSpace.singleton p) = single p.1 p.2 := by
  refine ext_velAt fun y ↦ ?_
  rw [velAt_reflectFiniteEquiv, FinitePlatoSpace.toPlato_singleton]
  by_cases hy : y = p.2
  · subst hy
    rw [velAt_single_self]
    exact PlatoSpace.velAt_eq_of_mem (by simp)
  · rw [PlatoSpace.velAt_eq_zero_of_notMem (by
        rw [PlatoSpace.mem_spatialSupport]
        rintro ⟨v, hv⟩
        exact hy (congrArg Prod.snd (mem_singleton_iff.mp (PlatoSpace.pts_singleton p ▸ hv)))),
      velAt_eq_zero_of_notMem (by simp [hy])]

/-- Single-atom deletion `η - v δ_x` on `𝕂_0(ℝ^d)`. -/
def erasePt (p : PhaseSpace d) (η : FiniteRadonCone d) : FiniteRadonCone d :=
  ⟨η.toCone.erasePt p, by
    rcases reflectToCone_surjective η.toCone with ⟨γ, hγ⟩
    have hfin : γ.spatialSupport.Finite := by
      simpa [← DiscreteRadonCone.support_reflectToCone, hγ] using η.finite_support
    rw [← hγ, DiscreteRadonCone.erasePt_reflectToCone, DiscreteRadonCone.support_reflectToCone]
    exact hfin.subset (by
      rw [PlatoSpace.spatialSupport_def, PlatoSpace.spatialSupport_def, PlatoSpace.pts_erasePt]
      exact image_mono sdiff_subset)⟩

@[simp, grind =] theorem toCone_erasePt (p : PhaseSpace d) (η : FiniteRadonCone d) :
    (η.erasePt p).toCone = η.toCone.erasePt p := (rfl)

@[grind =] theorem pts_reflectFiniteEquiv_symm_erasePt (p : PhaseSpace d)
    (η : FiniteRadonCone d) :
    (reflectFiniteEquiv.symm (η.erasePt p)).pts = (reflectFiniteEquiv.symm η).pts \ {p} := by
  rw [pts_reflectFiniteEquiv_symm, pts_reflectFiniteEquiv_symm, toCone_erasePt]
  rcases reflectToCone_surjective η.toCone with ⟨γ, hγ⟩
  simp [← hγ]

/-- Single-atom insertion `η + v δ_x` on `𝕂_0(ℝ^d)` when `x ∉ τ(η)` (or `(v, x)` is present). -/
def insertPt {p : PhaseSpace d} {η : FiniteRadonCone d}
    (hp : p.2 ∉ η.support ∨ p ∈ (reflectFiniteEquiv.symm η).pts) : FiniteRadonCone d :=
  let hp0 : p.2 ∉ η.toCone.support ∨ p ∈ (reflectEquiv.symm η.toCone).pts := by
    rwa [← pts_reflectFiniteEquiv_symm]
  ⟨η.toCone.insertPt hp0, by
    rcases reflectToCone_surjective η.toCone with ⟨γ, hγ⟩
    have hfin : γ.spatialSupport.Finite := by
      simpa [← DiscreteRadonCone.support_reflectToCone, hγ] using η.finite_support
    have hp' : p.2 ∉ (reflectToCone γ).support ∨ p ∈ (reflectEquiv.symm (reflectToCone γ)).pts :=
      hγ ▸ hp0
    have heq : η.toCone.insertPt hp0 = (reflectToCone γ).insertPt hp' := by
      revert hp0 hp'; rw [hγ]; intro _ _; rfl
    rw [heq, DiscreteRadonCone.insertPt_reflectToCone, DiscreteRadonCone.support_reflectToCone,
      PlatoSpace.spatialSupport_def, PlatoSpace.pts_insertPt, image_insert_eq,
      ← PlatoSpace.spatialSupport_def]
    exact hfin.insert p.2⟩

@[simp, grind =] theorem toCone_insertPt {p : PhaseSpace d} {η : FiniteRadonCone d}
    (hp : p.2 ∉ η.support ∨ p ∈ (reflectFiniteEquiv.symm η).pts) :
    (η.insertPt hp).toCone =
      η.toCone.insertPt (by rwa [← pts_reflectFiniteEquiv_symm] :
        p.2 ∉ η.toCone.support ∨ p ∈ (reflectEquiv.symm η.toCone).pts) := (rfl)

@[grind =] theorem pts_reflectFiniteEquiv_symm_insertPt {p : PhaseSpace d}
    {η : FiniteRadonCone d} (hp : p.2 ∉ η.support ∨ p ∈ (reflectFiniteEquiv.symm η).pts) :
    (reflectFiniteEquiv.symm (η.insertPt hp)).pts =
      insert p (reflectFiniteEquiv.symm η).pts := by
  rw [pts_reflectFiniteEquiv_symm, pts_reflectFiniteEquiv_symm, toCone_insertPt]
  let hp0 : p.2 ∉ η.toCone.support ∨ p ∈ (reflectEquiv.symm η.toCone).pts := by
    rwa [← pts_reflectFiniteEquiv_symm]
  change (reflectEquiv.symm (η.toCone.insertPt hp0)).pts = _
  rcases reflectToCone_surjective η.toCone with ⟨γ, hγ⟩
  have hp' : p.2 ∉ (reflectToCone γ).support ∨ p ∈ (reflectEquiv.symm (reflectToCone γ)).pts :=
    hγ ▸ hp0
  have heq : η.toCone.insertPt hp0 = (reflectToCone γ).insertPt hp' := by
    revert hp0 hp'; rw [hγ]; intro _ _; rfl
  rw [heq, DiscreteRadonCone.insertPt_reflectToCone, reflectEquiv_symm_reflectToCone,
    PlatoSpace.pts_insertPt, ← hγ, reflectEquiv_symm_reflectToCone]

@[simp, grind =] theorem support_insertPt {p : PhaseSpace d} {η : FiniteRadonCone d}
    (hp : p.2 ∉ η.support ∨ p ∈ (reflectFiniteEquiv.symm η).pts) :
    (η.insertPt hp).support = insert p.2 η.support := by
  rw [support_def, DiscreteRadonCone.support_eq_spatialSupport,
    PlatoSpace.spatialSupport_def, ← pts_reflectFiniteEquiv_symm (η.insertPt hp),
    pts_reflectFiniteEquiv_symm_insertPt, image_insert_eq, pts_reflectFiniteEquiv_symm,
    ← PlatoSpace.spatialSupport_def, ← DiscreteRadonCone.support_eq_spatialSupport, ← support_def]

theorem velAt_insertPt_self {p : PhaseSpace d} {η : FiniteRadonCone d}
    (hp : p.2 ∉ η.support ∨ p ∈ (reflectFiniteEquiv.symm η).pts) :
    (η.insertPt hp).velAt p.2 = p.1.val := by
  rw [velAt_def, DiscreteRadonCone.velAt_eq]
  apply PlatoSpace.velAt_eq_of_mem
  rw [← pts_reflectFiniteEquiv_symm, pts_reflectFiniteEquiv_symm_insertPt]
  exact mem_insert _ _

theorem velAt_insertPt_of_ne {p : PhaseSpace d} {η : FiniteRadonCone d}
    (hp : p.2 ∉ η.support ∨ p ∈ (reflectFiniteEquiv.symm η).pts)
    {x : EuclideanSpace ℝ (Fin d)} (hne : x ≠ p.2) :
    (η.insertPt hp).velAt x = η.velAt x := by
  by_cases hx : x ∈ η.support
  · rw [velAt_def, DiscreteRadonCone.velAt_eq]
    have hmem0 : (η.toCone.puncturedVelAt hx, x) ∈ (reflectFiniteEquiv.symm η).pts := by
      rw [pts_reflectFiniteEquiv_symm]
      exact η.toCone.puncturedVelAt_mem_pts hx
    have hmem : (η.toCone.puncturedVelAt hx, x) ∈
        (reflectEquiv.symm (η.insertPt hp).toCone).pts := by
      rw [← pts_reflectFiniteEquiv_symm, pts_reflectFiniteEquiv_symm_insertPt]
      exact mem_insert_of_mem _ hmem0
    exact PlatoSpace.velAt_eq_of_mem hmem
  · rw [velAt_eq_zero_of_notMem hx, velAt_eq_zero_of_notMem]
    rw [support_insertPt, mem_insert_iff, not_or]
    exact ⟨hne, hx⟩

/-- Phase-space window restriction `p_W(η)` on `𝕂_0(ℝ^d)`. -/
def phaseWindow (W : Set (PhaseSpace d)) (η : FiniteRadonCone d) : FiniteRadonCone d :=
  reflectFiniteEquiv ((reflectFiniteEquiv.symm η).window W)

@[simp, grind =] theorem reflectFiniteEquiv_symm_phaseWindow (W : Set (PhaseSpace d))
    (η : FiniteRadonCone d) :
    reflectFiniteEquiv.symm (η.phaseWindow W) = (reflectFiniteEquiv.symm η).window W :=
  reflectFiniteEquiv.symm_apply_apply _

/-- Spatial window restriction `η|_Λ` on `𝕂_0(ℝ^d)`. -/
def window (Λ : Set (EuclideanSpace ℝ (Fin d))) (η : FiniteRadonCone d) : FiniteRadonCone d :=
  η.phaseWindow (univ ×ˢ Λ)

@[simp, grind =] theorem reflectFiniteEquiv_symm_window (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (η : FiniteRadonCone d) :
    reflectFiniteEquiv.symm (η.window Λ) = (reflectFiniteEquiv.symm η).window (univ ×ˢ Λ) :=
  reflectFiniteEquiv.symm_apply_apply _

@[simp, grind =] theorem support_window (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (η : FiniteRadonCone d) : (η.window Λ).support = η.support ∩ Λ := by
  ext x
  simp only [window, phaseWindow, support_reflectFiniteEquiv, FinitePlatoSpace.toPlato_window,
    PlatoSpace.mem_spatialSupport, PlatoSpace.pts_window, mem_inter_iff, mem_prod, mem_univ,
    true_and, exists_and_right, toPlato_reflectFiniteEquiv_symm]
  rw [← PlatoSpace.mem_spatialSupport, ← DiscreteRadonCone.support_eq_spatialSupport, ← support_def]

/-- Union `η₁ + η₂` of two finite discrete Radon measures with compatible velocities on shared
support points (in particular, with disjoint supports). -/
def union (η₁ η₂ : FiniteRadonCone d)
    (h : ∀ x ∈ η₁.support, x ∈ η₂.support → η₁.velAt x = η₂.velAt x) : FiniteRadonCone d :=
  reflectFiniteEquiv <| FinitePlatoSpace.union (reflectFiniteEquiv.symm η₁)
    (reflectFiniteEquiv.symm η₂) fun p₁ hp₁ p₂ hp₂ hx ↦ by
      rw [pts_reflectFiniteEquiv_symm] at hp₁ hp₂
      have hv₁ : η₁.velAt p₁.2 = p₁.1.val := by
        rw [velAt_def, DiscreteRadonCone.velAt_eq]
        exact PlatoSpace.velAt_eq_of_mem hp₁
      have hv₂ : η₂.velAt p₂.2 = p₂.1.val := by
        rw [velAt_def, DiscreteRadonCone.velAt_eq]
        exact PlatoSpace.velAt_eq_of_mem hp₂
      have hx₁ : p₁.2 ∈ η₁.support := (η₁.velAt_ne_zero_iff p₁.2).mp (hv₁.symm ▸ p₁.1.ne_zero)
      have hx₂ : p₁.2 ∈ η₂.support :=
        hx.symm ▸ (η₂.velAt_ne_zero_iff p₂.2).mp (hv₂.symm ▸ p₂.1.ne_zero)
      exact PuncturedEuclidean.ext (hv₁.symm.trans ((h p₁.2 hx₁ hx₂).trans (hx ▸ hv₂)))

@[grind =] theorem pts_reflectFiniteEquiv_symm_union (η₁ η₂ : FiniteRadonCone d)
    (h : ∀ x ∈ η₁.support, x ∈ η₂.support → η₁.velAt x = η₂.velAt x) :
    (reflectFiniteEquiv.symm (union η₁ η₂ h)).pts =
      (reflectFiniteEquiv.symm η₁).pts ∪ (reflectFiniteEquiv.symm η₂).pts := by
  simp [union]

@[simp, grind =] theorem support_union (η₁ η₂ : FiniteRadonCone d)
    (h : ∀ x ∈ η₁.support, x ∈ η₂.support → η₁.velAt x = η₂.velAt x) :
    (union η₁ η₂ h).support = η₁.support ∪ η₂.support := by
  rw [support_def, DiscreteRadonCone.support_eq_spatialSupport, PlatoSpace.spatialSupport_def,
    ← pts_reflectFiniteEquiv_symm, pts_reflectFiniteEquiv_symm_union, image_union,
    pts_reflectFiniteEquiv_symm, pts_reflectFiniteEquiv_symm, ← PlatoSpace.spatialSupport_def,
    ← PlatoSpace.spatialSupport_def, ← DiscreteRadonCone.support_eq_spatialSupport,
    ← DiscreteRadonCone.support_eq_spatialSupport, ← support_def, ← support_def]

end FiniteRadonCone

end FiniteRadonCone

/-! ### 2. Subspaces of `𝕂_0(ℝ^d)` and Proposition 4.2 -/

section Subspaces

/-- The `n`-point subspace `𝕂_0^{(n)}(ℝ^d) = {η ∈ 𝕂_0(ℝ^d) | |τ(η)| = n}` (Definition 4.1(2)). -/
def coneNPoint (d n : ℕ) : Set (FiniteRadonCone d) := {η | η.card = n}

/-- The subspace `𝕂_0(Λ) = {η ∈ 𝕂_0(ℝ^d) | τ(η) ⊆ Λ}` (Definition 4.1(3)). -/
def coneSupportedIn (d : ℕ) (Λ : Set (EuclideanSpace ℝ (Fin d))) : Set (FiniteRadonCone d) :=
  {η | η.support ⊆ Λ}

@[simp, grind =] theorem mem_coneNPoint {d n : ℕ} {η : FiniteRadonCone d} :
    η ∈ coneNPoint d n ↔ η.card = n := Iff.rfl

@[simp, grind =] theorem mem_coneSupportedIn {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    {η : FiniteRadonCone d} : η ∈ coneSupportedIn d Λ ↔ η.support ⊆ Λ := Iff.rfl

/-- `𝕂_0^{(0)}(ℝ^d) = {0}` (Definition 4.1(2)). -/
@[simp] theorem coneNPoint_zero (d : ℕ) : coneNPoint d 0 = {0} := by
  ext η; simp [FiniteRadonCone.card_eq_zero_iff]

/-- **Proposition 4.2(1)**: `ℛ(Π_0(ℝ^d_0 × ℝ^d)) = 𝕂_0(ℝ^d)` inside `𝕂(ℝ^d)`. -/
theorem range_reflectToCone_finitePlato {d : ℕ} :
    reflectToCone '' range (FinitePlatoSpace.toPlato (d := d)) =
      range (FiniteRadonCone.toCone (d := d)) := by
  ext η
  simp only [mem_image, mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨reflectFiniteEquiv γ, hγ⟩,
    fun ⟨ξ, hξ⟩ ↦ ⟨reflectFiniteEquiv.symm ξ,
      by simpa [reflectToCone_reflectEquiv_symm] using hξ⟩⟩

/-- **Proposition 4.2(2)**: `ℛ(Π_0^{(n)}(ℝ^d_0 × ℝ^d)) = 𝕂_0^{(n)}(ℝ^d)` for all `n ∈ ℕ`. -/
theorem image_reflectFiniteEquiv_platoNPoint (d n : ℕ) :
    reflectFiniteEquiv '' platoNPoint d n = coneNPoint d n := by
  ext η
  exact ⟨by rintro ⟨γ, hγ, rfl⟩; simpa using hγ,
    fun hη ↦ ⟨reflectFiniteEquiv.symm η, by simpa using hη,
      reflectFiniteEquiv.apply_symm_apply η⟩⟩

/-- **Proposition 4.2(3)**: `ℛ(Π_0(ℝ^d_0 × Λ)) = 𝕂_0(Λ)` for every `Λ ⊆ ℝ^d`. -/
theorem image_reflectFiniteEquiv_platoSupportedIn_prod (d : ℕ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    reflectFiniteEquiv '' platoSupportedIn d (univ ×ˢ Λ) = coneSupportedIn d Λ := by
  have hiff : ∀ γ : FinitePlatoSpace d,
      γ ∈ platoSupportedIn d (univ ×ˢ Λ) ↔ reflectFiniteEquiv γ ∈ coneSupportedIn d Λ := by
    intro γ
    simp only [mem_platoSupportedIn, mem_coneSupportedIn, support_reflectFiniteEquiv,
      PlatoSpace.spatialSupport_def, FinitePlatoSpace.pts_def, image_subset_iff]
    exact ⟨fun h p hp ↦ (h hp).2, fun h p hp ↦ ⟨trivial, h hp⟩⟩
  ext η
  exact ⟨by rintro ⟨γ, hγ, rfl⟩; exact (hiff γ).mp hγ,
    fun hη ↦ ⟨reflectFiniteEquiv.symm η,
      (hiff (reflectFiniteEquiv.symm η)).mpr (by simpa using hη),
      reflectFiniteEquiv.apply_symm_apply η⟩⟩

/-- Each `n`-point slice `𝕂_0^{(n)}(ℝ^d)` is Borel measurable. -/
theorem measurableSet_coneNPoint (d n : ℕ) : MeasurableSet (coneNPoint d n) := by
  rw [← image_reflectFiniteEquiv_platoNPoint]
  exact reflectFiniteMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_platoNPoint d n)

/-- For every Borel set `Λ ⊆ ℝ^d`, `𝕂_0(Λ)` is Borel measurable in `𝕂_0(ℝ^d)`. -/
theorem measurableSet_coneSupportedIn {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : MeasurableSet Λ) : MeasurableSet (coneSupportedIn d Λ) := by
  rw [← image_reflectFiniteEquiv_platoSupportedIn_prod]
  exact reflectFiniteMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_platoSupportedIn (MeasurableSet.univ.prod hΛ))

/-- Disjoint union decomposition `𝕂_0(ℝ^d) = ⋃_{n=0}^∞ 𝕂_0^{(n)}(ℝ^d)` (Definition 4.1). -/
theorem iUnion_coneNPoint (d : ℕ) : (⋃ n : ℕ, coneNPoint d n) = univ := by
  ext η; simp

/-- Pairwise disjointness of the slices `𝕂_0^{(n)}(ℝ^d)` (Definition 4.1). -/
theorem pairwise_disjoint_coneNPoint (d : ℕ) : Pairwise (Disjoint on coneNPoint d) :=
  fun _ _ hmn ↦ disjoint_left.mpr fun _ hm hn ↦ hmn (hm.symm.trans hn)

/-- Covering `𝕂_0(ℝ^d) = ⋃_{Λ compact} 𝕂_0(Λ)` (Definition 4.1). -/
theorem iUnion_coneSupportedIn_compact (d : ℕ) :
    (⋃ (Λ : Set (EuclideanSpace ℝ (Fin d))) (_ : IsCompact Λ), coneSupportedIn d Λ) = univ :=
  Set.ext fun η ↦ by
    simp only [mem_iUnion, mem_univ, iff_true, mem_coneSupportedIn]
    exact ⟨η.support, η.finite_support.isCompact, Subset.rfl⟩

/-- Covering `𝕂_0(ℝ^d) = ⋃_{Λ ∈ ℬ_c(ℝ^d)} 𝕂_0(Λ)` over relatively compact Borel sets. -/
theorem iUnion_coneSupportedIn_relCompact (d : ℕ) :
    (⋃ (Λ : Set (EuclideanSpace ℝ (Fin d))) (_ : MeasurableSet Λ ∧ IsCompact (closure Λ)),
      coneSupportedIn d Λ) = univ :=
  Set.ext fun η ↦ by
    have h := η.finite_support
    simp only [mem_iUnion, mem_univ, iff_true, mem_coneSupportedIn]
    exact ⟨η.support, ⟨h.isClosed.measurableSet, h.isClosed.closure_eq.symm ▸ h.isCompact⟩,
      Subset.rfl⟩

/-- Bounded Borel sets `ℬ_b(𝕂_0(ℝ^d))` (Definition 4.1(4)). -/
def IsBoundedFiniteConeSet {d : ℕ} (A : Set (FiniteRadonCone d)) : Prop :=
  MeasurableSet A ∧ ∃ Λ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Λ ∧
    ∃ N : ℕ, A ⊆ ⋃ n ≤ N, coneNPoint d n ∩ coneSupportedIn d Λ

@[simp, grind =]
theorem isBoundedFiniteConeSet_iff {d : ℕ} {A : Set (FiniteRadonCone d)} :
    IsBoundedFiniteConeSet A ↔
      MeasurableSet A ∧ ∃ Λ : Set (EuclideanSpace ℝ (Fin d)), IsCompact Λ ∧
        ∃ N : ℕ, A ⊆ ⋃ n ≤ N, coneNPoint d n ∩ coneSupportedIn d Λ := Iff.rfl

/-- Bounded Borel sets with compact marks `ℬ_cm(𝕂_0(ℝ^d))` (Definition 4.1(5)). -/
def IsCompactMarkConeSet {d : ℕ} (A : Set (FiniteRadonCone d)) : Prop :=
  IsBoundedFiniteConeSet A ∧ ∃ I : Set (PuncturedEuclidean d), IsCompact I ∧
    ∀ η ∈ A, ∀ x : η.support, η.velAtPunctured x.2 ∈ I

@[simp, grind =]
theorem isCompactMarkConeSet_iff {d : ℕ} {A : Set (FiniteRadonCone d)} :
    IsCompactMarkConeSet A ↔
      IsBoundedFiniteConeSet A ∧ ∃ I : Set (PuncturedEuclidean d), IsCompact I ∧
        ∀ η ∈ A, ∀ x : η.support, η.velAtPunctured x.2 ∈ I := Iff.rfl

/-- **Proposition 4.2(4)**: for any `A ⊆ Π_0(ℝ^d_0 × ℝ^d)`, `ℛ(A) ∈ ℬ_cm(𝕂_0(ℝ^d))` if and
only if `A ∈ ℬ_b(Π_0(ℝ^d_0 × ℝ^d))`. -/
theorem isCompactMarkConeSet_image_iff {d : ℕ} {A : Set (FinitePlatoSpace d)} :
    IsCompactMarkConeSet (reflectFiniteEquiv '' A) ↔ IsBoundedFinitePlatoSet A := by
  rw [isCompactMarkConeSet_iff, isBoundedFiniteConeSet_iff, isBoundedFinitePlatoSet_iff]
  constructor
  · rintro ⟨⟨hmA, Λ, hΛc, N, hsub⟩, I, hIc, hmark⟩
    refine ⟨reflectFiniteMeasurableEquiv.measurableEmbedding.measurableSet_image.mp hmA,
      I ×ˢ Λ, hIc.prod hΛc, N, fun γ hγ ↦ ?_⟩
    have hmem := hsub (mem_image_of_mem reflectFiniteEquiv hγ)
    simp only [mem_iUnion, mem_inter_iff, mem_coneNPoint, mem_coneSupportedIn,
      card_reflectFiniteEquiv, support_reflectFiniteEquiv] at hmem
    rcases hmem with ⟨n, hnN, hcard, hsupp⟩
    refine mem_iUnion₂.mpr ⟨n, hnN, mem_platoNPoint.mpr hcard, mem_platoSupportedIn.mpr
      fun p hp ↦ ?_⟩
    have hp' : p ∈ γ.toPlato.pts := γ.pts_def ▸ hp
    have hx : p.2 ∈ (reflectFiniteEquiv γ).support := by
      rw [support_reflectFiniteEquiv]
      exact PlatoSpace.mem_spatialSupport.mpr ⟨p.1, hp'⟩
    have hv : (reflectFiniteEquiv γ).velAtPunctured hx = p.1 := by
      apply PuncturedEuclidean.ext
      rw [FiniteRadonCone.val_velAtPunctured, velAt_reflectFiniteEquiv]
      exact γ.toPlato.velAt_eq_of_mem hp'
    exact ⟨hv ▸ hmark (reflectFiniteEquiv γ) (mem_image_of_mem _ hγ) ⟨p.2, hx⟩,
      hsupp (support_reflectFiniteEquiv γ ▸ hx)⟩
  · rintro ⟨hmA, W, hWc, N, hsub⟩
    refine ⟨⟨reflectFiniteMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hmA,
      Prod.snd '' W, hWc.image continuous_snd, N, ?_⟩,
      Prod.fst '' W, hWc.image continuous_fst, ?_⟩
    · rintro _ ⟨γ, hγ, rfl⟩
      have hmem := hsub hγ
      simp only [mem_iUnion, mem_inter_iff, mem_platoNPoint, mem_platoSupportedIn] at hmem
      rcases hmem with ⟨n, hnN, hcard, hpts⟩
      refine mem_iUnion₂.mpr ⟨n, hnN, by simpa using hcard, ?_⟩
      rw [mem_coneSupportedIn, support_reflectFiniteEquiv, PlatoSpace.spatialSupport_def,
        ← FinitePlatoSpace.pts_def]
      exact image_mono hpts
    · rintro _ ⟨γ, hγ, rfl⟩ ⟨x, hx⟩
      have hmem := hsub hγ
      simp only [mem_iUnion, mem_inter_iff, mem_platoNPoint, mem_platoSupportedIn] at hmem
      rcases hmem with ⟨_, _, _, hpts⟩
      have hx' : x ∈ γ.toPlato.spatialSupport := by simpa using hx
      obtain ⟨v, hv⟩ := PlatoSpace.mem_spatialSupport.mp hx'
      have hveq : (reflectFiniteEquiv γ).velAtPunctured hx = v := by
        apply PuncturedEuclidean.ext
        rw [FiniteRadonCone.val_velAtPunctured, velAt_reflectFiniteEquiv]
        exact γ.toPlato.velAt_eq_of_mem hv
      rw [hveq]
      exact mem_image_of_mem Prod.fst (hpts (γ.pts_def.symm ▸ hv))

/-- Dual form of **Proposition 4.2(4)** for `B ⊆ 𝕂_0(ℝ^d)`. -/
theorem isBoundedFinitePlatoSet_preimage_iff {d : ℕ} {B : Set (FiniteRadonCone d)} :
    IsBoundedFinitePlatoSet (reflectFiniteEquiv ⁻¹' B) ↔ IsCompactMarkConeSet B := by
  rw [← isCompactMarkConeSet_image_iff, image_preimage_eq B reflectFiniteEquiv.surjective]

end Subspaces

/-! ### 3. Velocity products, function & measure spaces on `𝕂_0(ℝ^d)`, and Proposition 4.5 -/

section FunctionAndMeasureSpaces

/-- Bijection between `η.supportFinset` and `(reflectFiniteEquiv.symm η).toFinset` for products. -/
theorem prod_supportFinset_velAtPunctured {d : ℕ} {β : Type*} [CommMonoid β]
    (η : FiniteRadonCone d) (f : PhaseSpace d → β) :
    (∏ x ∈ η.supportFinset.attach,
        f (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2), x.1)) =
      ∏ p ∈ (reflectFiniteEquiv.symm η).toFinset, f p := by
  have hmem_supp : ∀ p ∈ (reflectFiniteEquiv.symm η).toFinset, p.2 ∈ η.supportFinset := by
    intro p hp
    rw [FiniteRadonCone.mem_supportFinset, FiniteRadonCone.support_def,
      DiscreteRadonCone.support_eq_spatialSupport]
    have hp' : p ∈ (reflectEquiv.symm η.toCone).pts := by
      rw [← pts_reflectFiniteEquiv_symm]
      exact FinitePlatoSpace.mem_toFinset.mp hp
    exact PlatoSpace.mem_spatialSupport.mpr ⟨p.1, hp'⟩
  refine (Finset.prod_bij (fun p hp ↦ ⟨p.2, hmem_supp p hp⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun p₁ hp₁ p₂ hp₂ h ↦ snd_injOn_pts (reflectFiniteEquiv.symm η) hp₁ hp₂
      (congrArg Subtype.val h))
    (fun x _ ↦ ?_) (fun p hp ↦ ?_)).symm
  · have hx := FiniteRadonCone.mem_supportFinset.mp x.2
    have hpts : (η.velAtPunctured hx, x.1) ∈ (reflectFiniteEquiv.symm η).pts := by
      rw [pts_reflectFiniteEquiv_symm]
      exact η.toCone.puncturedVelAt_mem_pts hx
    exact ⟨(η.velAtPunctured hx, x.1), FinitePlatoSpace.mem_toFinset.mpr hpts, Subtype.ext rfl⟩
  · congr 1
    have hp' : p ∈ (reflectEquiv.symm η.toCone).pts := by
      rw [← pts_reflectFiniteEquiv_symm]
      exact FinitePlatoSpace.mem_toFinset.mp hp
    refine Prod.ext (PuncturedEuclidean.ext ?_) rfl
    rw [← PlatoSpace.velAt_eq_of_mem hp', ← DiscreteRadonCone.velAt_eq,
      FiniteRadonCone.val_velAtPunctured, FiniteRadonCone.velAt_def]

/-- Product conversion from `η.supportFinset` to `(reflectFiniteEquiv.symm η).toFinset`. -/
theorem prod_supportFinset_velAt {d : ℕ} {β : Type*} [CommMonoid β]
    (η : FiniteRadonCone d) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → β) :
    (∏ x ∈ η.supportFinset, g (η.toCone.velAt x) x) =
      ∏ p ∈ (reflectFiniteEquiv.symm η).toFinset, g p.1.val p.2 := by
  rw [← Finset.prod_attach η.supportFinset]
  exact prod_supportFinset_velAtPunctured η fun p ↦ g p.1.val p.2

/-- Product of velocity norms `∏_{x ∈ τ(η)} ‖v_x‖` on `𝕂_0(ℝ^d)` (Definition 4.3). -/
def velNormProd {d : ℕ} (η : FiniteRadonCone d) : ℝ :=
  ∏ x ∈ η.supportFinset, ‖η.toCone.velAt x‖

theorem velNormProd_def {d : ℕ} (η : FiniteRadonCone d) :
    velNormProd η = ∏ x ∈ η.supportFinset, ‖η.toCone.velAt x‖ := (rfl)

/-- Inverse velocity norm product `∏_{x ∈ τ(η)} ‖v_x‖⁻¹` on `𝕂_0(ℝ^d)` (Corollary 4.13). -/
def invVelProd {d : ℕ} (η : FiniteRadonCone d) : ℝ :=
  ∏ x ∈ η.supportFinset, ‖η.toCone.velAt x‖⁻¹

theorem invVelProd_def {d : ℕ} (η : FiniteRadonCone d) :
    invVelProd η = ∏ x ∈ η.supportFinset, ‖η.toCone.velAt x‖⁻¹ := (rfl)

@[simp, grind =] theorem velNormProd_zero {d : ℕ} : velNormProd (0 : FiniteRadonCone d) = 1 := by
  simp [velNormProd_def]

@[simp, grind =] theorem invVelProd_zero {d : ℕ} : invVelProd (0 : FiniteRadonCone d) = 1 := by
  simp [invVelProd_def]

theorem velNormProd_eq_lebesguePoissonExp {d : ℕ} (η : FiniteRadonCone d) :
    velNormProd η = lebesguePoissonExp (fun p : PhaseSpace d ↦ ‖p.1.val‖)
      (reflectFiniteEquiv.symm η) := by
  rw [velNormProd_def, lebesguePoissonExp_def]
  exact prod_supportFinset_velAt η fun v _ ↦ ‖v‖

theorem invVelProd_eq_lebesguePoissonExp {d : ℕ} (η : FiniteRadonCone d) :
    invVelProd η = lebesguePoissonExp (fun p : PhaseSpace d ↦ ‖p.1.val‖⁻¹)
      (reflectFiniteEquiv.symm η) := by
  rw [invVelProd_def, lebesguePoissonExp_def]
  exact prod_supportFinset_velAt η fun v _ ↦ ‖v‖⁻¹

@[fun_prop] theorem continuous_velNormProd {d : ℕ} : Continuous (velNormProd (d := d)) := by
  rw [show velNormProd = lebesguePoissonExp (fun p : PhaseSpace d ↦ ‖p.1.val‖) ∘
      reflectFiniteHomeomorph.symm from funext fun η ↦ velNormProd_eq_lebesguePoissonExp η]
  exact (continuous_lebesguePoissonExp
    (continuous_norm.comp (PuncturedEuclidean.continuous_val.comp continuous_fst))).comp
    reflectFiniteHomeomorph.symm.continuous

@[fun_prop] theorem measurable_velNormProd {d : ℕ} : Measurable (velNormProd (d := d)) :=
  continuous_velNormProd.measurable

@[fun_prop] theorem continuous_invVelProd {d : ℕ} : Continuous (invVelProd (d := d)) := by
  rw [show invVelProd = lebesguePoissonExp (fun p : PhaseSpace d ↦ ‖p.1.val‖⁻¹) ∘
      reflectFiniteHomeomorph.symm from funext fun η ↦ invVelProd_eq_lebesguePoissonExp η]
  exact (continuous_lebesguePoissonExp
    ((continuous_norm.comp (PuncturedEuclidean.continuous_val.comp continuous_fst)).inv₀
      fun p ↦ p.1.norm_ne_zero)).comp
    reflectFiniteHomeomorph.symm.continuous

@[fun_prop] theorem measurable_invVelProd {d : ℕ} : Measurable (invVelProd (d := d)) :=
  continuous_invVelProd.measurable

theorem velNormProd_pos {d : ℕ} (η : FiniteRadonCone d) : 0 < velNormProd η :=
  Finset.prod_pos fun x hx ↦ norm_pos_iff.mpr
    ((η.toCone.velAt_ne_zero_iff x).mpr (FiniteRadonCone.mem_supportFinset.mp hx))

theorem invVelProd_eq_inv {d : ℕ} (η : FiniteRadonCone d) :
    invVelProd η = (velNormProd η)⁻¹ := by
  rw [invVelProd_def, velNormProd_def, Finset.prod_inv_distrib]

theorem invVelProd_pos {d : ℕ} (η : FiniteRadonCone d) : 0 < invVelProd η := by
  rw [invVelProd_eq_inv]; exact inv_pos.mpr (velNormProd_pos η)

@[simp] theorem velNormProd_mul_invVelProd {d : ℕ} (η : FiniteRadonCone d) :
    velNormProd η * invVelProd η = 1 := by
  rw [invVelProd_eq_inv, mul_inv_cancel₀ (velNormProd_pos η).ne']

/-- Mark-indicator product `∏_{x ∈ τ(η)} 1_I(v_x)` for `I ⊆ ℝ^d_0` (Definition 4.3(4)). -/
def markIndicatorProd {d : ℕ} (I : Set (PuncturedEuclidean d)) (η : FiniteRadonCone d) : ℝ :=
  ∏ x ∈ η.supportFinset.attach,
    I.indicator (1 : PuncturedEuclidean d → ℝ)
      (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2))

theorem markIndicatorProd_def {d : ℕ} (I : Set (PuncturedEuclidean d)) (η : FiniteRadonCone d) :
    markIndicatorProd I η =
      ∏ x ∈ η.supportFinset.attach,
        I.indicator (1 : PuncturedEuclidean d → ℝ)
          (η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2)) := (rfl)

theorem markIndicatorProd_eq_prod_toFinset {d : ℕ} (I : Set (PuncturedEuclidean d))
    (η : FiniteRadonCone d) :
    markIndicatorProd I η =
      ∏ p ∈ (reflectFiniteEquiv.symm η).toFinset, I.indicator 1 p.1 :=
  prod_supportFinset_velAtPunctured η fun p ↦ I.indicator 1 p.1

theorem markIndicatorProd_eq_prod_supportFinset {d : ℕ} (I : Set (PuncturedEuclidean d))
    (η : FiniteRadonCone d) :
    markIndicatorProd I η =
      ∏ x ∈ η.supportFinset,
        (PuncturedEuclidean.val '' I).indicator 1 (η.toCone.velAt x) := by
  rw [markIndicatorProd_def, ← Finset.prod_attach η.supportFinset]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hmem : η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2) ∈ I ↔
      η.toCone.velAt x.1 ∈ PuncturedEuclidean.val '' I := by
    rw [← FiniteRadonCone.velAt_def, ← FiniteRadonCone.val_velAtPunctured η
      (FiniteRadonCone.mem_supportFinset.mp x.2)]
    exact (PuncturedEuclidean.isOpenEmbedding_val.injective.mem_set_image).symm
  by_cases h : η.velAtPunctured (FiniteRadonCone.mem_supportFinset.mp x.2) ∈ I <;>
    simp [h, hmem.mp, mt hmem.mpr]

@[fun_prop] theorem measurable_markIndicatorProd {d : ℕ} {I : Set (PuncturedEuclidean d)}
    (hI : MeasurableSet I) : Measurable (markIndicatorProd I) := by
  rw [show markIndicatorProd I = lebesguePoissonExp (fun p : PhaseSpace d ↦ I.indicator 1 p.1) ∘
      reflectFiniteEquiv.symm from funext fun η ↦ by
        rw [Function.comp_apply, lebesguePoissonExp_def, markIndicatorProd_eq_prod_toFinset]]
  exact (measurable_lebesguePoissonExp
    ((measurable_const.indicator hI).comp measurable_fst)).comp measurable_reflectFiniteEquiv_symm

theorem markIndicatorProd_nonneg {d : ℕ} (I : Set (PuncturedEuclidean d))
    (η : FiniteRadonCone d) : 0 ≤ markIndicatorProd I η := by
  rw [markIndicatorProd_eq_prod_toFinset]
  exact Finset.prod_nonneg fun p _ ↦ by by_cases hp : p.1 ∈ I <;> simp [hp]

theorem markIndicatorProd_le_one {d : ℕ} (I : Set (PuncturedEuclidean d))
    (η : FiniteRadonCone d) : markIndicatorProd I η ≤ 1 := by
  rw [markIndicatorProd_eq_prod_toFinset]
  exact Finset.prod_le_one₀ (fun p _ ↦ by by_cases hp : p.1 ∈ I <;> simp [hp])
    fun p _ ↦ by by_cases hp : p.1 ∈ I <;> simp [hp]

/-- Key identity `1_{𝕂_0(Λ)}(η) ∏_{x ∈ τ(η)} 1_I(v_x) = 1_{Π_0(I × Λ)}(ℛ⁻¹ η)`
(`main.tex`, eq. line 903). -/
theorem indicator_coneSupportedIn_mul_markIndicatorProd {d : ℕ} (I : Set (PuncturedEuclidean d))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (η : FiniteRadonCone d) :
    (coneSupportedIn d Λ).indicator 1 η * markIndicatorProd I η =
      (platoSupportedIn d (I ×ˢ Λ)).indicator 1 (reflectFiniteEquiv.symm η) := by
  let γ := reflectFiniteEquiv.symm η
  have hη : η = reflectFiniteEquiv γ := (reflectFiniteEquiv.apply_symm_apply η).symm
  rw [markIndicatorProd_eq_prod_toFinset]
  by_cases hsub : γ ∈ platoSupportedIn d (I ×ˢ Λ)
  · have hsub' : γ.pts ⊆ I ×ˢ Λ := mem_platoSupportedIn.mp hsub
    have hΛ : η ∈ coneSupportedIn d Λ := by
      rw [hη, mem_coneSupportedIn, support_reflectFiniteEquiv, PlatoSpace.spatialSupport_def,
        ← FinitePlatoSpace.pts_def]
      rintro _ ⟨p, hp, rfl⟩; exact (hsub' hp).2
    have hprod : ∏ p ∈ γ.toFinset, I.indicator (1 : PuncturedEuclidean d → ℝ) p.1 = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have hpI : p.1 ∈ I := (hsub' (FinitePlatoSpace.mem_toFinset.mp hp)).1
        simp [hpI]
    simp [γ, hsub, hΛ, hprod]
  · simp only [γ, indicator_of_notMem hsub, mul_eq_zero]
    obtain ⟨p, hpγ, hpnot⟩ := not_subset.mp (mt mem_platoSupportedIn.mpr hsub)
    by_cases hpI : p.1 ∈ I
    · left
      have hpΛ : p.2 ∉ Λ := fun h ↦ hpnot ⟨hpI, h⟩
      exact indicator_of_notMem (f := (1 : FiniteRadonCone d → ℝ)) fun hΛ ↦
        hpΛ (mem_coneSupportedIn.mp hΛ (by
          rw [hη, support_reflectFiniteEquiv]
          exact PlatoSpace.mem_spatialSupport.mpr ⟨p.1, γ.pts_def ▸ hpγ⟩))
    · right
      exact Finset.prod_eq_zero (FinitePlatoSpace.mem_toFinset.mpr hpγ) (by simp [hpI])

/-- Space `B_ls(𝕂_0(ℝ^d))` of measurable bounded functions with local support
(Definition 4.3(1)). -/
def IsBoundedLocalSupportK {d : ℕ} (G : FiniteRadonCone d → ℝ) : Prop :=
  Measurable G ∧ ∃ C > 0, ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
    MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
    ∀ η, |G η| ≤ C * (coneSupportedIn d Λ).indicator 1 η * velNormProd η

@[simp, grind =]
theorem isBoundedLocalSupportK_iff {d : ℕ} {G : FiniteRadonCone d → ℝ} :
    IsBoundedLocalSupportK G ↔
      Measurable G ∧ ∃ C > 0, ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
        ∀ η, |G η| ≤ C * (coneSupportedIn d Λ).indicator 1 η * velNormProd η := Iff.rfl

/-- Space `B_bs(𝕂_0(ℝ^d))` of measurable bounded functions with bounded support
(Definition 4.3(2)). -/
def IsBoundedBoundedSupportK {d : ℕ} (G : FiniteRadonCone d → ℝ) : Prop :=
  Measurable G ∧ ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
    MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ η, |G η| ≤ C * (coneSupportedIn d Λ).indicator 1 η *
        {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η

@[simp, grind =]
theorem isBoundedBoundedSupportK_iff {d : ℕ} {G : FiniteRadonCone d → ℝ} :
    IsBoundedBoundedSupportK G ↔
      Measurable G ∧ ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
        ∃ (N : ℕ) (C : ℝ), 0 < C ∧
          ∀ η, |G η| ≤ C * (coneSupportedIn d Λ).indicator 1 η *
            {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η := Iff.rfl

/-- Modified bounded-support space `B̃_bs(𝕂_0(ℝ^d))` weighted by `velNormProd`
(Definition 4.3(3)). -/
def IsModifiedBoundedSupportK {d : ℕ} (G : FiniteRadonCone d → ℝ) : Prop :=
  Measurable G ∧ ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
    MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ η, |G η| ≤ C * (coneSupportedIn d Λ).indicator 1 η *
        {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η * velNormProd η

@[simp, grind =]
theorem isModifiedBoundedSupportK_iff {d : ℕ} {G : FiniteRadonCone d → ℝ} :
    IsModifiedBoundedSupportK G ↔
      Measurable G ∧ ∃ Λ : Set (EuclideanSpace ℝ (Fin d)),
        MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
        ∃ (N : ℕ) (C : ℝ), 0 < C ∧
          ∀ η, |G η| ≤ C * (coneSupportedIn d Λ).indicator 1 η *
            {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η * velNormProd η := Iff.rfl

/-- Inclusion `B̃_bs(𝕂_0(ℝ^d)) ⊂ B_ls(𝕂_0(ℝ^d))` (Definition 4.3(3)). -/
theorem IsModifiedBoundedSupportK.isBoundedLocalSupportK {d : ℕ} {G : FiniteRadonCone d → ℝ}
    (hG : IsModifiedBoundedSupportK G) : IsBoundedLocalSupportK G := by
  rcases hG with ⟨hm, Λ, hΛm, hΛc, N, C, hC, hbd⟩
  refine ⟨hm, C, hC, Λ, hΛm, hΛc, fun η ↦ (hbd η).trans ?_⟩
  have hnn : 0 ≤ C * (coneSupportedIn d Λ).indicator 1 η := by
    by_cases h : η ∈ coneSupportedIn d Λ <;> simp [h, hC.le]
  have hv := (velNormProd_pos η).le
  by_cases hc : η.card ≤ N <;> simp [hc, mul_nonneg hnn hv]

/-- Space `B_cm(𝕂_0(ℝ^d))` of bounded measurable functions with compact mark support
(Definition 4.3(4)). -/
def IsCompactMarkSupportK {d : ℕ} (G : FiniteRadonCone d → ℝ) : Prop :=
  IsBoundedBoundedSupportK G ∧ ∃ I : Set (PuncturedEuclidean d), IsCompact I ∧
    ∃ Λ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
      ∃ (N : ℕ) (C : ℝ), 0 < C ∧
        ∀ η, |G η| ≤ C * (coneSupportedIn d Λ).indicator 1 η *
          {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η * markIndicatorProd I η

@[simp, grind =]
theorem isCompactMarkSupportK_iff {d : ℕ} {G : FiniteRadonCone d → ℝ} :
    IsCompactMarkSupportK G ↔
      IsBoundedBoundedSupportK G ∧ ∃ I : Set (PuncturedEuclidean d), IsCompact I ∧
        ∃ Λ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Λ ∧ IsCompact (closure Λ) ∧
          ∃ (N : ℕ) (C : ℝ), 0 < C ∧
            ∀ η, |G η| ≤ C * (coneSupportedIn d Λ).indicator 1 η *
              {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η * markIndicatorProd I η :=
  Iff.rfl

/-- Inclusion `B_cm(𝕂_0(ℝ^d)) ⊂ B̃_bs(𝕂_0(ℝ^d))`. -/
theorem IsCompactMarkSupportK.isModifiedBoundedSupportK {d : ℕ} {G : FiniteRadonCone d → ℝ}
    (hG : IsCompactMarkSupportK G) : IsModifiedBoundedSupportK G := by
  rcases hG with ⟨⟨hm, _⟩, I, hIc, Λ, hΛm, hΛc, N, C, hC, hbd⟩
  obtain ⟨a, _, ha, hbounds⟩ := PuncturedEuclidean.exists_norm_bounds_of_isCompact hIc
  let M : ℝ := max 1 a⁻¹
  have hM1 : 1 ≤ M := le_max_left 1 a⁻¹
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  refine ⟨hm, Λ, hΛm, hΛc, N, C * M ^ N, mul_pos hC (pow_pos hM0 N), fun η ↦ (hbd η).trans ?_⟩
  by_cases hcard : η.card ≤ N
  · by_cases hΛ : η ∈ coneSupportedIn d Λ
    · simp only [hΛ, indicator_of_mem, Pi.one_apply, mul_one, mem_ofPred_eq, hcard]
      have hmark : markIndicatorProd I η ≤ M ^ N * velNormProd η := by
        by_cases hall : ∀ p ∈ (reflectFiniteEquiv.symm η).toFinset, p.1 ∈ I
        · have h1 : markIndicatorProd I η = 1 := by
            rw [markIndicatorProd_eq_prod_toFinset]
            exact Finset.prod_eq_one fun p hp ↦ by simp [hall p hp]
          have h2 : (1 : ℝ) ≤ M ^ η.card * velNormProd η := by
            rw [velNormProd_eq_lebesguePoissonExp, lebesguePoissonExp_def,
              ← card_reflectFiniteEquiv_symm η, FinitePlatoSpace.card_def,
              ← Finset.prod_const, ← Finset.prod_mul_distrib]
            refine Finset.prod_induction (fun p : PhaseSpace d ↦ M * ‖p.1.val‖) (fun x ↦ 1 ≤ x)
              (fun _ _ ha hb ↦ by nlinarith) le_rfl fun p hp ↦ ?_
            have hva : a ≤ ‖p.1.val‖ := (hbounds p.1 (hall p hp)).1
            calc (1 : ℝ) = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
              _ ≤ a⁻¹ * ‖p.1.val‖ := mul_le_mul_of_nonneg_left hva (inv_nonneg.mpr ha.le)
              _ ≤ M * ‖p.1.val‖ :=
                mul_le_mul_of_nonneg_right (le_max_right 1 a⁻¹) (norm_nonneg _)
          rw [h1]
          exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hcard)
            (velNormProd_pos η).le)
        · push Not at hall
          rcases hall with ⟨p, hp, hpI⟩
          have h0 : markIndicatorProd I η = 0 := by
            rw [markIndicatorProd_eq_prod_toFinset]
            exact Finset.prod_eq_zero hp (by simp [hpI])
          rw [h0]
          exact mul_nonneg (pow_nonneg hM0.le N) (velNormProd_pos η).le
      calc C * markIndicatorProd I η
          ≤ C * (M ^ N * velNormProd η) := mul_le_mul_of_nonneg_left hmark hC.le
        _ = C * M ^ N * velNormProd η := by ring
    · simp [hΛ]
  · simp [hcard]

/-- Inclusion `B_cm(𝕂_0(ℝ^d)) ⊂ B_ls(𝕂_0(ℝ^d))`. -/
theorem IsCompactMarkSupportK.isBoundedLocalSupportK {d : ℕ} {G : FiniteRadonCone d → ℝ}
    (hG : IsCompactMarkSupportK G) : IsBoundedLocalSupportK G :=
  hG.isModifiedBoundedSupportK.isBoundedLocalSupportK

/-- Locally finite measures `ℳ_lf(𝕂_0(ℝ^d))` on `FiniteRadonCone d` (Definition 4.3(5)). -/
def IsLocallyFiniteMeasureK0 {d : ℕ} (ρ : Measure (FiniteRadonCone d)) : Prop :=
  ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Λ → IsCompact (closure Λ) →
    ∀ m : ℕ, ρ (coneNPoint d m ∩ coneSupportedIn d Λ) < ⊤

@[simp, grind =]
theorem isLocallyFiniteMeasureK0_iff {d : ℕ} {ρ : Measure (FiniteRadonCone d)} :
    IsLocallyFiniteMeasureK0 ρ ↔
      ∀ Λ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Λ → IsCompact (closure Λ) →
        ∀ m : ℕ, ρ (coneNPoint d m ∩ coneSupportedIn d Λ) < ⊤ := Iff.rfl

/-- Equivalence of `IsLocallyFiniteMeasureK0` with finiteness on `ℬ_b(𝕂_0(ℝ^d))`
(Definition 4.3(5)). -/
theorem isLocallyFiniteMeasureK0_iff_forall_isBoundedFiniteConeSet {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} :
    IsLocallyFiniteMeasureK0 ρ ↔
      ∀ A : Set (FiniteRadonCone d), IsBoundedFiniteConeSet A → ρ A < ⊤ := by
  refine ⟨fun hρ A ⟨_, Λ, hΛc, N, hAsub⟩ ↦ ?_, fun hρ Λ hΛm hΛc m ↦ hρ _
    ⟨(measurableSet_coneNPoint d m).inter (measurableSet_coneSupportedIn hΛm), closure Λ, hΛc, m,
      fun η ⟨hc, hs⟩ ↦ mem_iUnion₂.mpr ⟨m, le_rfl, hc, hs.trans subset_closure⟩⟩⟩
  have hcov : (⋃ n ≤ N, coneNPoint d n ∩ coneSupportedIn d Λ) =
      ⋃ n ∈ Finset.range (N + 1), coneNPoint d n ∩ coneSupportedIn d Λ := by ext η; simp
  exact ((measure_mono (hcov ▸ hAsub)).trans (measure_biUnion_finset_le _ _)).trans_lt
    (ENNReal.sum_lt_top.mpr fun n _ ↦ hρ Λ hΛc.isClosed.measurableSet
      (hΛc.isClosed.closure_eq.symm ▸ hΛc) n)

/-- Mark-locally finite measures `ℳ_mlf(𝕂_0(ℝ^d))` on `FiniteRadonCone d` (Definition 4.3(6)). -/
def IsMarkLocallyFiniteMeasureK0 {d : ℕ} (ρ : Measure (FiniteRadonCone d)) : Prop :=
  ∀ A : Set (FiniteRadonCone d), IsCompactMarkConeSet A → ρ A < ⊤

@[simp, grind =]
theorem isMarkLocallyFiniteMeasureK0_iff {d : ℕ} {ρ : Measure (FiniteRadonCone d)} :
    IsMarkLocallyFiniteMeasureK0 ρ ↔
      ∀ A : Set (FiniteRadonCone d), IsCompactMarkConeSet A → ρ A < ⊤ := Iff.rfl

/-- Every locally finite measure on `𝕂_0(ℝ^d)` is mark-locally finite (Definition 4.3(6)). -/
theorem IsLocallyFiniteMeasureK0.isMarkLocallyFiniteMeasureK0 {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} (hρ : IsLocallyFiniteMeasureK0 ρ) :
    IsMarkLocallyFiniteMeasureK0 ρ := fun A hA ↦
  (isLocallyFiniteMeasureK0_iff_forall_isBoundedFiniteConeSet.mp hρ) A hA.1

/-- Pushforward `(ℛ F)(η) = F(ℛ⁻¹ η)` of functions from `Π_0` to `𝕂_0` (Definition 4.4). -/
@[expose] def reflectFun {d : ℕ} (F : FinitePlatoSpace d → ℝ) : FiniteRadonCone d → ℝ :=
  F ∘ reflectFiniteEquiv.symm

theorem reflectFun_def {d : ℕ} (F : FinitePlatoSpace d → ℝ) :
    reflectFun F = F ∘ reflectFiniteEquiv.symm := (rfl)

@[simp, grind =] theorem reflectFun_apply {d : ℕ} (F : FinitePlatoSpace d → ℝ)
    (η : FiniteRadonCone d) : reflectFun F η = F (reflectFiniteEquiv.symm η) := (rfl)

/-- Pullback `(ℛ⁻¹ G)(γ) = G(ℛ γ)` of functions from `𝕂_0` to `Π_0` (Definition 4.4). -/
@[expose] def unreflectFun {d : ℕ} (G : FiniteRadonCone d → ℝ) : FinitePlatoSpace d → ℝ :=
  G ∘ reflectFiniteEquiv

theorem unreflectFun_def {d : ℕ} (G : FiniteRadonCone d → ℝ) :
    unreflectFun G = G ∘ reflectFiniteEquiv := (rfl)

@[simp, grind =] theorem unreflectFun_apply {d : ℕ} (G : FiniteRadonCone d → ℝ)
    (γ : FinitePlatoSpace d) : unreflectFun G γ = G (reflectFiniteEquiv γ) := (rfl)

@[simp] theorem unreflectFun_reflectFun {d : ℕ} (F : FinitePlatoSpace d → ℝ) :
    unreflectFun (reflectFun F) = F := by
  ext γ; simp

@[simp] theorem reflectFun_unreflectFun {d : ℕ} (G : FiniteRadonCone d → ℝ) :
    reflectFun (unreflectFun G) = G := by
  ext η; simp

private def scaledUnitVel {d : ℕ} (hd : 0 < d) (c : ℝ) (hc : c ≠ 0) : PuncturedEuclidean d :=
  ⟨c • EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp [hc] at h0⟩

private lemma norm_scaledUnitVel {d : ℕ} (hd : 0 < d) (c : ℝ) (hc : c ≠ 0) :
    ‖(scaledUnitVel hd c hc).val‖ = |c| := by
  simp [scaledUnitVel, norm_smul, PiLp.norm_single]

private def nPointWithVel {d : ℕ} (hd : 0 < d) (v : PuncturedEuclidean d) (n : ℕ) :
    FinitePlatoSpace d :=
  tupleToFinitePlato n
    ⟨fun i : Fin n ↦
        (v, (((i : ℝ) / (n + 1 : ℝ)) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))),
      fun i j h ↦ by
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
        simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one] at h0
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        have hi : (i : ℝ) = (j : ℝ) := by
          have := congrArg (· * (n + 1 : ℝ)) h0
          rwa [div_mul_cancel₀ _ hpos, div_mul_cancel₀ _ hpos] at this
        exact Fin.ext (by exact_mod_cast hi)⟩

private lemma pts_nPointWithVel_subset {d : ℕ} (hd : 0 < d) (v : PuncturedEuclidean d) (n : ℕ) :
    (nPointWithVel hd v n).pts ⊆
      ({v} : Set (PuncturedEuclidean d)) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [nPointWithVel, pts_tupleToFinitePlato, range_subset_iff]
  intro i
  refine ⟨mem_singleton _, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast le_trans i.isLt.le (Nat.le_succ n))

/-- **Proposition 4.5(1a)**: for `d > 0`, `ℛ(B_ls(Π_0(ℝ^d_0 × ℝ^d))) ⊄ B_ls(𝕂_0(ℝ^d))`. -/
theorem exists_isBoundedLocalSupportPi_not_isBoundedLocalSupportK_reflectFun {d : ℕ} (hd : 0 < d) :
    ∃ F : FinitePlatoSpace d → ℝ,
      IsBoundedLocalSupportPi F ∧ ¬ IsBoundedLocalSupportK (reflectFun F) := by
  let v₀ := scaledUnitVel hd (1 / 2) (by norm_num)
  let W : Set (PhaseSpace d) :=
    ({v₀} : Set (PuncturedEuclidean d)) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hWc : IsCompact W := isCompact_singleton.prod (isCompact_closedBall 0 1)
  have hWm : MeasurableSet W := hWc.isClosed.measurableSet
  let F : FinitePlatoSpace d → ℝ := (platoSupportedIn d W).indicator 1
  refine ⟨F, isBoundedLocalSupportPi_iff.mpr
    ⟨measurable_const.indicator (measurableSet_platoSupportedIn hWm), 1, zero_lt_one,
      W, hWm, hWc.isClosed.closure_eq.symm ▸ hWc, fun γ ↦ by
        by_cases h : γ ∈ platoSupportedIn d W <;> simp [F, h]⟩, ?_⟩
  rintro ⟨_, C, hC, Λ', _, _, hbd⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let γ := nPointWithVel hd v₀ n
  let η := reflectFiniteEquiv γ
  have hF : reflectFun F η = 1 := by
    simp only [η, reflectFun_apply, reflectFiniteEquiv.symm_apply_apply]
    exact indicator_of_mem (mem_platoSupportedIn.mpr (pts_nPointWithVel_subset hd v₀ n)) 1
  have hvel : velNormProd η = (1 / 2 : ℝ) ^ n := by
    rw [velNormProd_eq_lebesguePoissonExp, lebesguePoissonExp_def]
    simp only [η, reflectFiniteEquiv.symm_apply_apply]
    have hcongr : ∀ p ∈ γ.toFinset, ‖p.1.val‖ = (1 / 2 : ℝ) := fun p hp ↦ by
      have hpW := pts_nPointWithVel_subset hd v₀ n (FinitePlatoSpace.mem_toFinset.mp hp)
      rw [mem_singleton_iff.mp hpW.1, norm_scaledUnitVel]; norm_num
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, ← FinitePlatoSpace.card_def,
      show γ.card = n from card_tupleToFinitePlato _]
  have hle := hbd η
  rw [hF, abs_one, hvel] at hle
  have hind : (coneSupportedIn d Λ').indicator (1 : FiniteRadonCone d → ℝ) η ≤ 1 := by
    by_cases h : η ∈ coneSupportedIn d Λ' <;> simp [h]
  have hle' : (1 : ℝ) ≤ C * (1 / 2 : ℝ) ^ n :=
    hle.trans (mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left hind hC.le) (by positivity))
  have hpow : (2 : ℝ) ^ n ≤ C := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n := (one_mul _).symm
      _ ≤ (C * (1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hle' hpos.le
      _ = C * ((1 / 2 : ℝ) * 2) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = C := by norm_num
  have hgt : C < (2 : ℝ) ^ n := hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
  linarith

/-- **Proposition 4.5(1b)**: for `d > 0`, `ℛ⁻¹(B_ls(𝕂_0(ℝ^d))) ⊄ B_ls(Π_0(ℝ^d_0 × ℝ^d))`. -/
theorem exists_isBoundedLocalSupportK_not_isBoundedLocalSupportPi_unreflectFun {d : ℕ}
    (hd : 0 < d) :
    ∃ G : FiniteRadonCone d → ℝ,
      IsBoundedLocalSupportK G ∧ ¬ IsBoundedLocalSupportPi (unreflectFun G) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hBc : IsCompact B := isCompact_closedBall 0 1
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  let G : FiniteRadonCone d → ℝ := fun η ↦ (coneSupportedIn d B).indicator 1 η * velNormProd η
  refine ⟨G, ⟨(measurable_const.indicator (measurableSet_coneSupportedIn hBm)).mul
    measurable_velNormProd, 1, zero_lt_one, B, hBm, hBc.isClosed.closure_eq.symm ▸ hBc, fun η ↦ by
      have hv := (velNormProd_pos η).le
      by_cases h : η ∈ coneSupportedIn d B <;> simp [G, h, abs_of_nonneg hv]⟩, ?_⟩
  intro hPi
  rcases isBoundedLocalSupportPi_iff.mp hPi with ⟨_, C, hC, W, _, _, hbd⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let vm := scaledUnitVel hd (m + 1 : ℝ) (by positivity)
  let γ := FinitePlatoSpace.singleton (vm, 0)
  have hval : unreflectFun G γ = m + 1 := by
    simp only [unreflectFun_apply, γ, FiniteRadonCone.reflectFiniteEquiv_singleton, G]
    have hsupp : FiniteRadonCone.single vm 0 ∈ coneSupportedIn d B := by
      simp [B]
    rw [indicator_of_mem hsupp, Pi.one_apply, one_mul, velNormProd_def,
      FiniteRadonCone.supportFinset_single, Finset.prod_singleton, FiniteRadonCone.toCone_single,
      DiscreteRadonCone.velAt_single_self, norm_scaledUnitVel,
      abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
  have hle := hbd γ
  rw [hval, abs_of_pos (by positivity : (0 : ℝ) < m + 1)] at hle
  have hleC : C * (platoSupportedIn d W).indicator 1 γ ≤ C := by
    by_cases h : γ ∈ platoSupportedIn d W <;> simp [h, hC.le]
  linarith [hle.trans hleC, show (m : ℝ) < m + 1 by linarith]

/-- **Proposition 4.5(2)**: `G ∈ B_cm(𝕂_0(ℝ^d))` if and only if `ℛ⁻¹ G ∈ B_bs(Π_0(ℝ^d_0 × ℝ^d))`. -/
theorem isCompactMarkSupportK_iff_isBoundedBoundedSupportPi {d : ℕ} {G : FiniteRadonCone d → ℝ} :
    IsCompactMarkSupportK G ↔ IsBoundedBoundedSupportPi (unreflectFun G) := by
  rw [isCompactMarkSupportK_iff, isBoundedBoundedSupportK_iff, isBoundedBoundedSupportPi_iff]
  constructor
  · rintro ⟨⟨hmG, _⟩, I, hIc, Λ, hΛm, hΛc, N, C, hC, hbd⟩
    refine ⟨hmG.comp measurable_reflectFiniteEquiv, I ×ˢ Λ,
      hIc.isClosed.measurableSet.prod hΛm, ?_, N, C, hC, fun γ ↦ ?_⟩
    · rw [closure_prod_eq, hIc.isClosed.closure_eq]
      exact hIc.prod hΛc
    · have h := hbd (reflectFiniteEquiv γ)
      have hind := indicator_coneSupportedIn_mul_markIndicatorProd I Λ (reflectFiniteEquiv γ)
      simp only [reflectFiniteEquiv.symm_apply_apply] at hind
      have hcard : ({ξ : FiniteRadonCone d | ξ.card ≤ N}).indicator (1 : FiniteRadonCone d → ℝ)
          (reflectFiniteEquiv γ) =
          ({ξ : FinitePlatoSpace d | ξ.card ≤ N}).indicator 1 γ := by
        by_cases hc : γ.card ≤ N <;> simp [hc]
      calc |unreflectFun G γ|
          ≤ C * (coneSupportedIn d Λ).indicator 1 (reflectFiniteEquiv γ) *
              {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 (reflectFiniteEquiv γ) *
              markIndicatorProd I (reflectFiniteEquiv γ) := h
        _ = C * ((coneSupportedIn d Λ).indicator 1 (reflectFiniteEquiv γ) *
              markIndicatorProd I (reflectFiniteEquiv γ)) *
              {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 (reflectFiniteEquiv γ) := by ring
        _ = C * (platoSupportedIn d (I ×ˢ Λ)).indicator 1 γ *
              {ξ : FinitePlatoSpace d | ξ.card ≤ N}.indicator 1 γ := by rw [hind, hcard]
  · rintro ⟨hmF, W, _, hWc, N, C, hC, hbd⟩
    have hmG : Measurable G := by
      rw [← reflectFun_unreflectFun G]
      exact hmF.comp measurable_reflectFiniteEquiv_symm
    let I : Set (PuncturedEuclidean d) := Prod.fst '' closure W
    let Λ : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' closure W
    have hIc : IsCompact I := hWc.image continuous_fst
    have hΛc : IsCompact Λ := hWc.image continuous_snd
    have hΛm : MeasurableSet Λ := hΛc.isClosed.measurableSet
    have hΛcl : IsCompact (closure Λ) := hΛc.isClosed.closure_eq.symm ▸ hΛc
    have hcm : ∀ η : FiniteRadonCone d,
        |G η| ≤ C * (coneSupportedIn d Λ).indicator 1 η *
          {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η * markIndicatorProd I η := by
      intro η
      let γ := reflectFiniteEquiv.symm η
      have h := hbd γ
      have hWsub : platoSupportedIn d W ⊆ platoSupportedIn d (I ×ˢ Λ) := fun ζ hζ ↦
        mem_platoSupportedIn.mpr fun p hp ↦
          ⟨mem_image_of_mem Prod.fst (subset_closure (mem_platoSupportedIn.mp hζ hp)),
           mem_image_of_mem Prod.snd (subset_closure (mem_platoSupportedIn.mp hζ hp))⟩
      have hind_le : (platoSupportedIn d W).indicator (1 : FinitePlatoSpace d → ℝ) γ ≤
          (platoSupportedIn d (I ×ˢ Λ)).indicator 1 γ :=
        indicator_le_indicator_of_subset hWsub (fun _ ↦ zero_le_one) γ
      have hcard : ({ξ : FinitePlatoSpace d | ξ.card ≤ N}).indicator (1 : FinitePlatoSpace d → ℝ) γ
          = ({ξ : FiniteRadonCone d | ξ.card ≤ N}).indicator 1 η := by
        by_cases hc : η.card ≤ N <;> simp [γ, hc]
      have hcard_nn : 0 ≤ ({ξ : FinitePlatoSpace d | ξ.card ≤ N}).indicator
          (1 : FinitePlatoSpace d → ℝ) γ := by
        by_cases hc : γ.card ≤ N <;> simp [hc]
      calc |G η| = |unreflectFun G γ| := by simp [γ]
        _ ≤ C * (platoSupportedIn d W).indicator 1 γ *
              {ξ : FinitePlatoSpace d | ξ.card ≤ N}.indicator 1 γ := h
        _ ≤ C * (platoSupportedIn d (I ×ˢ Λ)).indicator 1 γ *
              {ξ : FinitePlatoSpace d | ξ.card ≤ N}.indicator 1 γ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hind_le hC.le) hcard_nn
        _ = C * ((coneSupportedIn d Λ).indicator 1 η * markIndicatorProd I η) *
              {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η := by
            rw [← indicator_coneSupportedIn_mul_markIndicatorProd I Λ η, hcard]
        _ = C * (coneSupportedIn d Λ).indicator 1 η *
              {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η * markIndicatorProd I η := by ring
    refine ⟨⟨hmG, Λ, hΛm, hΛcl, N, C, hC, fun η ↦ (hcm η).trans ?_⟩,
      I, hIc, Λ, hΛm, hΛcl, N, C, hC, hcm⟩
    have hnn : 0 ≤ C * (coneSupportedIn d Λ).indicator 1 η *
        {ξ : FiniteRadonCone d | ξ.card ≤ N}.indicator 1 η := by
      refine mul_nonneg (mul_nonneg hC.le ?_) ?_
      · by_cases h : η ∈ coneSupportedIn d Λ <;> simp [h]
      · by_cases h : η.card ≤ N <;> simp [h]
    simpa using mul_le_mul_of_nonneg_left (markIndicatorProd_le_one I η) hnn

/-- **Proposition 4.5(2)** (set equality): `ℛ(B_bs(Π_0(ℝ^d_0 × ℝ^d))) = B_cm(𝕂_0(ℝ^d))`. -/
theorem image_reflectFun_isBoundedBoundedSupportPi (d : ℕ) :
    reflectFun '' {F : FinitePlatoSpace d → ℝ | IsBoundedBoundedSupportPi F} =
      {G : FiniteRadonCone d → ℝ | IsCompactMarkSupportK G} := by
  ext G
  simp only [mem_image, mem_ofPred_eq, isCompactMarkSupportK_iff_isBoundedBoundedSupportPi]
  exact ⟨by rintro ⟨F, hF, rfl⟩; simpa using hF,
    fun hG ↦ ⟨unreflectFun G, hG, reflectFun_unreflectFun G⟩⟩

end FunctionAndMeasureSpaces

end Papers.arxiv_2212_11902
