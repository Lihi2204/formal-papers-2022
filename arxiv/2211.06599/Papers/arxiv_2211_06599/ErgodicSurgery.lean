module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Slow convergences of
   ergodic averages", arXiv:2211.06599, https://arxiv.org/abs/2211.06599. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06599.Defs
public import Papers.arxiv_2211_06599.AlpernTower
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.InducedMap
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ergodic Automorphisms, Induced Subtype Maps, and Tower-Top Surgery

This module constructs the ergodic transformation infrastructure required in Theorem 3 of
`arXiv:2211.06599` (lines 105–165):
1. Existence of an ergodic measure-preserving measurable automorphism on any atomless standard
   Borel probability space (`exists_ergodic_measurableEquiv_standardBorel`).
2. Existence of an ergodic measure-preserving measurable automorphism on any positive-measure
   measurable subset via Kakutani's first-return induced transformation
   (`exists_ergodic_subtype_of_pos`).
3. Existence of a countable measurable partition with prescribed positive weights summing to `1`
   (`exists_countable_measurable_partition_pos`).
4. Inductive top-level surgery merging an ergodic transformation on `U` and an ergodic
   transformation on `A_next` into an ergodic transformation on `U ∪ A_next` by modifying `T_cur`
   only on a subset `Δ ⊆ W ∪ A_next` of arbitrarily small measure `μ Δ < δ`
   (`exists_ergodic_top_level_step`).
5. Pointwise limit of a sequence of measure-preserving automorphisms modified on pairwise disjoint
   sets `Δ_n` with fast decay, preserving both measure and ergodicity
   (`limitMeasurableEquiv_of_pairwiseDisjoint`,
   `measurePreserving_limitMeasurableEquiv_of_pairwiseDisjoint`,
   `ergodic_limitMeasurableEquiv_of_pairwiseDisjoint`).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2211_06599

/-! ### 1. Subtype Restrictions, Null-Set Extensions, and Mod-`0` Conjugacy -/

section SubtypeAndModZero

lemma mapsTo_of_image_eq {α : Type*} {f : α → α} {S : Set α} (hS : f '' S = S) : MapsTo f S S :=
  fun _ hx ↦ hS ▸ mem_image_of_mem f hx

/-- If `T '' S = S` for an equivalence `T`, then `T.symm` maps `S` into `S`. -/
lemma mapsTo_symm_of_image_eq {α : Type*} (T : α ≃ α) {S : Set α} (hS : T '' S = S) :
    MapsTo T.symm S S := fun _ hy ↦ by
  obtain ⟨x, hx, rfl⟩ := hS ▸ hy; rwa [T.symm_apply_apply]

/-- Restriction of a measurable equivalence `T : X ≃ᵐ X` to a strictly invariant set
`T '' S = S`. -/
@[expose] def restrictMeasurableEquiv {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    {S : Set X} (hS : T '' S = S) : S ≃ᵐ S where
  toFun := MapsTo.restrict T S S (mapsTo_of_image_eq hS)
  invFun := MapsTo.restrict T.symm S S (mapsTo_symm_of_image_eq T.toEquiv hS)
  left_inv x := Subtype.ext (T.symm_apply_apply x.1)
  right_inv y := Subtype.ext (T.apply_symm_apply y.1)
  measurable_toFun := (T.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (T.symm.measurable.comp measurable_subtype_coe).subtype_mk

@[simp] lemma restrictMeasurableEquiv_apply_val {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    {S : Set X} (hS : T '' S = S) (x : S) :
    (restrictMeasurableEquiv T hS x).1 = T x.1 :=
  rfl

private lemma comap_subtype_preimage_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hSm : MeasurableSet S) (B : Set X) :
    (μ.comap (Subtype.val : S → X)) ((Subtype.val : S → X) ⁻¹' B) ≤ μ B := by
  rw [(MeasurableEmbedding.subtype_coe hSm).comap_apply]
  exact measure_mono (image_preimage_subset _ _)

private instance nullSingletonClass_comap_subtype {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [NullSingletonClass μ] (S : Set X) :
    NullSingletonClass (μ.comap (Subtype.val : S → X)) where
  measure_singleton x := nonpos_iff_eq_zero.mp <| (measure_mono fun z hz ↦ by
    rw [mem_singleton_iff.mp hz]; exact subset_toMeasurable μ _ (mem_singleton _)).trans <|
    (Measure.comap_apply_le _ μ ((measurableSet_toMeasurable μ _).preimage
      measurable_subtype_coe).nullMeasurableSet).trans <|
    (measure_mono (image_preimage_subset _ _)).trans <| by
      rw [measure_toMeasurable, measure_singleton]

private lemma measurePreserving_restrictMeasurableEquiv {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {S : Set X} (hSm : MeasurableSet S) (hS : T '' S = S) :
    MeasurePreserving (restrictMeasurableEquiv T hS)
      (μ.comap (Subtype.val : S → X)) (μ.comap (Subtype.val : S → X)) := by
  have hemb := MeasurableEmbedding.subtype_coe hSm
  refine ⟨(restrictMeasurableEquiv T hS).measurable, hemb.map_injective ?_⟩
  have hmap_val : Measure.map (Subtype.val : S → X) (μ.comap Subtype.val) = μ.restrict S := by
    simpa [Subtype.range_val] using hemb.map_comap μ
  rw [Measure.map_map hemb.measurable (restrictMeasurableEquiv T hS).measurable,
    show (Subtype.val : S → X) ∘ (restrictMeasurableEquiv T hS) = T ∘ Subtype.val from rfl,
    ← Measure.map_map T.measurable hemb.measurable, hmap_val]
  ext A hAm
  rw [Measure.map_apply T.measurable hAm, Measure.restrict_apply (T.measurable hAm),
    Measure.restrict_apply hAm]
  have hpre : T ⁻¹' A ∩ S = T ⁻¹' (A ∩ S) := by
    ext x; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, mapsTo_of_image_eq hS h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa using mapsTo_symm_of_image_eq T.toEquiv hS h2⟩⟩
  rw [hpre, hT.measure_preimage (hAm.inter hSm).nullMeasurableSet]

/-- Scaling an invariant measure preserves ergodicity. -/
lemma ergodic_smul_measure {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → Y} (hf : Ergodic f ν) (c : ℝ≥0∞) : Ergodic f (c • ν) :=
  ⟨hf.toMeasurePreserving.smul_measure c, hf.toPreErgodic.smul_measure c⟩

private lemma nullSingletonClass_smul {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [NullSingletonClass ν] (c : ℝ≥0∞) : NullSingletonClass (c • ν) where
  measure_singleton y := by rw [smul_apply, smul_eq_mul, measure_singleton, mul_zero]

private lemma iterate_equiv_symm_iterate {Y : Type*} [MeasurableSpace Y] (e : Y ≃ᵐ Y)
    (k : ℕ) (y : Y) : (e.symm : Y → Y)^[k] ((e : Y → Y)^[k] y) = y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply, ih (e y), e.symm_apply_apply]

private lemma measure_image_measurableEquiv {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {R : Y ≃ᵐ Y} (hR : MeasurePreserving R ν ν)
    {S : Set Y} (hSm : MeasurableSet S) : ν (R '' S) = ν S := by
  rw [show R '' S = R.symm ⁻¹' S from Set.ext fun y ↦
    ⟨fun ⟨_, hx, h⟩ ↦ by simpa [← h] using hx, fun hy ↦ ⟨R.symm y, hy, R.apply_symm_apply y⟩⟩]
  exact (hR.symm R).measure_preimage hSm.nullMeasurableSet

private lemma measure_orbitSaturation_eq_zero_of_null {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {R : Y ≃ᵐ Y} (hR : MeasurePreserving R ν ν)
    {S : Set Y} (hSm : MeasurableSet S) (hS0 : ν S = 0) : ν (orbitSaturation R S) = 0 := by
  have hiter : ∀ (e : Y ≃ᵐ Y), MeasurePreserving e ν ν → ∀ n, ν ((e : Y → Y)^[n] '' S) = 0 :=
    fun e he n ↦ by
      rw [show (e : Y → Y)^[n] '' S = (e.symm : Y → Y)^[n] ⁻¹' S from Set.ext fun y ↦
        ⟨fun ⟨_, hz, h⟩ ↦ by rwa [← h, mem_preimage, iterate_equiv_symm_iterate],
          fun hy ↦ ⟨_, hy, by simpa using iterate_equiv_symm_iterate e.symm n y⟩⟩,
        ((he.symm e).iterate n).measure_preimage hSm.nullMeasurableSet, hS0]
  rw [orbitSaturation_def]
  exact measure_union_null (measure_iUnion_null (hiter R hR))
    (measure_iUnion_null (hiter R.symm (hR.symm R)))

/-- Iterates of `restrictMeasurableEquiv T hS` agree on underlying values with iterates of `T`. -/
lemma restrictMeasurableEquiv_iterate_val {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) {S : Set X} (hS : T '' S = S) (k : ℕ) (x : S) :
    ((restrictMeasurableEquiv T hS : S → S)^[k] x).1 = (T : X → X)^[k] x.1 := by
  induction k with | zero => rfl | succ k ih => simp only [iterate_succ_apply']; exact congrArg T ih

private lemma restrictMeasurableEquiv_symm_iterate_val {X : Type*} [MeasurableSpace X]
    (T : X ≃ᵐ X) {S : Set X} (hS : T '' S = S) (k : ℕ) (x : S) :
    (((restrictMeasurableEquiv T hS).symm : S → S)^[k] x).1 = (T.symm : X → X)^[k] x.1 := by
  induction k with
  | zero => rfl | succ k ih => simp only [iterate_succ_apply']; exact congrArg T.symm ih

private noncomputable def extendMeasurableEquivOfSubtype {Y : Type*} [MeasurableSpace Y]
    {D₀ : Set Y} (hD₀m : MeasurableSet D₀) (R : D₀ ≃ᵐ D₀) : Y ≃ᵐ Y := by
  classical exact
    { toFun := fun y ↦ if hy : y ∈ D₀ then (R ⟨y, hy⟩).1 else y
      invFun := fun y ↦ if hy : y ∈ D₀ then (R.symm ⟨y, hy⟩).1 else y
      left_inv := fun y ↦ by
        dsimp only; split_ifs with hy hyR
        exacts [by simp, (hyR (R ⟨y, hy⟩).2).elim, rfl]
      right_inv := fun y ↦ by
        dsimp only; split_ifs with hy hyR
        exacts [by simp, (hyR (R.symm ⟨y, hy⟩).2).elim, rfl]
      measurable_toFun := Measurable.dite
        (measurable_subtype_coe.comp R.measurable) measurable_subtype_coe hD₀m
      measurable_invFun := Measurable.dite
        (measurable_subtype_coe.comp R.symm.measurable) measurable_subtype_coe hD₀m }

private lemma extendMeasurableEquivOfSubtype_apply_of_mem {Y : Type*} [MeasurableSpace Y]
    {D₀ : Set Y} (hD₀m : MeasurableSet D₀) (R : D₀ ≃ᵐ D₀) {y : Y} (hy : y ∈ D₀) :
    extendMeasurableEquivOfSubtype hD₀m R y = (R ⟨y, hy⟩).1 := by
  classical dsimp only [extendMeasurableEquivOfSubtype, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  split_ifs; rfl

private lemma measurePreserving_extendMeasurableEquivOfSubtype {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {D₀ : Set Y} (hD₀m : MeasurableSet D₀) (hD₀_compl : ν D₀ᶜ = 0)
    {R : D₀ ≃ᵐ D₀} (hR : MeasurePreserving R (ν.comap Subtype.val) (ν.comap Subtype.val)) :
    MeasurePreserving (extendMeasurableEquivOfSubtype hD₀m R) ν ν := by
  have hemb := MeasurableEmbedding.subtype_coe hD₀m
  have hmap_val : Measure.map (Subtype.val : D₀ → Y) (ν.comap Subtype.val) = ν.restrict D₀ := by
    simpa [Subtype.range_val] using hemb.map_comap ν
  refine ⟨(extendMeasurableEquivOfSubtype hD₀m R).measurable, ?_⟩
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hD₀_compl), ← hmap_val,
    Measure.map_map (extendMeasurableEquivOfSubtype hD₀m R).measurable hemb.measurable,
    show (extendMeasurableEquivOfSubtype hD₀m R) ∘ (Subtype.val : D₀ → Y) =
      (Subtype.val : D₀ → Y) ∘ R from
      funext fun x ↦ extendMeasurableEquivOfSubtype_apply_of_mem hD₀m R x.2,
    ← Measure.map_map hemb.measurable R.measurable, hR.map_eq]

private lemma ergodic_extendMeasurableEquivOfSubtype {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {D₀ : Set Y} (hD₀m : MeasurableSet D₀) (hD₀_compl : ν D₀ᶜ = 0)
    {R : D₀ ≃ᵐ D₀} (hR : Ergodic R (ν.comap Subtype.val)) :
    Ergodic (extendMeasurableEquivOfSubtype hD₀m R) ν := by
  classical
  refine Ergodic.of_preimage_eq
    (measurePreserving_extendMeasurableEquivOfSubtype hD₀m hD₀_compl hR.toMeasurePreserving) ?_
  intro s hsm hs_inv
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  have hemb := MeasurableEmbedding.subtype_coe hD₀m
  let s₀ : Set D₀ := (Subtype.val : D₀ → Y) ⁻¹' s
  have hs₀_inv : R ⁻¹' s₀ = s₀ := Set.ext fun x ↦ by
    simp only [s₀, mem_preimage, ← extendMeasurableEquivOfSubtype_apply_of_mem hD₀m R x.2]
    exact Set.ext_iff.mp hs_inv x.1
  rcases hR.measure_self_or_compl_eq_zero (hsm.preimage hemb.measurable).nullMeasurableSet
      (Eventually.of_forall fun x ↦ Set.ext_iff.mp hs₀_inv x) with h0 | h1
  · left; refine measure_mono_null (fun y hy ↦ ?_)
      (measure_union_null (hemb.comap_apply ν s₀ ▸ h0) hD₀_compl)
    exact if hyD : y ∈ D₀ then Or.inl ⟨⟨y, hyD⟩, hy, rfl⟩ else Or.inr hyD
  · right; refine measure_mono_null (fun y hy ↦ ?_)
      (measure_union_null (hemb.comap_apply ν s₀ᶜ ▸ h1) hD₀_compl)
    exact if hyD : y ∈ D₀ then Or.inl ⟨⟨y, hyD⟩, hy, rfl⟩ else Or.inr hyD

private def subtypeTransEquiv {Y : Type*} [MeasurableSpace Y]
    {E E₀ : Set Y} (hE₀_sub : E₀ ⊆ E) : ((Subtype.val : E → Y) ⁻¹' E₀) ≃ᵐ E₀ where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, hE₀_sub y.2⟩, y.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  measurable_toFun := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (measurable_subtype_coe.subtype_mk).subtype_mk

private lemma measurePreserving_subtypeTransEquiv {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) {E E₀ : Set Y} (hEm : MeasurableSet E) (hE₀m : MeasurableSet E₀)
    (hE₀_sub : E₀ ⊆ E) :
    MeasurePreserving (subtypeTransEquiv hE₀_sub)
      ((ν.comap (Subtype.val : E → Y)).comap Subtype.val) (ν.comap (Subtype.val : E₀ → Y)) := by
  have hemb_E := MeasurableEmbedding.subtype_coe hEm
  have hemb_0 := MeasurableEmbedding.subtype_coe hE₀m
  have hemb_sub := MeasurableEmbedding.subtype_coe (hE₀m.preimage hemb_E.measurable)
  refine ⟨(subtypeTransEquiv hE₀_sub).measurable, ?_⟩; ext s hs
  rw [Measure.map_apply (subtypeTransEquiv hE₀_sub).measurable hs,
    hemb_sub.comap_apply, hemb_E.comap_apply, hemb_0.comap_apply]
  congr 1; ext x
  simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, subtypeTransEquiv,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mem_preimage]
  exact ⟨fun ⟨_, hx₀, hm⟩ ↦ ⟨hx₀, hm⟩, fun ⟨hx₀, hm⟩ ↦ ⟨hE₀_sub hx₀, hx₀, hm⟩⟩

private theorem exists_ergodic_measurableEquiv_of_mpModNull
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {R : Y ≃ᵐ Y} (hR_erg : Ergodic R ν) {φ : X → Y} {ψ : Y → X}
    (hφ : MeasurePreserving φ μ ν) (hψ : MeasurePreserving ψ ν μ)
    (hψφ : ∀ᵐ x ∂μ, ψ (φ x) = x) (hφψ : ∀ᵐ y ∂ν, φ (ψ y) = y) :
    ∃ S : X ≃ᵐ X, MeasurePreserving S μ μ ∧ Ergodic S μ := by
  classical
  have hR_mp := hR_erg.toMeasurePreserving
  let BX : Set X := {x : X | ψ (φ x) ≠ x}; let BY : Set Y := {y : Y | φ (ψ y) ≠ y}
  have hBXm : MeasurableSet BX :=
    (((hψ.measurable.comp hφ.measurable).prodMk measurable_id) measurableSet_diagonal).compl
  have hBYm : MeasurableSet BY :=
    (((hφ.measurable.comp hψ.measurable).prodMk measurable_id) measurableSet_diagonal).compl
  have hBX0 : μ BX = 0 := by simpa [BX, measure_eq_zero_iff_ae_notMem] using hψφ
  have hBY0 : ν BY = 0 := by simpa [BY, measure_eq_zero_iff_ae_notMem] using hφψ
  let BadY : Set Y := BY ∪ (ψ ⁻¹' BX)
  have hBadYm : MeasurableSet BadY := hBYm.union (hψ.measurable hBXm)
  have hBadY0 : ν BadY = 0 :=
    measure_union_null hBY0 ((hψ.measure_preimage hBXm.nullMeasurableSet).trans hBX0)
  let SatY : Set Y := orbitSaturation R BadY
  have hSatYm : MeasurableSet SatY := measurableSet_orbitSaturation R hBadYm
  have hSatY0 : ν SatY = 0 := measure_orbitSaturation_eq_zero_of_null hR_mp hBadYm hBadY0
  let G : Set X := BXᶜ ∩ (φ ⁻¹' SatYᶜ)
  have hGm : MeasurableSet G := hBXm.compl.inter (hφ.measurable hSatYm.compl)
  have hGcompl0 : μ Gᶜ = 0 := by
    rw [show Gᶜ = BX ∪ (φ ⁻¹' SatY) by ext x; simp [G]]
    exact measure_union_null hBX0 ((hφ.measure_preimage hSatYm.nullMeasurableSet).trans hSatY0)
  have hSat_R : ∀ y, R y ∈ SatY ↔ y ∈ SatY :=
    fun y ↦ Set.ext_iff.mp (preimage_orbitSaturation R BadY) y
  have hSat_Rsymm : ∀ y, R.symm y ∈ SatY ↔ y ∈ SatY := fun y ↦ by
    have h := hSat_R (R.symm y); rw [R.apply_symm_apply] at h; exact h.symm
  have hnotSat_prop : ∀ y, y ∉ SatY → φ (ψ y) = y ∧ ψ y ∈ G := fun y hySat ↦ by
    have hyBad : y ∉ BadY := fun hm ↦ hySat (subset_orbitSaturation R BadY hm)
    have hφψy : φ (ψ y) = y := by_contra fun hne ↦ hyBad (Or.inl hne)
    exact ⟨hφψy, fun hm ↦ hyBad (Or.inr hm), by simpa [hφψy] using hySat⟩
  have hG_fwd : ∀ x ∈ G, ψ (R (φ x)) ∈ G :=
    fun _ ⟨_, hxSat⟩ ↦ (hnotSat_prop _ fun hm ↦ hxSat ((hSat_R _).mp hm)).2
  have hG_bwd : ∀ x ∈ G, ψ (R.symm (φ x)) ∈ G :=
    fun _ ⟨_, hxSat⟩ ↦ (hnotSat_prop _ fun hm ↦ hxSat ((hSat_Rsymm _).mp hm)).2
  let S : X ≃ᵐ X :=
    { toFun := fun x ↦ if x ∈ G then ψ (R (φ x)) else x
      invFun := fun x ↦ if x ∈ G then ψ (R.symm (φ x)) else x
      left_inv := fun x ↦ by
        dsimp only; split_ifs with hx hSx
        · rw [(hnotSat_prop _ fun hm ↦ hx.2 ((hSat_R _).mp hm)).1, R.symm_apply_apply]
          exact by_contra fun hne ↦ hx.1 hne
        exacts [(hSx (hG_fwd x hx)).elim, rfl]
      right_inv := fun x ↦ by
        dsimp only; split_ifs with hx hSx
        · rw [(hnotSat_prop _ fun hm ↦ hx.2 ((hSat_Rsymm _).mp hm)).1, R.apply_symm_apply]
          exact by_contra fun hne ↦ hx.1 hne
        exacts [(hSx (hG_bwd x hx)).elim, rfl]
      measurable_toFun :=
        Measurable.ite hGm (hψ.measurable.comp (R.measurable.comp hφ.measurable)) measurable_id
      measurable_invFun :=
        Measurable.ite hGm (hψ.measurable.comp (R.symm.measurable.comp hφ.measurable))
          measurable_id }
  have hS_ae : (S : X → X) =ᵐ[μ] fun x ↦ ψ (R (φ x)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hGcompl0] with x hxG
    change (if x ∈ G then ψ (R (φ x)) else x) = ψ (R (φ x))
    exact dite_eq_left_iff.mpr fun hnot ↦ (hnot (not_not.mp hxG)).elim
  have hS_mp : MeasurePreserving S μ μ := (hψ.comp (hR_mp.comp hφ)).congr S.measurable hS_ae.symm
  refine ⟨S, hS_mp, Ergodic.of_preimage_eq hS_mp fun {A} hAm hAinv ↦ ?_⟩
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  let B : Set Y := ψ ⁻¹' A
  have hB_inv : R ⁻¹' B =ᵐ[ν] B := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hSatY0] with y hySat
    obtain ⟨hφψy, _⟩ := hnotSat_prop y hySat
    have hSψy : S (ψ y) = ψ (R y) := by
      change (if ψ y ∈ G then ψ (R (φ (ψ y))) else ψ y) = ψ (R y); split_ifs; rw [hφψy]
    exact by simpa only [mem_preimage, B, hSψy] using Set.ext_iff.mp hAinv (ψ y)
  rcases hR_erg.measure_self_or_compl_eq_zero (hψ.measurable hAm).nullMeasurableSet hB_inv
    with hB0 | hBc0
  · left; rwa [hψ.measure_preimage hAm.nullMeasurableSet] at hB0
  · right; have hpre_compl : ψ ⁻¹' Aᶜ = Bᶜ := rfl
    rw [← hpre_compl, hψ.measure_preimage hAm.compl.nullMeasurableSet] at hBc0; exact hBc0

end SubtypeAndModZero

/-! ### 2. Ergodic Automorphisms on Standard Borel Spaces, Subtypes, and Partitions -/

section StandardBorelAndPartitions

private noncomputable def icoUnitToUnitInterval (x : Ioc (0 : ℝ) (0 + 1)) : I :=
  ⟨x.1, ⟨x.2.1.le, by linarith [x.2.2]⟩⟩

private noncomputable def unitIntervalToIcoUnit (y : I) : Ioc (0 : ℝ) (0 + 1) := by
  classical exact if hy : y ∈ ((Subtype.val : I → ℝ) ⁻¹' Ioi (0 : ℝ)) then
    ⟨(y : ℝ), ⟨hy, by linarith [y.2.2]⟩⟩ else ⟨1, ⟨zero_lt_one, by norm_num⟩⟩

private lemma unitIntervalToIcoUnit_of_pos {y : I} (hy : 0 < (y : ℝ)) :
    (unitIntervalToIcoUnit y : ℝ) = (y : ℝ) := by
  classical dsimp only [unitIntervalToIcoUnit]; split_ifs with hnot; exacts [rfl, (hnot hy).elim]

private lemma measurePreserving_icoUnitToUnitInterval :
    MeasurePreserving icoUnitToUnitInterval
      (Measure.comap (Subtype.val : Ioc (0 : ℝ) (0 + 1) → ℝ) volume) (volume : Measure I) := by
  have hmeas : Measurable icoUnitToUnitInterval := measurable_subtype_coe.subtype_mk
  refine ⟨hmeas, ?_⟩; ext s hs
  rw [Measure.map_apply hmeas hs,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply,
    show (volume : Measure I) s = (Measure.comap (Subtype.val : I → ℝ) volume) s from rfl,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  set S₁ := (Subtype.val : Ioc (0 : ℝ) (0 + 1) → ℝ) '' (icoUnitToUnitInterval ⁻¹' s)
  refine le_antisymm (measure_mono fun _ ⟨x, hx, hEq⟩ ↦ ⟨icoUnitToUnitInterval x, hx, hEq⟩) ?_
  have hsub : (Subtype.val : I → ℝ) '' s ⊆ S₁ ∪ ({0} : Set ℝ) := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hy0 : (y : ℝ) = 0
    · exact Or.inr hy0
    · exact Or.inl ⟨⟨(y : ℝ), ⟨lt_of_le_of_ne y.2.1 (Ne.symm hy0), by linarith [y.2.2]⟩⟩,
        by simpa [icoUnitToUnitInterval] using hy, rfl⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp))

private lemma measurePreserving_unitIntervalToIcoUnit :
    MeasurePreserving unitIntervalToIcoUnit
      (volume : Measure I) (Measure.comap (Subtype.val : Ioc (0 : ℝ) (0 + 1) → ℝ) volume) := by
  have hmeas : Measurable unitIntervalToIcoUnit := by
    classical
    unfold unitIntervalToIcoUnit
    refine Measurable.dite
      (f := fun x : ↥((Subtype.val : I → ℝ) ⁻¹' Ioi (0 : ℝ)) ↦
        (⟨(x.1 : ℝ), ⟨x.2, by linarith [x.1.2.2]⟩⟩ : Ioc (0 : ℝ) (0 + 1)))
      (g := fun _ ↦ ⟨1, ⟨zero_lt_one, by norm_num⟩⟩)
      ((measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk)
      measurable_const ((measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_subtype_coe)
  refine ⟨hmeas, ?_⟩
  rw [← measurePreserving_icoUnitToUnitInterval.map_eq,
    Measure.map_map hmeas measurePreserving_icoUnitToUnitInterval.measurable,
    show unitIntervalToIcoUnit ∘ icoUnitToUnitInterval = id from
      funext fun z ↦ Subtype.ext (unitIntervalToIcoUnit_of_pos z.2.1), Measure.map_id]

private theorem exists_mpModNull_unitAddCircle_unitInterval :
    ∃ (φ₀ : I → AddCircle (1 : ℝ)) (ψ₀ : AddCircle (1 : ℝ) → I),
      MeasurePreserving φ₀ (volume : Measure I) (volume : Measure (AddCircle (1 : ℝ))) ∧
      MeasurePreserving ψ₀ (volume : Measure (AddCircle (1 : ℝ))) (volume : Measure I) ∧
      (∀ᵐ y ∂(volume : Measure I), ψ₀ (φ₀ y) = y) ∧
      (∀ θ : AddCircle (1 : ℝ), φ₀ (ψ₀ θ) = θ) := by
  let eIoc : AddCircle (1 : ℝ) ≃ᵐ Ioc (0 : ℝ) (0 + 1) := AddCircle.measurableEquivIoc 1 0
  have heIoc_mp := AddCircle.measurePreserving_equivIoc 1 (a := 0)
  refine ⟨fun y ↦ eIoc.symm (unitIntervalToIcoUnit y), fun θ ↦ icoUnitToUnitInterval (eIoc θ),
    (heIoc_mp.symm eIoc).comp measurePreserving_unitIntervalToIcoUnit,
    measurePreserving_icoUnitToUnitInterval.comp heIoc_mp, ?_, fun θ ↦ ?_⟩
  · have h0 : (volume : Measure ↑I) {y : ↑I | ¬ (y : ℝ) ≠ 0} = 0 := by
      have heq : {y : ↑I | ¬ (y : ℝ) ≠ 0} = ({(0 : ↑I)} : Set ↑I) := by
        ext y; simp only [mem_ofPred_eq, not_not, mem_singleton_iff]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [heq]; exact measure_singleton (0 : ↑I)
    filter_upwards [ae_iff.mpr h0] with y hy0
    rw [eIoc.apply_symm_apply]
    exact Subtype.ext (unitIntervalToIcoUnit_of_pos (lt_of_le_of_ne y.2.1 (Ne.symm hy0)))
  · dsimp only; rw [show unitIntervalToIcoUnit (icoUnitToUnitInterval (eIoc θ)) = eIoc θ from
      Subtype.ext (unitIntervalToIcoUnit_of_pos (eIoc θ).2.1), eIoc.symm_apply_apply]

/-- **Existence of an ergodic automorphism on any atomless standard Borel probability space**:
for any atomless standard Borel probability space `(X, μ)`, there exists a measure-preserving
ergodic measurable equivalence `S : X ≃ᵐ X`. -/
theorem exists_ergodic_measurableEquiv_standardBorel
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ S : X ≃ᵐ X, MeasurePreserving S μ μ ∧ Ergodic S μ := by
  obtain ⟨f, g, hf_mp, hg_mp, hgf, hfg⟩ :=
    MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval μ
  obtain ⟨φ₀, ψ₀, hφ₀_mp, hψ₀_mp, hψ₀φ₀, hφ₀ψ₀⟩ := exists_mpModNull_unitAddCircle_unitInterval
  have hψφ : ∀ᵐ x ∂μ, g (ψ₀ (φ₀ (f x))) = x := by
    filter_upwards [hgf, hf_mp.quasiMeasurePreserving.ae hψ₀φ₀] with x hgfx hx; rw [hx, hgfx]
  have hφψ : ∀ᵐ θ ∂(volume : Measure (AddCircle (1 : ℝ))), φ₀ (f (g (ψ₀ θ))) = θ := by
    filter_upwards [hψ₀_mp.quasiMeasurePreserving.ae hfg] with θ hθ; rw [hθ, hφ₀ψ₀]
  obtain ⟨α, hα_ord⟩ : ∃ α : AddCircle (1 : ℝ), addOrderOf α = 0 := by
    refine ⟨((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    rw [addOrderOf_eq_zero_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn_pos, hnsmul⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hnsmul
    obtain ⟨k, hk⟩ := hnsmul; rw [zsmul_eq_mul, mul_one] at hk
    refine irrational_sqrt_two ⟨(k : ℚ) / (n : ℚ), ?_⟩
    push_cast; rw [div_eq_iff (Nat.cast_ne_zero.mpr (by omega)), mul_comm]; exact hk
  let R : AddCircle (1 : ℝ) ≃ᵐ AddCircle (1 : ℝ) :=
    { toEquiv := Equiv.addLeft α, measurable_toFun := measurable_const_add α,
      measurable_invFun := measurable_const_add (-α) }
  exact @exists_ergodic_measurableEquiv_of_mpModNull
    X (AddCircle (1 : ℝ)) _ ‹StandardBorelSpace X› _ inferInstance μ
    (volume : Measure (AddCircle (1 : ℝ))) R
    (AddCircle.ergodic_add_left.mpr hα_ord) _ _
    (hφ₀_mp.comp hf_mp) (hg_mp.comp hψ₀_mp) hψφ hφψ

private lemma isAtomless_of_nullSingletonClass_countablySeparated
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsFiniteMeasure μ] [NullSingletonClass μ] : IsAtomless μ := by
  classical
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  refine isAtomless_iff_forall_not_isAtom.mpr fun A hA_atom ↦ ?_
  rcases hA_atom with ⟨hAm, hApos, hAsub⟩
  have hAne : μ A ≠ 0 := hApos.ne'
  have hAm_null : NullMeasurableSet A μ := hAm.nullMeasurableSet
  let b : ℕ → Bool := fun n ↦ decide (μ (A ∩ {x : X | f x n = true}) = μ A)
  let E : ℕ → Set X := fun n ↦ {x : X | f x n = b n}
  have hEm : ∀ n, MeasurableSet (E n) :=
    fun n ↦ ((measurable_pi_apply n).comp hf_meas) (measurableSet_singleton (b n))
  have hdiff_zero : ∀ n, μ (A \ E n) = 0 := fun n ↦ by
    have hTm : MeasurableSet {x : X | f x n = true} :=
      ((measurable_pi_apply n).comp hf_meas) (measurableSet_singleton true)
    by_cases htrue : μ (A ∩ {x : X | f x n = true}) = μ A
    · have hb : b n = true := by simp [b, htrue]
      rw [show A \ E n = A \ (A ∩ {x : X | f x n = true}) by ext x; simp [E, hb],
        measure_sdiff inter_subset_left (hAm_null.inter hTm.nullMeasurableSet)
          (measure_ne_top μ _),
        htrue, tsub_self]
    · have hb : b n = false := by simp [b, htrue]
      have hdisj_or : μ (A ∩ {x : X | f x n = true}) = 0 ∨
          μ (A ∩ {x : X | f x n = true}) = μ A :=
        hAsub (A ∩ {x : X | f x n = true}) inter_subset_left (hAm.inter hTm)
      refine measure_mono_null ?_ (hdisj_or.resolve_right htrue)
      rintro x ⟨hxA, hxE⟩; cases hfx : f x n
      exacts [(hxE (by simp [E, hb, hfx])).elim, ⟨hxA, hfx⟩]
  let C : Set X := A ∩ ⋂ n : ℕ, E n
  have hAC_zero : μ (A \ C) = 0 := by
    refine measure_mono_null (fun x ⟨hxA, hxC⟩ ↦ ?_) (measure_iUnion_null hdiff_zero)
    have hnot : ¬ ∀ n, x ∈ E n := fun h ↦ hxC ⟨hxA, mem_iInter.mpr h⟩
    push Not at hnot; obtain ⟨n, hn⟩ := hnot; exact mem_iUnion.mpr ⟨n, hxA, hn⟩
  have hsp := measure_sdiff (inter_subset_left : C ⊆ A)
    (hAm_null.inter (MeasurableSet.iInter hEm).nullMeasurableSet) (measure_ne_top μ C)
  rw [hAC_zero] at hsp
  have hμC : μ C = μ A :=
    le_antisymm (measure_mono inter_subset_left) (tsub_eq_zero_iff_le.mp hsp.symm)
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero (hμC.symm ▸ hAne)
  exact hAne (hμC.symm.trans (measure_mono_null
    (fun y hy ↦ hf_inj <| funext fun n ↦ (mem_iInter.mp hy.2 n).trans (mem_iInter.mp hx₀.2 n).symm)
    (measure_singleton x₀)))

/-- **Induced ergodic automorphism on a positive-measure subset**: given any ergodic
measure-preserving measurable equivalence `T : X ≃ᵐ X` on a countably separated atomless finite
measure space `(X, μ)` and any measurable set `E : Set X` with `0 < μ E`, there exists an ergodic
measure-preserving measurable equivalence `T_E : E ≃ᵐ E` with respect to `μ.comap Subtype.val`. -/
theorem exists_ergodic_subtype_of_pos
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {μ : Measure X} [IsFiniteMeasure μ] [NullSingletonClass μ]
    {T : X ≃ᵐ X} (hT : Ergodic T μ) {E : Set X} (hEm : MeasurableSet E) (hEpos : 0 < μ E) :
    ∃ T_E : E ≃ᵐ E,
      MeasurePreserving T_E (μ.comap Subtype.val) (μ.comap Subtype.val) ∧
      Ergodic T_E (μ.comap Subtype.val) := by
  have : IsAtomless μ := isAtomless_of_nullSingletonClass_countablySeparated
  have : IsAperiodic T μ := hT.isAperiodic
  obtain ⟨E₀, hE₀m, R, hE₀_sub, _, hE_diff, _, hR_mp, _, hR_spec⟩ :=
    exists_inducedMeasurableEquiv_of_exhaustive hT.toMeasurePreserving hEm
      (hT.isExhaustiveSet_of_pos hEm hEpos.ne') MeasurableSet.empty (by simp)
  have hemb₀ := MeasurableEmbedding.subtype_coe hE₀m
  have hR_erg : Ergodic R (μ.comap (Subtype.val : E₀ → X)) := by
    refine Ergodic.of_preimage_eq hR_mp fun {B₁} hB₁m hB₁_inv ↦ ?_
    rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
    let A : Set X := orbitSaturation T ((Subtype.val : E₀ → X) '' B₁)
    have hret_step : ∀ (n : ℕ) (y : E₀), (T : X → X)^[n] y.1 ∈ E₀ →
        ∃ m ≤ n, ((R : E₀ → E₀)^[m] y).1 = (T : X → X)^[n] y.1 := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro y hyn; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · exact ⟨0, le_rfl, rfl⟩
        · obtain ⟨hr1, _, hRy_eq, hmin⟩ := hR_spec y
          set r := (firstReturnTime T E y.1).toNat
          have hr_le : r ≤ n := by_contra fun hlt ↦ hmin n hn_pos (not_le.mp hlt) (hE₀_sub hyn)
          have hstep : (T : X → X)^[n - r] ((R y).1) = (T : X → X)^[n] y.1 := by
            rw [hRy_eq, ← iterate_add_apply, Nat.sub_add_cancel hr_le]
          obtain ⟨m, hm_le, hm_eq⟩ := ih (n - r) (by omega) (R y) (hstep ▸ hyn)
          exact ⟨m + 1, by omega, by rw [iterate_succ_apply, hm_eq, hstep]⟩
    have hR_iter : ∀ (m : ℕ) (z : E₀), (R : E₀ → E₀)^[m] z ∈ B₁ ↔ z ∈ B₁ := fun m z ↦ by
      induction m generalizing z with
      | zero => rfl
      | succ m ih => rw [iterate_succ_apply, ih (R z), ← mem_preimage, hB₁_inv]
    have hA_pre : (Subtype.val : E₀ → X) ⁻¹' A = B₁ := by
      ext x; refine ⟨fun hxA ↦ ?_, fun hxB₁ ↦ subset_orbitSaturation T _ ⟨x, hxB₁, rfl⟩⟩
      rcases mem_orbitSaturation_iff.mp hxA with ⟨n, y, hyB₁, hy_eq⟩ | ⟨n, y, hyB₁, hy_eq⟩
      · obtain ⟨m, _, hm⟩ := hret_step n x (hy_eq ▸ y.2)
        exact (hR_iter m x).mp ((Subtype.ext (hm.trans hy_eq.symm) :
          (R : E₀ → E₀)^[m] x = y) ▸ hyB₁)
      · have hfwd : (T : X → X)^[n] y.1 = x.1 := by
          rw [hy_eq]
          simpa only [MeasurableEquiv.symm_symm] using iterate_equiv_symm_iterate T.symm n x.1
        obtain ⟨m, _, hm⟩ := hret_step n y (hfwd ▸ x.2)
        exact (Subtype.ext (hm.trans hfwd) :
          (R : E₀ → E₀)^[m] y = x) ▸ (hR_iter m y).mpr hyB₁
    rcases hT.measure_self_or_compl_eq_zero
        (measurableSet_orbitSaturation T (hemb₀.measurableSet_image.mpr hB₁m)).nullMeasurableSet
        (Eventually.of_forall fun x ↦ Set.ext_iff.mp (preimage_orbitSaturation T _) x)
      with hA0 | hAc0
    · left; rw [← hA_pre]
      exact le_antisymm ((comap_subtype_preimage_le μ hE₀m A).trans hA0.le) bot_le
    · right; have hBc : B₁ᶜ = (Subtype.val : E₀ → X) ⁻¹' Aᶜ := by rw [← hA_pre]; rfl
      rw [hBc]; exact le_antisymm ((comap_subtype_preimage_le μ hE₀m Aᶜ).trans hAc0.le) bot_le
  let μ_E : Measure E := μ.comap (Subtype.val : E → X)
  let D₀ : Set E := (Subtype.val : E → X) ⁻¹' E₀
  have hD₀m : MeasurableSet D₀ := hE₀m.preimage (MeasurableEmbedding.subtype_coe hEm).measurable
  have hD₀_compl : μ_E D₀ᶜ = 0 := by
    rw [show D₀ᶜ = (Subtype.val : E → X) ⁻¹' (E \ E₀) by ext x; simp [D₀]]
    exact le_antisymm ((comap_subtype_preimage_le μ hEm (E \ E₀)).trans hE_diff.le) bot_le
  let eD₀ : D₀ ≃ᵐ E₀ := subtypeTransEquiv hE₀_sub
  have hR_D₀_erg : Ergodic (eD₀.trans (R.trans eD₀.symm)) (μ_E.comap (Subtype.val : D₀ → E)) :=
    ((measurePreserving_subtypeTransEquiv μ hEm hE₀m hE₀_sub).symm eD₀).ergodic_conjugate_iff.mpr
      hR_erg
  exact ⟨extendMeasurableEquivOfSubtype hD₀m _,
    measurePreserving_extendMeasurableEquivOfSubtype hD₀m hD₀_compl hR_D₀_erg.toMeasurePreserving,
    ergodic_extendMeasurableEquivOfSubtype hD₀m hD₀_compl hR_D₀_erg⟩

/-- **Countable measurable partition with prescribed positive weights**: on any atomless standard
Borel probability space `(X, μ)` and any sequence `a : ℕ → ℝ` with `a j > 0` and `∑' j, a j = 1`,
there exists a pairwise disjoint sequence of measurable sets `A : ℕ → Set X` covering `Set.univ`
with `μ (A j) = ENNReal.ofReal (a j)` for every `j`. -/
theorem exists_countable_measurable_partition_pos
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a : ℕ → ℝ) (ha_pos : ∀ j : ℕ, 0 < a j) (ha_sum : ∑' j : ℕ, a j = 1) :
    ∃ A : ℕ → Set X,
      (∀ j : ℕ, MeasurableSet (A j)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ j : ℕ, A j) = Set.univ ∧ (∀ j : ℕ, μ (A j) = ENNReal.ofReal (a j)) := by
  classical
  have ha_summ : Summable a := by_contra fun h ↦ by have := tsum_eq_zero_of_not_summable h; linarith
  let s : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range j, a i
  have hs_nonneg : ∀ j : ℕ, 0 ≤ s j := fun j ↦ Finset.sum_nonneg fun i _ ↦ (ha_pos i).le
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun j ↦ by
    dsimp only [s]; rw [Finset.sum_range_succ]; linarith [ha_pos j]
  have hs_lt_one : ∀ j : ℕ, s j < 1 := fun j ↦ by
    have hsplit := (ha_summ.sum_add_tsum_nat_add j).trans ha_sum
    have htail : 0 < ∑' r : ℕ, a (r + j) := ((summable_nat_add_iff j).mpr ha_summ).tsum_pos
      (fun r ↦ (ha_pos (r + j)).le) 0 (by simpa using ha_pos j)
    linarith
  have hs_tendsto : Tendsto s atTop (𝓝 1) := by
    simpa only [← ha_sum] using ha_summ.hasSum.tendsto_sum_nat
  let J : ℕ → Set I := fun j ↦ {y : I | s j ≤ (y : ℝ) ∧ (y : ℝ) < s (j + 1)}
  have hJm : ∀ j : ℕ, MeasurableSet (J j) := fun j ↦
    (measurableSet_Ici.preimage measurable_subtype_coe).inter
      (measurableSet_Iio.preimage measurable_subtype_coe)
  have hJ_disj : Pairwise (Disjoint on J) := fun i j hij ↦ Set.disjoint_left.mpr fun y hyi hyj ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hs_mono (Nat.succ_le_of_lt hlt); linarith [hyi.2, hyj.1]
    · have := hs_mono (Nat.succ_le_of_lt hgt); linarith [hyj.2, hyi.1]
  have hJ_iUnion : (⋃ j : ℕ, J j) = {y : I | (y : ℝ) < 1} := by
    ext y; simp only [mem_iUnion, mem_ofPred_eq, J]
    refine ⟨fun ⟨j, _, hy2⟩ ↦ hy2.trans (hs_lt_one (j + 1)), fun hy1 ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hs_tendsto).1 (y : ℝ) hy1)
    have hex : ∃ n : ℕ, (y : ℝ) < s n := ⟨N, hN N le_rfl⟩
    let n₀ := Nat.find hex
    have hn₀_spec : (y : ℝ) < s n₀ := Nat.find_spec hex
    have hn₀_ne0 : n₀ ≠ 0 := fun h0 ↦ by
      rw [h0, show s 0 = 0 from Finset.sum_range_zero a] at hn₀_spec; linarith [y.2.1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_ne0; rw [hk] at hn₀_spec
    exact ⟨k, by_contra fun hnot ↦ Nat.find_min hex (by omega : k < n₀) (not_le.mp hnot), hn₀_spec⟩
  have hJ_vol : ∀ j : ℕ, (volume : Measure I) (J j) = ENNReal.ofReal (a j) := fun j ↦ by
    change (Measure.comap (Subtype.val : I → ℝ) volume) (J j) = ENNReal.ofReal (a j)
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    have himg : (Subtype.val : I → ℝ) '' J j = Ico (s j) (s (j + 1)) := by
      ext r; simp only [mem_image, J, mem_ofPred_eq, Subtype.exists, mem_Ico]
      exact ⟨fun ⟨_, _, h, rfl⟩ ↦ h,
        fun h ↦ ⟨r, ⟨(hs_nonneg j).trans h.1, h.2.le.trans (hs_lt_one (j + 1)).le⟩, h, rfl⟩⟩
    rw [himg, Real.volume_Ico]; dsimp only [s]; rw [Finset.sum_range_succ a j, add_sub_cancel_left]
  obtain ⟨f, _, hf_mp, _, _, _⟩ := MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval μ
  let B : ℕ → Set X := fun j ↦ f ⁻¹' (J j)
  have hBm : ∀ j : ℕ, MeasurableSet (B j) := fun j ↦ hf_mp.measurable (hJm j)
  have hB_meas : ∀ j : ℕ, μ (B j) = ENNReal.ofReal (a j) :=
    fun j ↦ (hf_mp.measure_preimage (hJm j).nullMeasurableSet).trans (hJ_vol j)
  let R_null : Set X := Set.univ \ ⋃ j : ℕ, B j
  have hR_null_zero : μ R_null = 0 := by
    have hR_eq : R_null = f ⁻¹' {(1 : I)} := by
      ext x; simp only [R_null, B, Set.mem_sdiff, mem_univ, true_and, ← preimage_iUnion,
        mem_preimage, hJ_iUnion, mem_ofPred_eq, not_lt, mem_singleton_iff]
      exact ⟨fun h1 ↦ Subtype.ext (le_antisymm (f x).2.2 h1), fun h1 ↦ h1 ▸ le_rfl⟩
    rw [hR_eq, hf_mp.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      measure_singleton]
  let A : ℕ → Set X := fun j ↦ if j = 0 then B 0 ∪ R_null else B j
  refine ⟨A, fun j ↦ ?_, fun i j hij ↦ ?_, ?_, fun j ↦ ?_⟩
  · dsimp only [A]; split_ifs
    exacts [(hBm 0).union (MeasurableSet.univ.diff (MeasurableSet.iUnion hBm)), hBm j]
  · dsimp only [A, Function.onFun]; split_ifs with hi0 hj0 hj0'
    · exact (hij (hi0.trans hj0.symm)).elim
    · subst hi0; exact Disjoint.union_left ((hJ_disj hij).preimage f)
        (Set.disjoint_left.mpr fun _ hxR hxBj ↦ hxR.2 (mem_iUnion.mpr ⟨j, hxBj⟩))
    · subst hj0'; exact Disjoint.union_right ((hJ_disj hij).preimage f)
        (Set.disjoint_left.mpr fun _ hxBi hxR ↦ hxR.2 (mem_iUnion.mpr ⟨i, hxBi⟩))
    · exact (hJ_disj hij).preimage f
  · ext x; simp only [mem_iUnion, mem_univ, iff_true, A]
    by_cases hx : x ∈ ⋃ j : ℕ, B j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx; refine ⟨j, ?_⟩
      split_ifs with hj0; exacts [Or.inl (hj0 ▸ hj), hj]
    · exact ⟨0, by simp only [ite_true]; exact Or.inr ⟨trivial, hx⟩⟩
  · dsimp only [A]; split_ifs with hj0
    · subst hj0; rw [← hB_meas 0]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hR_null_zero, add_zero]))
        (measure_mono subset_union_left)
    · exact hB_meas j

end StandardBorelAndPartitions

/-! ### 3. Inductive Tower-Top Surgery (`exists_ergodic_top_level_step`) -/

section TopLevelSurgery

private noncomputable def modifyMeasurableEquivOnSubset {X : Type*} [MeasurableSpace X]
    (T_cur : X ≃ᵐ X) {Δ : Set X} (hΔm : MeasurableSet Δ)
    (Φ : (T_cur '' Δ) ≃ᵐ (T_cur '' Δ)) : X ≃ᵐ X where
  toFun x := by
    classical exact if hx : x ∈ Δ then (Φ ⟨T_cur x, mem_image_of_mem T_cur hx⟩).1 else T_cur x
  invFun y := by
    classical exact if hy : y ∈ T_cur '' Δ then T_cur.symm ((Φ.symm ⟨y, hy⟩).1) else T_cur.symm y
  left_inv x := by
    classical dsimp only; split_ifs with hx h1 h2
    · rw [show (⟨(Φ ⟨T_cur x, mem_image_of_mem T_cur hx⟩).1, h1⟩ : T_cur '' Δ) =
          Φ ⟨T_cur x, mem_image_of_mem T_cur hx⟩ from rfl,
        Φ.symm_apply_apply, T_cur.symm_apply_apply]
    · exact (h1 (Φ _).2).elim
    · rcases h2 with ⟨z, hzΔ, hz_eq⟩; exact (hx (T_cur.injective hz_eq ▸ hzΔ)).elim
    · exact T_cur.symm_apply_apply x
  right_inv y := by
    classical dsimp only; split_ifs with hy h1 h2
    · rw [show (⟨T_cur (T_cur.symm ((Φ.symm ⟨y, hy⟩).1)),
          mem_image_of_mem T_cur h1⟩ : T_cur '' Δ) = Φ.symm ⟨y, hy⟩ from
        Subtype.ext (T_cur.apply_symm_apply _), Φ.apply_symm_apply]
    · rcases (Φ.symm ⟨y, hy⟩).2 with ⟨x, hxΔ, hx_eq⟩
      exact (h1 ((show T_cur.symm ((Φ.symm ⟨y, hy⟩).1) = x by
        rw [← hx_eq, T_cur.symm_apply_apply]) ▸ hxΔ)).elim
    · exact (hy ⟨T_cur.symm y, h2, T_cur.apply_symm_apply y⟩).elim
    · exact T_cur.apply_symm_apply y
  measurable_toFun := by
    classical
    have hmap : Measurable fun x : Δ ↦ (⟨T_cur x.1, mem_image_of_mem T_cur x.2⟩ : T_cur '' Δ) :=
      (T_cur.measurable.comp measurable_subtype_coe).subtype_mk
    exact Measurable.dite (s := Δ) (hs := hΔm)
      (measurable_subtype_coe.comp (Φ.measurable.comp hmap))
      (T_cur.measurable.comp measurable_subtype_coe)
  measurable_invFun := by
    classical
    exact Measurable.dite (s := T_cur '' Δ)
      (hs := T_cur.measurableEmbedding.measurableSet_image.mpr hΔm)
      (T_cur.symm.measurable.comp (measurable_subtype_coe.comp Φ.symm.measurable))
      (T_cur.symm.measurable.comp measurable_subtype_coe)

private lemma modifyMeasurableEquivOnSubset_apply_of_mem {X : Type*} [MeasurableSpace X]
    (T_cur : X ≃ᵐ X) {Δ : Set X} (hΔm : MeasurableSet Δ)
    (Φ : (T_cur '' Δ) ≃ᵐ (T_cur '' Δ)) {x : X} (hx : x ∈ Δ) :
    modifyMeasurableEquivOnSubset T_cur hΔm Φ x =
      (Φ ⟨T_cur x, mem_image_of_mem T_cur hx⟩).1 := by
  classical
  change (if hx' : x ∈ Δ then (Φ ⟨T_cur x, mem_image_of_mem T_cur hx'⟩).1 else T_cur x) = _
  split_ifs; rfl

private lemma modifyMeasurableEquivOnSubset_apply_of_notMem {X : Type*} [MeasurableSpace X]
    (T_cur : X ≃ᵐ X) {Δ : Set X} (hΔm : MeasurableSet Δ)
    (Φ : (T_cur '' Δ) ≃ᵐ (T_cur '' Δ)) {x : X} (hx : x ∉ Δ) :
    modifyMeasurableEquivOnSubset T_cur hΔm Φ x = T_cur x := by
  classical
  change (if hx' : x ∈ Δ then (Φ ⟨T_cur x, mem_image_of_mem T_cur hx'⟩).1 else T_cur x) = _
  split_ifs; rfl

private lemma modifyMeasurableEquivOnSubset_symm_apply_of_notMem {X : Type*} [MeasurableSpace X]
    (T_cur : X ≃ᵐ X) {Δ : Set X} (hΔm : MeasurableSet Δ)
    (Φ : (T_cur '' Δ) ≃ᵐ (T_cur '' Δ)) {y : X} (hy : y ∉ T_cur '' Δ) :
    (modifyMeasurableEquivOnSubset T_cur hΔm Φ).symm y = T_cur.symm y := by
  classical
  change (if hy' : y ∈ T_cur '' Δ then T_cur.symm ((Φ.symm ⟨y, hy'⟩).1) else T_cur.symm y) = _
  split_ifs; rfl

private lemma measurePreserving_modifyMeasurableEquivOnSubset {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T_cur : X ≃ᵐ X} (hT_cur : MeasurePreserving T_cur μ μ)
    {Δ : Set X} (hΔm : MeasurableSet Δ) {Φ : (T_cur '' Δ) ≃ᵐ (T_cur '' Δ)}
    (hΦ : MeasurePreserving Φ (μ.comap Subtype.val) (μ.comap Subtype.val)) :
    MeasurePreserving (modifyMeasurableEquivOnSubset T_cur hΔm Φ) μ μ := by
  let T_next := modifyMeasurableEquivOnSubset T_cur hΔm Φ
  have hΔ'm := T_cur.measurableEmbedding.measurableSet_image.mpr hΔm
  have hemb_Δ := MeasurableEmbedding.subtype_coe hΔm
  have hemb_Δ' := MeasurableEmbedding.subtype_coe hΔ'm
  let τ : Δ ≃ᵐ T_cur '' Δ :=
    { toFun := fun x ↦ ⟨T_cur x.1, mem_image_of_mem T_cur x.2⟩
      invFun := fun y ↦ ⟨T_cur.symm y.1, by
        rcases y.2 with ⟨x, hxΔ, hx_eq⟩; rw [← hx_eq, T_cur.symm_apply_apply]; exact hxΔ⟩
      left_inv := fun x ↦ Subtype.ext (T_cur.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (T_cur.apply_symm_apply y.1)
      measurable_toFun := (T_cur.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun := (T_cur.symm.measurable.comp measurable_subtype_coe).subtype_mk
        (h := fun y ↦ by
          change T_cur.symm y.1 ∈ Δ; rcases y.2 with ⟨x, hxΔ, hx_eq⟩
          rw [← hx_eq, T_cur.symm_apply_apply]; exact hxΔ) }
  have hτ_mp : MeasurePreserving τ (μ.comap (Subtype.val : Δ → X))
      (μ.comap (Subtype.val : T_cur '' Δ → X)) := by
    refine ⟨τ.measurable, ?_⟩; ext s hs
    rw [Measure.map_apply τ.measurable hs, hemb_Δ.comap_apply, hemb_Δ'.comap_apply]
    have himg_eq : (Subtype.val : Δ → X) '' (τ ⁻¹' s) =
        T_cur ⁻¹' ((Subtype.val : T_cur '' Δ → X) '' s) := by
      ext x; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, τ,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mem_preimage]
      exact ⟨fun ⟨hxΔ, hm⟩ ↦ ⟨mem_image_of_mem T_cur hxΔ, hm⟩,
        fun ⟨⟨z, hzΔ, hz_eq⟩, hm⟩ ↦ ⟨T_cur.injective hz_eq ▸ hzΔ, hm⟩⟩
    rw [himg_eq, hT_cur.measure_preimage (hemb_Δ'.measurableSet_image.mpr hs).nullMeasurableSet]
  refine ⟨T_next.measurable, ?_⟩; ext s hs
  rw [Measure.map_apply T_next.measurable hs]
  have hpart_compl : T_next ⁻¹' s \ Δ = T_cur ⁻¹' s \ Δ := by
    ext x; simp only [Set.mem_sdiff, mem_preimage]
    exact and_congr_left fun hx ↦ by
      rw [modifyMeasurableEquivOnSubset_apply_of_notMem T_cur hΔm Φ hx]
  have hpart_Δ : μ (T_next ⁻¹' s ∩ Δ) = μ (T_cur ⁻¹' s ∩ Δ) := by
    have h1 : T_next ⁻¹' s ∩ Δ =
        (Subtype.val : Δ → X) '' ((τ.trans Φ) ⁻¹' ((Subtype.val : T_cur '' Δ → X) ⁻¹' s)) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right, MeasurableEquiv.coe_trans, Function.comp_apply, τ,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by
          rwa [modifyMeasurableEquivOnSubset_apply_of_mem T_cur hΔm Φ h2] at h1⟩,
        fun ⟨h2, h1⟩ ↦ ⟨by rwa [modifyMeasurableEquivOnSubset_apply_of_mem T_cur hΔm Φ h2], h2⟩⟩
    have h2 : T_cur ⁻¹' s ∩ Δ =
        (Subtype.val : Δ → X) '' (τ ⁻¹' ((Subtype.val : T_cur '' Δ → X) ⁻¹' s)) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, exists_and_right,
        exists_eq_right, τ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    have hmp_trans : MeasurePreserving (τ.trans Φ)
        (μ.comap (Subtype.val : Δ → X)) (μ.comap (Subtype.val : T_cur '' Δ → X)) :=
      hΦ.comp hτ_mp
    rw [h1, h2, ← hemb_Δ.comap_apply, ← hemb_Δ.comap_apply,
      hmp_trans.measure_preimage ((hs.preimage measurable_subtype_coe).nullMeasurableSet),
      hτ_mp.measure_preimage ((hs.preimage measurable_subtype_coe).nullMeasurableSet)]
  rw [← inter_union_sdiff (T_next ⁻¹' s) Δ,
    measure_union disjoint_inf_sdiff ((T_next.measurable hs).diff hΔm), hpart_Δ, hpart_compl,
    ← measure_union disjoint_inf_sdiff ((T_cur.measurable hs).diff hΔm), inter_union_sdiff,
    hT_cur.measure_preimage hs.nullMeasurableSet]

private lemma image_modifyMeasurableEquivOnSubset_eq {X : Type*} [MeasurableSpace X]
    (T_cur : X ≃ᵐ X) {Δ S : Set X} (hΔm : MeasurableSet Δ) (hΔS : Δ ⊆ S)
    (hS_img : T_cur '' S = S) (Φ : (T_cur '' Δ) ≃ᵐ (T_cur '' Δ)) :
    modifyMeasurableEquivOnSubset T_cur hΔm Φ '' S = S := by
  let T_next := modifyMeasurableEquivOnSubset T_cur hΔm Φ
  ext y; refine ⟨?_, fun hyS ↦ ⟨T_next.symm y, ?_, T_next.apply_symm_apply y⟩⟩
  · rintro ⟨x, hxS, rfl⟩
    by_cases hxΔ : x ∈ Δ
    · rw [modifyMeasurableEquivOnSubset_apply_of_mem T_cur hΔm Φ hxΔ]
      exact (hS_img ▸ image_mono hΔS) (Φ ⟨T_cur x, mem_image_of_mem T_cur hxΔ⟩).2
    · rw [modifyMeasurableEquivOnSubset_apply_of_notMem T_cur hΔm Φ hxΔ]
      exact mapsTo_of_image_eq hS_img hxS
  · have hy_img : T_next (T_next.symm y) ∈ S := by rwa [T_next.apply_symm_apply]
    by_cases hsymmΔ : T_next.symm y ∈ Δ
    · exact hΔS hsymmΔ
    · rw [modifyMeasurableEquivOnSubset_apply_of_notMem T_cur hΔm Φ hsymmΔ] at hy_img
      simpa using mapsTo_symm_of_image_eq T_cur.toEquiv hS_img hy_img

/-- **Inductive tower-top surgery (`arXiv:2211.06599`, lines 118–145)**: given disjoint measurable
sets `U` and `A_next`, a positive-measure measurable subset `W ⊆ U`, and a measure-preserving
automorphism `T_cur : X ≃ᵐ X` acting ergodically on both `U` and `A_next`, for every `δ > 0`
there exist a measure-preserving automorphism `T_next : X ≃ᵐ X` and a measurable subset
`Δ ⊆ W ∪ A_next` with `μ Δ < ENNReal.ofReal δ` such that `T_next` agrees with `T_cur` outside `Δ`,
preserves `U ∪ A_next`, and restricts to an ergodic transformation on `U ∪ A_next`. -/
theorem exists_ergodic_top_level_step
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {U W A_next : Set X} (hUm : MeasurableSet U) (hWm : MeasurableSet W)
    (hAm : MeasurableSet A_next) (hWU : W ⊆ U) (_hdisj_UA : Disjoint U A_next)
    (hWpos : 0 < μ W) (hApos : 0 < μ A_next)
    {T_cur : X ≃ᵐ X} (hT_cur : MeasurePreserving T_cur μ μ)
    (hU_img : T_cur '' U = U)
    (hU_erg : Ergodic (MapsTo.restrict T_cur U U (mapsTo_of_image_eq hU_img))
      (μ.comap (Subtype.val : U → X)))
    (hA_img : T_cur '' A_next = A_next)
    (hA_erg : Ergodic (MapsTo.restrict T_cur A_next A_next (mapsTo_of_image_eq hA_img))
      (μ.comap (Subtype.val : A_next → X)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T_next : X ≃ᵐ X) (Δ : Set X),
      MeasurableSet Δ ∧ Δ ⊆ W ∪ A_next ∧ MeasurePreserving T_next μ μ ∧
      μ Δ < ENNReal.ofReal δ ∧ (∀ x : X, x ∉ Δ → T_next x = T_cur x) ∧
      ∃ hUA_img : T_next '' (U ∪ A_next) = U ∪ A_next,
        Ergodic (MapsTo.restrict T_next (U ∪ A_next) (U ∪ A_next) (mapsTo_of_image_eq hUA_img))
          (μ.comap (Subtype.val : (U ∪ A_next : Set X) → X)) := by
  classical
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 3) := ENNReal.ofReal_pos.mpr (by linarith)
  have hμ_atom : IsAtomless μ := isAtomless_iff_nullSingletonClass.mpr inferInstance
  obtain ⟨Δ_W, hΔWm, hΔW_sub, hΔW_pos, hΔW_le⟩ :=
    hμ_atom.exists_subset_measure_pos_le hWm hWpos (measure_lt_top μ W) hε_pos
  obtain ⟨Δ_A, hΔAm, hΔA_sub, hΔA_pos, hΔA_le⟩ :=
    hμ_atom.exists_subset_measure_pos_le hAm hApos (measure_lt_top μ A_next) hε_pos
  let Δ : Set X := Δ_W ∪ Δ_A
  have hΔm : MeasurableSet Δ := hΔWm.union hΔAm
  have hΔ_sub : Δ ⊆ W ∪ A_next := union_subset_union hΔW_sub hΔA_sub
  have hΔ_lt : μ Δ < ENNReal.ofReal δ := lt_of_le_of_lt
    ((measure_union_le Δ_W Δ_A).trans ((add_le_add hΔW_le hΔA_le).trans_eq
      (ENNReal.ofReal_add (by linarith) (by linarith)).symm))
    ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith))
  let UA : Set X := U ∪ A_next; have hUAm : MeasurableSet UA := hUm.union hAm
  have hUA_img_cur : T_cur '' UA = UA := by rw [image_union, hU_img, hA_img]
  let T_UA : UA ≃ᵐ UA := restrictMeasurableEquiv T_cur hUA_img_cur
  let μ_UA : Measure UA := μ.comap (Subtype.val : UA → X)
  have hemb_UA := MeasurableEmbedding.subtype_coe hUAm
  have hT_UA_mp := measurePreserving_restrictMeasurableEquiv hT_cur hUAm hUA_img_cur
  let T_U : U ≃ᵐ U := restrictMeasurableEquiv T_cur hU_img
  let T_A : A_next ≃ᵐ A_next := restrictMeasurableEquiv T_cur hA_img
  have hT_UA_aper : IsAperiodic T_UA μ_UA := by
    rw [isAperiodic_iff]
    have : StandardBorelSpace U := hUm.standardBorel
    have : StandardBorelSpace A_next := hAm.standardBorel
    have : IsAtomless (μ.comap (Subtype.val : U → X)) :=
      isAtomless_iff_nullSingletonClass.mpr inferInstance
    have : IsAtomless (μ.comap (Subtype.val : A_next → X)) :=
      isAtomless_iff_nullSingletonClass.mpr inferInstance
    have hper : ∀ {S₀ : Set X} (hS_img : T_cur '' S₀ = S₀) (x : UA) (hx : x.1 ∈ S₀) (n : ℕ),
        (T_UA : UA → UA)^[n] x = x →
        ((restrictMeasurableEquiv T_cur hS_img : S₀ → S₀)^[n] ⟨x.1, hx⟩) = ⟨x.1, hx⟩ :=
      fun hS_img x hx n hnx ↦ Subtype.ext <| by
        rw [restrictMeasurableEquiv_iterate_val T_cur hS_img,
          ← restrictMeasurableEquiv_iterate_val T_cur hUA_img_cur, hnx]
    let PerU : Set U := {u : U | ∃ n, 1 ≤ n ∧ (T_U : U → U)^[n] u = u}
    let PerA : Set A_next := {a : A_next | ∃ n, 1 ≤ n ∧ (T_A : A_next → A_next)^[n] a = a}
    have hper_sub : {x : UA | ∃ n : ℕ, 1 ≤ n ∧ (T_UA : UA → UA)^[n] x = x} ⊆
        (Subtype.val : UA → X) ⁻¹'
          ((Subtype.val : U → X) '' PerU ∪ (Subtype.val : A_next → X) '' PerA) := by
      rintro x ⟨n, hn1, hnx⟩; rcases x.2 with hxU | hxA
      · exact Or.inl ⟨⟨x.1, hxU⟩, ⟨n, hn1, hper hU_img x hxU n hnx⟩, rfl⟩
      · exact Or.inr ⟨⟨x.1, hxA⟩, ⟨n, hn1, hper hA_img x hxA n hnx⟩, rfl⟩
    exact le_antisymm ((measure_mono hper_sub).trans ((comap_subtype_preimage_le μ hUAm _).trans
      (measure_union_null
        (by rw [← (MeasurableEmbedding.subtype_coe hUm).comap_apply]
            exact isAperiodic_iff.mp hU_erg.isAperiodic)
        (by rw [← (MeasurableEmbedding.subtype_coe hAm).comap_apply]
            exact isAperiodic_iff.mp hA_erg.isAperiodic)).le)) bot_le
  let Δ' : Set X := T_cur '' Δ; have hΔ'm := T_cur.measurableEmbedding.measurableSet_image.mpr hΔm
  have hΔ'_UA : Δ' ⊆ UA :=
    hUA_img_cur ▸ image_mono (hΔ_sub.trans (union_subset_union hWU Subset.rfl))
  let D' : Set UA := (Subtype.val : UA → X) ⁻¹' Δ'
  have hD'm := hΔ'm.preimage hemb_UA.measurable
  have hD'_exh : IsExhaustiveSet T_UA μ_UA D' := by
    rw [isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero hT_UA_mp]; refine ⟨hD'm, ?_⟩
    have hexh_part : ∀ {S₀ Δ₀ : Set X} (hSm : MeasurableSet S₀) (hΔ₀m : MeasurableSet Δ₀),
        0 < μ Δ₀ → Δ₀ ⊆ S₀ → ∀ (hS_img : T_cur '' S₀ = S₀),
        Ergodic (MapsTo.restrict T_cur S₀ S₀ (mapsTo_of_image_eq hS_img))
          (μ.comap (Subtype.val : S₀ → X)) →
        μ ((Subtype.val : S₀ → X) '' (Set.univ \
          orbitSaturation (restrictMeasurableEquiv T_cur hS_img)
            ((Subtype.val : S₀ → X) ⁻¹' (T_cur '' Δ₀)))) = 0 := by
      intro S₀ Δ₀ hSm hΔ₀m hΔ₀pos hΔ₀S hS_img hS_erg
      have hDS_pos : 0 < (μ.comap (Subtype.val : S₀ → X))
          ((Subtype.val : S₀ → X) ⁻¹' (T_cur '' Δ₀)) := by
        rw [(MeasurableEmbedding.subtype_coe hSm).comap_apply]
        have himg : (Subtype.val : S₀ → X) '' ((Subtype.val : S₀ → X) ⁻¹' (T_cur '' Δ₀)) =
            T_cur '' Δ₀ := by
          ext x; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right,
            mem_preimage]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(hS_img ▸ image_mono hΔ₀S) h, h⟩⟩
        rwa [himg, measure_image_measurableEquiv hT_cur hΔ₀m]
      rw [← (MeasurableEmbedding.subtype_coe hSm).comap_apply]
      exact ((isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero
        (measurePreserving_restrictMeasurableEquiv hT_cur hSm hS_img)).mp
        (hS_erg.isExhaustiveSet_of_pos ((T_cur.measurableEmbedding.measurableSet_image.mpr
          hΔ₀m).preimage (MeasurableEmbedding.subtype_coe hSm).measurable) hDS_pos.ne')).2
    have hsat_lift : ∀ {S₀ Δ₀ : Set X} (hΔ₀_sub : Δ₀ ⊆ Δ) (hS_img : T_cur '' S₀ = S₀)
        (x : UA) (hxS : x.1 ∈ S₀),
        ⟨x.1, hxS⟩ ∈ orbitSaturation (restrictMeasurableEquiv T_cur hS_img)
          ((Subtype.val : S₀ → X) ⁻¹' (T_cur '' Δ₀)) → x ∈ orbitSaturation T_UA D' := by
      intro S₀ Δ₀ hΔ₀_sub hS_img x hxS hxSat
      rcases mem_orbitSaturation_iff.mp hxSat with ⟨n, hn⟩ | ⟨n, hn⟩
      · refine mem_orbitSaturation_iff.mpr (Or.inl ⟨n, ?_⟩); simp only [D', mem_preimage] at hn ⊢
        rw [restrictMeasurableEquiv_iterate_val T_cur hUA_img_cur,
          ← restrictMeasurableEquiv_iterate_val T_cur hS_img n ⟨x.1, hxS⟩]
        exact image_mono hΔ₀_sub hn
      · refine mem_orbitSaturation_iff.mpr (Or.inr ⟨n, ?_⟩); simp only [D', mem_preimage] at hn ⊢
        rw [restrictMeasurableEquiv_symm_iterate_val T_cur hUA_img_cur,
          ← restrictMeasurableEquiv_symm_iterate_val T_cur hS_img n ⟨x.1, hxS⟩]
        exact image_mono hΔ₀_sub hn
    have hcompl_sub : Set.univ \ orbitSaturation T_UA D' ⊆ (Subtype.val : UA → X) ⁻¹'
        (((Subtype.val : U → X) '' (Set.univ \ orbitSaturation T_U
          ((Subtype.val : U → X) ⁻¹' (T_cur '' Δ_W)))) ∪
         ((Subtype.val : A_next → X) '' (Set.univ \ orbitSaturation T_A
          ((Subtype.val : A_next → X) ⁻¹' (T_cur '' Δ_A))))) := by
      intro x ⟨_, hx_notSat⟩; rcases x.2 with hxU | hxA
      · exact Or.inl ⟨⟨x.1, hxU⟩, ⟨trivial, fun h ↦ hx_notSat
          (hsat_lift subset_union_left hU_img x hxU h)⟩, rfl⟩
      · exact Or.inr ⟨⟨x.1, hxA⟩, ⟨trivial, fun h ↦ hx_notSat
          (hsat_lift subset_union_right hA_img x hxA h)⟩, rfl⟩
    exact le_antisymm ((measure_mono hcompl_sub).trans
      ((comap_subtype_preimage_le μ hUAm _).trans (measure_union_null
        (hexh_part hUm hΔWm hΔW_pos (hΔW_sub.trans hWU) hU_img hU_erg)
        (hexh_part hAm hΔAm hΔA_pos hΔA_sub hA_img hA_erg)).le)) bot_le
  obtain ⟨D'₀, hD'₀m, P_cur, hD'₀_sub, _, hD'_diff, _, hP_mp, _, hP_spec⟩ :=
    exists_inducedMeasurableEquiv_of_exhaustive hT_UA_mp hD'm hD'_exh MeasurableSet.empty (by simp)
  let μ_D'₀ : Measure D'₀ := μ_UA.comap (Subtype.val : D'₀ → UA)
  have hemb_D'₀ := MeasurableEmbedding.subtype_coe hD'₀m
  have hStd_UA : StandardBorelSpace UA := hUAm.standardBorel
  have hStd_D'₀ : StandardBorelSpace D'₀ := hD'₀m.standardBorel
  have hμD'₀_pos : 0 < μ_D'₀ Set.univ := by
    have hD'pos : 0 < μ_UA D' := by
      dsimp only [μ_UA]; rw [hemb_UA.comap_apply]
      have himg : (Subtype.val : UA → X) '' D' = Δ' := by
        ext x; simp only [D', mem_image, Subtype.exists, exists_and_right, exists_eq_right,
          mem_preimage]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hΔ'_UA h, h⟩⟩
      rw [himg]; dsimp only [Δ']; rw [measure_image_measurableEquiv hT_cur hΔm]
      exact lt_of_lt_of_le hΔW_pos (measure_mono subset_union_left)
    have hD'_eq : μ_UA D' = μ_UA D'₀ := by
      dsimp only [μ_UA, D']
      rw [← union_sdiff_cancel hD'₀_sub,
        measure_union disjoint_sdiff_self_right (hD'm.diff hD'₀m), hD'_diff, add_zero]
    dsimp only [μ_D'₀]; rwa [hemb_D'₀.comap_apply, Set.image_univ, Subtype.range_val, ← hD'_eq]
  have hμD'₀_ne_top : μ_D'₀ Set.univ ≠ ⊤ := measure_ne_top μ_D'₀ Set.univ
  let ν_D'₀ : Measure D'₀ := (μ_D'₀ Set.univ)⁻¹ • μ_D'₀
  have : IsProbabilityMeasure ν_D'₀ := ⟨by
    dsimp only [ν_D'₀]
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμD'₀_pos.ne' hμD'₀_ne_top]⟩
  have : NullSingletonClass ν_D'₀ := nullSingletonClass_smul _
  obtain ⟨S_erg, hS_mp_ν, hS_erg_ν⟩ := exists_ergodic_measurableEquiv_standardBorel ν_D'₀
  have hS_mp : MeasurePreserving S_erg μ_D'₀ μ_D'₀ := by
    have hsc := hS_mp_ν.smul_measure (μ_D'₀ Set.univ); dsimp only [ν_D'₀] at hsc
    rwa [smul_smul, ENNReal.mul_inv_cancel hμD'₀_pos.ne' hμD'₀_ne_top, one_smul] at hsc
  have hS_erg : Ergodic S_erg μ_D'₀ := by
    have hsc := ergodic_smul_measure hS_erg_ν (μ_D'₀ Set.univ); dsimp only [ν_D'₀] at hsc
    rwa [smul_smul, ENNReal.mul_inv_cancel hμD'₀_pos.ne' hμD'₀_ne_top, one_smul] at hsc
  let Φ_D'₀ : D'₀ ≃ᵐ D'₀ := P_cur.symm.trans S_erg
  let Δ₀ : Set X := (Subtype.val : UA → X) '' D'₀
  have hΔ₀m : MeasurableSet Δ₀ := hemb_UA.measurableSet_image.mpr hD'₀m
  have hΔ₀_sub_Δ' : Δ₀ ⊆ Δ' := by rintro _ ⟨y, hy, rfl⟩; exact hD'₀_sub hy
  let Δ₀' : Set X := T_cur.symm '' Δ₀
  have hΔ₀'m : MeasurableSet Δ₀' := T_cur.symm.measurableEmbedding.measurableSet_image.mpr hΔ₀m
  have hΔ₀'_sub_Δ : Δ₀' ⊆ Δ := by
    rintro _ ⟨y, hy, rfl⟩; rcases hΔ₀_sub_Δ' hy with ⟨x, hxΔ, rfl⟩; rwa [T_cur.symm_apply_apply]
  have hT_cur_Δ₀' : T_cur '' Δ₀' = Δ₀ := by
    ext y; simp only [Δ₀', mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rwa [← hy, T_cur.apply_symm_apply],
      fun hy ↦ ⟨T_cur.symm y, ⟨y, hy, rfl⟩, T_cur.apply_symm_apply y⟩⟩
  let f_to : (T_cur '' Δ₀') → D'₀ := fun x ↦
    ⟨⟨x.1, (hΔ₀_sub_Δ'.trans hΔ'_UA) (hT_cur_Δ₀' ▸ x.2)⟩, by
      rcases (hT_cur_Δ₀' ▸ x.2 : x.1 ∈ Δ₀) with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx : y = ⟨x.1, _⟩) ▸ hy⟩
  let eΔ₀ : (T_cur '' Δ₀') ≃ᵐ D'₀ :=
    { toFun := f_to, invFun := fun y ↦ ⟨y.1.1, by rw [hT_cur_Δ₀']; exact ⟨y.1, y.2, rfl⟩⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl),
      measurable_toFun := Measurable.subtype_mk (Measurable.subtype_mk measurable_subtype_coe),
      measurable_invFun := Measurable.subtype_mk
        (h := fun y : D'₀ ↦ by rw [hT_cur_Δ₀']; exact ⟨y.1, y.2, rfl⟩)
        (measurable_subtype_coe.comp measurable_subtype_coe) }
  have heΔ₀_mp : MeasurePreserving eΔ₀ (μ.comap (Subtype.val : (T_cur '' Δ₀') → X)) μ_D'₀ := by
    have hemb_img := MeasurableEmbedding.subtype_coe
      (T_cur.measurableEmbedding.measurableSet_image.mpr hΔ₀'m)
    refine ⟨eΔ₀.measurable, ?_⟩; ext s hs
    rw [Measure.map_apply eΔ₀.measurable hs, hemb_img.comap_apply, hemb_D'₀.comap_apply,
      hemb_UA.comap_apply]
    congr 1; ext x; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, eΔ₀,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mem_preimage]
    refine ⟨fun ⟨hximg, hm⟩ ↦ ⟨(hΔ₀_sub_Δ'.trans hΔ'_UA) (hT_cur_Δ₀' ▸ hximg), ?_, hm⟩,
      fun ⟨_, hy, hm⟩ ↦ ⟨show x ∈ T_cur '' Δ₀' by rw [hT_cur_Δ₀']; exact ⟨⟨x, _⟩, hy, rfl⟩, hm⟩⟩
    rcases (hT_cur_Δ₀' ▸ hximg : x ∈ Δ₀) with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = ⟨x, _⟩) ▸ hy
  let Φ : (T_cur '' Δ₀') ≃ᵐ (T_cur '' Δ₀') := eΔ₀.trans (Φ_D'₀.trans eΔ₀.symm)
  have hΦ_mp : MeasurePreserving Φ (μ.comap (Subtype.val : (T_cur '' Δ₀') → X))
      (μ.comap (Subtype.val : (T_cur '' Δ₀') → X)) :=
    (heΔ₀_mp.symm eΔ₀).comp ((hS_mp.comp (hP_mp.symm P_cur)).comp heΔ₀_mp)
  let T_next : X ≃ᵐ X := modifyMeasurableEquivOnSubset T_cur hΔ₀'m Φ
  have hT_next_mp := measurePreserving_modifyMeasurableEquivOnSubset hT_cur hΔ₀'m hΦ_mp
  have hUA_img_next : T_next '' UA = UA :=
    image_modifyMeasurableEquivOnSubset_eq T_cur hΔ₀'m
      ((hΔ₀'_sub_Δ.trans hΔ_sub).trans (union_subset_union hWU Subset.rfl)) hUA_img_cur Φ
  refine ⟨T_next, Δ₀', hΔ₀'m, hΔ₀'_sub_Δ.trans hΔ_sub, hT_next_mp,
    lt_of_le_of_lt (measure_mono hΔ₀'_sub_Δ) hΔ_lt,
    fun _ hx ↦ modifyMeasurableEquivOnSubset_apply_of_notMem T_cur hΔ₀'m Φ hx, hUA_img_next, ?_⟩
  let T'_UA : UA ≃ᵐ UA := restrictMeasurableEquiv T_next hUA_img_next
  refine Ergodic.of_preimage_eq
    (measurePreserving_restrictMeasurableEquiv hT_next_mp hUAm hUA_img_next) fun {B} hBm hB_inv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ]
  have hmemD'₀ : ∀ u : UA, u.1 ∈ Δ₀ → u ∈ D'₀ := fun u ⟨y, hy, hyu⟩ ↦ (Subtype.ext hyu) ▸ hy
  have hhit_step : ∀ (u : UA) {N : ℕ}, 1 ≤ N →
      (∀ j, 1 ≤ j → j < N → ((T_UA : UA → UA)^[j] u).1 ∉ Δ₀) →
      ((T_UA : UA → UA)^[N] u).1 ∈ Δ₀ →
      (∀ j ≤ N - 1, (T'_UA : UA → UA)^[j] u = (T_UA : UA → UA)^[j] u) ∧
      ((T_UA : UA → UA)^[N - 1] u).1 ∈ Δ₀' ∧
      ∀ (w : D'₀), ((T_UA : UA → UA)^[N] u) = w.1 → (T'_UA : UA → UA)^[N] u = (Φ_D'₀ w).1 := by
    intro u N hN1 havoid hhit
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN1
    have hiter : ∀ j ≤ N - 1, (T'_UA : UA → UA)^[j] u = (T_UA : UA → UA)^[j] u := by
      intro j; induction j with | zero => intro _; rfl | succ j ih =>
        intro hj; rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]; apply Subtype.ext
        refine modifyMeasurableEquivOnSubset_apply_of_notMem T_cur hΔ₀'m Φ fun hmΔ ↦
          havoid (j + 1) (Nat.succ_pos j) (by omega) ?_
        rw [iterate_succ_apply']; change T_cur (((T_UA : UA → UA)^[j] u).1) ∈ Δ₀
        rw [← hT_cur_Δ₀']; exact mem_image_of_mem T_cur hmΔ
    have hstep1 : T_cur (((T_UA : UA → UA)^[N - 1] u).1) = ((T_UA : UA → UA)^[N] u).1 := by
      rw [← hN_eq, iterate_succ_apply']; rfl
    have hprev : ((T_UA : UA → UA)^[N - 1] u).1 ∈ Δ₀' := by
      rcases (hT_cur_Δ₀'.symm ▸ hstep1.symm ▸ hhit : T_cur (((T_UA : UA → UA)^[N - 1] u).1) ∈
        T_cur '' Δ₀') with ⟨z, hzΔ, hz_eq⟩
      exact (T_cur.injective hz_eq) ▸ hzΔ
    refine ⟨hiter, hprev, fun w hw ↦ ?_⟩
    rw [← hN_eq, iterate_succ_apply', hiter (N - 1) le_rfl]; apply Subtype.ext
    change T_next (((T_UA : UA → UA)^[N - 1] u).1) = (Φ_D'₀ w).1.1
    rw [modifyMeasurableEquivOnSubset_apply_of_mem T_cur hΔ₀'m Φ hprev]
    have hsub_eq : (⟨T_cur (((T_UA : UA → UA)^[N - 1] u).1),
        mem_image_of_mem T_cur hprev⟩ : T_cur '' Δ₀') = eΔ₀.symm w :=
      Subtype.ext (hstep1.trans (congrArg Subtype.val hw))
    simp only [Φ, MeasurableEquiv.coe_trans, Function.comp_apply, hsub_eq, eΔ₀.apply_symm_apply]
    rfl
  have hstep_D'₀ : ∀ y : D'₀, ((Φ_D'₀ (P_cur y)).1 ∈ B ↔ y.1 ∈ B) := fun y ↦ by
    obtain ⟨hk1, _, hPy_eq, hmin⟩ := hP_spec y
    obtain ⟨_, _, hk_hit⟩ := hhit_step y.1 hk1
      (fun j hj1 hjk hmem ↦ hmin j hj1 hjk (hΔ₀_sub_Δ' hmem))
      (hPy_eq ▸ ⟨P_cur y, (P_cur y).2, rfl⟩)
    have hB_iter : ∀ m : ℕ, (T'_UA : UA → UA)^[m] y.1 ∈ B ↔ y.1 ∈ B := fun m ↦ by
      induction m with | zero => rfl | succ m ih =>
        rw [iterate_succ_apply']; exact (Set.ext_iff.mp hB_inv _).trans ih
    rw [← hk_hit (P_cur y) hPy_eq.symm]; exact hB_iter _
  have hBD'₀_inv : S_erg ⁻¹' ((Subtype.val : D'₀ → UA) ⁻¹' B) =
      (Subtype.val : D'₀ → UA) ⁻¹' B := by
    ext z; simp only [mem_preimage]
    have hSz : Φ_D'₀ (P_cur z) = S_erg z := by
      dsimp only [Φ_D'₀, MeasurableEquiv.coe_trans, Function.comp_apply]
      rw [P_cur.symm_apply_apply]
    have hiff := hstep_D'₀ z; rwa [hSz] at hiff
  have hsweep_B : ∀ {C : Set UA}, MeasurableSet C → (T'_UA) ⁻¹' C = C →
      μ_D'₀ ((Subtype.val : D'₀ → UA) ⁻¹' C) = 0 → μ_UA C = 0 := by
    intro C hCm hC_inv hCD'₀_sub_zero
    have hCD'₀_zero : μ_UA (C ∩ D'₀) = 0 := by
      rw [inter_comm, ← Subtype.image_preimage_val]
      simpa [μ_D'₀, hemb_D'₀.comap_apply] using hCD'₀_sub_zero
    have hSatD'₀_sub : orbitSaturation T_UA D'₀ ⊆ orbitSaturation T'_UA D'₀ := by
      intro x hxSat; rw [mem_orbitSaturation_iff] at hxSat ⊢
      rcases hxSat with ⟨n, hn⟩ | ⟨n, hn⟩
      · left; have hex : ∃ m, (T_UA : UA → UA)^[m] x ∈ D'₀ := ⟨n, hn⟩
        let n₀ := Nat.find hex
        have hn₀_spec : (T_UA : UA → UA)^[n₀] x ∈ D'₀ := Nat.find_spec hex
        rcases Nat.eq_zero_or_pos n₀ with hn₀0 | hn₀pos
        · exact ⟨0, by rw [hn₀0] at hn₀_spec; exact hn₀_spec⟩
        · obtain ⟨_, _, hn_hit⟩ := hhit_step x hn₀pos
            (fun j _ hj hmem ↦ Nat.find_min hex hj (hmemD'₀ _ hmem)) ⟨_, hn₀_spec, rfl⟩
          exact ⟨n₀, by rw [hn_hit ⟨_, hn₀_spec⟩ rfl]; exact (Φ_D'₀ _).2⟩
      · right; have hex : ∃ m, (T_UA.symm : UA → UA)^[m] x ∈ D'₀ := ⟨n, hn⟩
        let n₀ := Nat.find hex
        have hiter_symm : ∀ m ≤ n₀, (T'_UA.symm : UA → UA)^[m] x = (T_UA.symm : UA → UA)^[m] x := by
          intro m; induction m with | zero => intro _; rfl | succ m ih =>
            intro hm
            rw [iterate_succ_apply', iterate_succ_apply', ih (by omega)]; apply Subtype.ext
            exact modifyMeasurableEquivOnSubset_symm_apply_of_notMem T_cur hΔ₀'m Φ fun hm_img ↦
              Nat.find_min hex (by omega : m < n₀) (hmemD'₀ _ (hT_cur_Δ₀' ▸ hm_img))
        exact ⟨n₀, by rw [hiter_symm n₀ le_rfl]; exact Nat.find_spec hex⟩
    have hD'₀_exh_compl : μ_UA (Set.univ \ orbitSaturation T_UA D'₀) = 0 := by
      have hsub : Set.univ \ orbitSaturation T_UA D'₀ ⊆
          (Set.univ \ orbitSaturation T_UA D') ∪ orbitSaturation T_UA (D' \ D'₀) := by
        intro x ⟨_, hx_not₀⟩; by_cases hx_D' : x ∈ orbitSaturation T_UA D'
        · right; rcases mem_orbitSaturation_iff.mp hx_D' with ⟨n, hn⟩ | ⟨n, hn⟩
          · exact mem_orbitSaturation_iff.mpr
              (Or.inl ⟨n, hn, fun h0 ↦ hx_not₀ (mem_orbitSaturation_iff.mpr (Or.inl ⟨n, h0⟩))⟩)
          · exact mem_orbitSaturation_iff.mpr
              (Or.inr ⟨n, hn, fun h0 ↦ hx_not₀ (mem_orbitSaturation_iff.mpr (Or.inr ⟨n, h0⟩))⟩)
        · exact Or.inl ⟨trivial, hx_D'⟩
      exact measure_mono_null hsub (measure_union_null
        ((isExhaustiveSet_iff_measure_compl_orbitSaturation_eq_zero hT_UA_mp).mp hD'_exh).2
        (measure_orbitSaturation_eq_zero_of_null hT_UA_mp (hD'm.diff hD'₀m) hD'_diff))
    have hC_sub : C ⊆ orbitSaturation T'_UA (C ∩ D'₀) ∪ (Set.univ \ orbitSaturation T_UA D'₀) := by
      intro x hxC; by_cases hxSat : x ∈ orbitSaturation T_UA D'₀
      · left
        have hC_iter : ∀ (m : ℕ) (z : UA), (T'_UA : UA → UA)^[m] z ∈ C ↔ z ∈ C := fun m z ↦ by
          induction m generalizing z with | zero => rfl | succ m ih =>
            rw [iterate_succ_apply, ih (T'_UA z), ← mem_preimage, hC_inv]
        rcases mem_orbitSaturation_iff.mp (hSatD'₀_sub hxSat) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact mem_orbitSaturation_iff.mpr (Or.inl ⟨m, (hC_iter m x).mpr hxC, hm⟩)
        · have h_back : (T'_UA : UA → UA)^[m] ((T'_UA.symm : UA → UA)^[m] x) = x := by
            have hid := iterate_equiv_symm_iterate T'_UA.symm m x
            simpa only [MeasurableEquiv.symm_symm] using hid
          refine mem_orbitSaturation_iff.mpr (Or.inr ⟨m, ?_, hm⟩)
          exact (hC_iter m _).mp (by rw [h_back]; exact hxC)
      · exact Or.inr ⟨trivial, hxSat⟩
    exact measure_mono_null hC_sub (measure_union_null
      (measure_orbitSaturation_eq_zero_of_null
        (measurePreserving_restrictMeasurableEquiv hT_next_mp hUAm hUA_img_next)
        (hCm.inter hD'₀m) hCD'₀_zero) hD'₀_exh_compl)
  rcases hS_erg.measure_self_or_compl_eq_zero (hBm.preimage hemb_D'₀.measurable).nullMeasurableSet
      (Eventually.of_forall fun z ↦ Set.ext_iff.mp hBD'₀_inv z) with hB0 | hBc0
  · exact Or.inl (hsweep_B hBm hB_inv hB0)
  · exact Or.inr (hsweep_B hBm.compl (by rw [preimage_compl]; exact congrArg compl hB_inv) hBc0)

end TopLevelSurgery

end Papers.arxiv_2211_06599
