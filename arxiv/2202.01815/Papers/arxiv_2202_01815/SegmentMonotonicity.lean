module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Lassak, "Position of the centroid of a planar convex body", arXiv:2202.01815 (v1),
https://arxiv.org/abs/2202.01815. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# Planar Triangle Ray-from-Vertex Integral Monotonicity

This module formalizes the ray-from-vertex integral monotonicity principle for convex subsets of
planar triangles in `EuclideanSpace ℝ (Fin 2)`, used to compare second-coordinate centroids of
truncated wings and complement regions.

## Main declarations

- `Papers.«arxiv-2202.01815».unitOpenTriangle`, `Papers.«arxiv-2202.01815».unitClosedTriangle`,
  `Papers.«arxiv-2202.01815».volume_unitClosedTriangle_sdiff_unitOpenTriangle`: the standard unit
  open and closed triangles in `ℝ × ℝ`, whose difference has Lebesgue measure zero.
- `Papers.«arxiv-2202.01815».rayPolarMap`, `Papers.«arxiv-2202.01815».rayPolarMap_injOn`,
  `Papers.«arxiv-2202.01815».rayPolarMap_image`,
  `Papers.«arxiv-2202.01815».det_fderiv_rayPolarMap`,
  `Papers.«arxiv-2202.01815».integral_unitTriangle_eq_rayPolar`: the ray-polar parametrization
  `(ρ, t) ↦ (ρ * (1 - t), ρ * t)` from `(0, 1) × (0, 1)` onto the unit open triangle, with
  Jacobian determinant `ρ` and resulting Fubini change-of-variables formula.
- `Papers.«arxiv-2202.01815».ae_eq_Ioo_of_downward`,
  `Papers.«arxiv-2202.01815».oneDim_ray_subset_le`,
  `Papers.«arxiv-2202.01815».oneDim_ray_sdiff_ge`: one-dimensional moment comparisons for
  downward-closed subsets of `(0, 1)`.
- `Papers.«arxiv-2202.01815».unitTriangle_subset_linear_le`,
  `Papers.«arxiv-2202.01815».unitTriangle_sdiff_linear_ge`: linear coordinate integral bounds
  for convex subsets of `unitClosedTriangle` containing `(0, 0)` and their complements.
- `Papers.«arxiv-2202.01815».triangleRayAffineEquiv`,
  `Papers.«arxiv-2202.01815».triangleRayAffineEquiv_image_unitClosedTriangle`,
  `Papers.«arxiv-2202.01815».triangle_subset_secondCoord_le`,
  `Papers.«arxiv-2202.01815».triangle_sdiff_secondCoord_ge`: affine transport to any
  non-degenerate planar triangle `convexHull ℝ {v, a, b}` in `EuclideanSpace ℝ (Fin 2)` with
  `v 1 = 0`, `0 ≤ a 1`, `0 ≤ b 1`, yielding second-coordinate integral bounds for measurable
  convex subsets `K` containing `v` and their complements `convexHull ℝ {v, a, b} \ K`.

## Source correspondence

- `arXivCentroid.tex` (`arXiv:2202.01815v1`, Section 2, Parts 5, 7,
  and 8): ray-from-vertex segment monotonicity on planar triangles.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Module
open scoped ENNReal

namespace Papers.arxiv_2202_01815

/-! ### Section 1: Planar triangular affine chart and Jacobian change of variables -/

/-- The open standard unit triangle `{(s₁, s₂) | 0 < s₁ ∧ 0 < s₂ ∧ s₁ + s₂ < 1}` in `ℝ × ℝ`. -/
def unitOpenTriangle : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

/-- The closed standard unit triangle `{(s₁, s₂) | 0 ≤ s₁ ∧ 0 ≤ s₂ ∧ s₁ + s₂ ≤ 1}` in `ℝ × ℝ`. -/
def unitClosedTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

@[simp, grind =]
theorem mem_unitOpenTriangle (p : ℝ × ℝ) :
    p ∈ unitOpenTriangle ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 :=
  Iff.rfl

@[simp, grind =]
theorem mem_unitClosedTriangle (p : ℝ × ℝ) :
    p ∈ unitClosedTriangle ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 :=
  Iff.rfl

private lemma unitOpenTriangle_subset_unitClosedTriangle :
    unitOpenTriangle ⊆ unitClosedTriangle := fun _ hp ↦
  ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

private lemma isOpen_unitOpenTriangle : IsOpen unitOpenTriangle := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.1 + p.2 < 1} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  simpa only [unitOpenTriangle, Set.ofPred_and] using h1.inter (h2.inter h3)

private lemma isClosed_unitClosedTriangle : IsClosed unitClosedTriangle := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  simpa only [unitClosedTriangle, Set.ofPred_and] using h1.inter (h2.inter h3)

private lemma isCompact_unitClosedTriangle : IsCompact unitClosedTriangle := by
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    isClosed_unitClosedTriangle fun p hp ↦ ?_
  refine ⟨⟨hp.1, ?_⟩, ⟨hp.2.1, ?_⟩⟩ <;> linarith [hp.1, hp.2.1, hp.2.2]

private lemma measurableSet_unitOpenTriangle : MeasurableSet unitOpenTriangle :=
  isOpen_unitOpenTriangle.measurableSet

private lemma measurableSet_unitClosedTriangle : MeasurableSet unitClosedTriangle :=
  isClosed_unitClosedTriangle.measurableSet

/-- The boundary `unitClosedTriangle \ unitOpenTriangle` has planar Lebesgue measure zero. -/
theorem volume_unitClosedTriangle_sdiff_unitOpenTriangle :
    volume (unitClosedTriangle \ unitOpenTriangle) = 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let f₁ : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let f₂ : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  let f₃ : (ℝ × ℝ) →ₗ[ℝ] ℝ := f₁ + f₂
  have hf₁ : LinearMap.ker f₁ ≠ ⊤ := by
    intro h
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ LinearMap.ker f₁ := h.symm ▸ Submodule.mem_top
    simp [f₁] at hmem
  have hf₂ : LinearMap.ker f₂ ≠ ⊤ := by
    intro h
    have hmem : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.ker f₂ := h.symm ▸ Submodule.mem_top
    simp [f₂] at hmem
  have hf₃ : LinearMap.ker f₃ ≠ ⊤ := by
    intro h
    have hmem : ((1 : ℝ), (0 : ℝ)) ∈ LinearMap.ker f₃ := h.symm ▸ Submodule.mem_top
    simp [f₃, f₁, f₂] at hmem
  have hL₁ : volume (LinearMap.ker f₁ : Set (ℝ × ℝ)) = 0 :=
    Measure.addHaar_submodule volume _ hf₁
  have hL₂ : volume (LinearMap.ker f₂ : Set (ℝ × ℝ)) = 0 :=
    Measure.addHaar_submodule volume _ hf₂
  have hL₃0 : volume (LinearMap.ker f₃ : Set (ℝ × ℝ)) = 0 :=
    Measure.addHaar_submodule volume _ hf₃
  let L₃ : Set (ℝ × ℝ) := {p | p.1 + p.2 = 1}
  have hL₃_eq : L₃ = (fun p : ℝ × ℝ ↦ ((1 : ℝ), (0 : ℝ)) +ᵥ p) ''
      (LinearMap.ker f₃ : Set (ℝ × ℝ)) := by
    ext p
    simp only [L₃, mem_ofPred_eq, mem_image, SetLike.mem_coe, LinearMap.mem_ker, f₃, f₁, f₂,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, vadd_eq_add]
    constructor
    · intro hp
      refine ⟨(p.1 - 1, p.2), ?_, ?_⟩
      · linarith
      · ext <;> simp
    · rintro ⟨q, hq, rfl⟩
      simp only [Prod.fst_add, Prod.snd_add]
      linarith
  have hL₃ : volume L₃ = 0 := by
    rw [hL₃_eq, image_vadd, measure_vadd, hL₃0]
  have hsub : unitClosedTriangle \ unitOpenTriangle ⊆
      (LinearMap.ker f₁ : Set (ℝ × ℝ)) ∪ (LinearMap.ker f₂ : Set (ℝ × ℝ)) ∪ L₃ := by
    intro p hp
    rcases hp with ⟨⟨hp1, hp2, hp12⟩, hnot⟩
    by_cases h1 : p.1 = 0
    · left; left; simpa [f₁] using h1
    · by_cases h2 : p.2 = 0
      · left; right; simpa [f₂] using h2
      · right
        have h1pos : 0 < p.1 := lt_of_le_of_ne hp1 (Ne.symm h1)
        have h2pos : 0 < p.2 := lt_of_le_of_ne hp2 (Ne.symm h2)
        have h12lt : ¬ p.1 + p.2 < 1 := fun hlt ↦ hnot ⟨h1pos, h2pos, hlt⟩
        exact le_antisymm hp12 (not_lt.mp h12lt)
  exact measure_mono_null hsub (measure_union_null (measure_union_null hL₁ hL₂) hL₃)

/-- Ray-polar coordinate map `(ρ, t) ↦ (ρ * (1 - t), ρ * t)` on `ℝ × ℝ`. -/
def rayPolarMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (1 - p.2), p.1 * p.2)

@[simp, grind =]
theorem rayPolarMap_apply (p : ℝ × ℝ) :
    rayPolarMap p = (p.1 * (1 - p.2), p.1 * p.2) :=
  rfl

/-- `rayPolarMap` is injective on the open unit square `Ioo 0 1 ×ˢ Ioo 0 1`. -/
theorem rayPolarMap_injOn : InjOn rayPolarMap (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rintro ⟨ρ₁, t₁⟩ h₁ ⟨ρ₂, t₂⟩ h₂ hEq
  have hsum : ρ₁ = ρ₂ := by
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    simp only [rayPolarMap_apply] at h1 h2
    linarith
  have hsnd : ρ₁ * t₁ = ρ₂ * t₂ := congrArg Prod.snd hEq
  rw [hsum] at hsnd
  have ht : t₁ = t₂ := mul_left_cancel₀ h₂.1.1.ne' hsnd
  ext <;> simp [hsum, ht]

/-- `rayPolarMap` maps the open unit square `Ioo 0 1 ×ˢ Ioo 0 1` onto `unitOpenTriangle`. -/
theorem rayPolarMap_image :
    rayPolarMap '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = unitOpenTriangle := by
  ext ⟨s₁, s₂⟩
  simp only [mem_image, mem_prod, mem_unitOpenTriangle, Prod.exists]
  constructor
  · rintro ⟨ρ, t, ⟨⟨hρ0, hρ1⟩, ⟨ht0, ht1⟩⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    refine ⟨mul_pos hρ0 (sub_pos.mpr ht1), mul_pos hρ0 ht0, ?_⟩
    linarith
  · rintro ⟨hs₁, hs₂, hs12⟩
    refine ⟨s₁ + s₂, s₂ / (s₁ + s₂), ⟨⟨by linarith, hs12⟩, ?_, ?_⟩, ?_⟩
    · exact div_pos hs₂ (by linarith)
    · rw [div_lt_one (by linarith)]
      linarith
    · have hne : s₁ + s₂ ≠ 0 := by linarith
      ext <;> simp [rayPolarMap_apply] <;> field_simp [hne]; ring

private lemma hasFDerivAt_rayPolarMap (p : ℝ × ℝ) :
    HasFDerivAt rayPolarMap
      (((1 - p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hsub : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 : ℝ) - q.2)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hs := (hasFDerivAt_const (1 : ℝ) p).sub hsnd
    rwa [zero_sub] at hs
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * (1 - q.2))
      ((1 - p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hm := hfst.mul hsub
    have heq : p.1 • (-ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (1 - p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ =
        (1 - p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro v
      simp [smul_eq_mul]
      ring
    rwa [heq] at hm
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2)
      (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hm := hfst.mul hsnd
    rwa [add_comm] at hm
  exact h1.prodMk h2

/-- The Jacobian determinant of `rayPolarMap` at `p` equals `p.1`. -/
theorem det_fderiv_rayPolarMap (p : ℝ × ℝ) :
    (fderiv ℝ rayPolarMap p).det = p.1 := by
  rw [(hasFDerivAt_rayPolarMap p).fderiv]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, ContinuousLinearMap.prod_apply,
    sub_apply, add_apply, smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul]
  have hf1 : (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) = 1 := rfl
  have hf2 : (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 1) = 0 := rfl
  have hs1 : (ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) = 0 := rfl
  have hs2 : (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1) = 1 := rfl
  rw [hf1, hf2, hs1, hs2]
  ring

/-- Change-of-variables Fubini formula for a measurable subset `S ⊆ unitClosedTriangle` and a
continuous function `g` on `unitClosedTriangle`. -/
theorem integral_unitTriangle_eq_rayPolar {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S)
    (hS : S ⊆ unitClosedTriangle) {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g unitClosedTriangle) :
    ∫ s in S, g s =
      ∫ t in Ioo (0 : ℝ) 1, ∫ ρ in Ioo (0 : ℝ) 1,
        @ite _ (rayPolarMap (ρ, t) ∈ S) (Classical.propDecidable _)
          (ρ * g (rayPolarMap (ρ, t))) 0 := by
  classical
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let Q : Set (ℝ × ℝ) := U ∩ rayPolarMap ⁻¹' S
  have hUm : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hcont_ray : Continuous rayPolarMap := by
    unfold rayPolarMap
    fun_prop
  have hQm : MeasurableSet Q := hUm.inter (hSm.preimage hcont_ray.measurable)
  have hS0_ae : S =ᵐ[volume] S ∩ unitOpenTriangle := by
    have hdiff : S \ (S ∩ unitOpenTriangle) ⊆ unitClosedTriangle \ unitOpenTriangle := by
      intro p hp
      exact ⟨hS hp.1, fun hpo ↦ hp.2 ⟨hp.1, hpo⟩⟩
    have hnull : volume (S \ (S ∩ unitOpenTriangle)) = 0 :=
      measure_mono_null hdiff volume_unitClosedTriangle_sdiff_unitOpenTriangle
    exact ae_eq_set.mpr
      ⟨hnull, by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]⟩
  have hQ_img : rayPolarMap '' Q = S ∩ unitOpenTriangle := by
    rw [← rayPolarMap_image, Set.image_inter_preimage, Set.inter_comm]
  have h_cov : ∫ s in S, g s = ∫ w in Q, w.1 * g (rayPolarMap w) := by
    rw [setIntegral_congr_set hS0_ae, ← hQ_img]
    refine TauCeti.integral_image_eq_integral_of_eq_abs_det_smul hQm
      (rayPolarMap_injOn.mono inter_subset_left)
      (fun w _ ↦ (hasFDerivAt_rayPolarMap w).differentiableAt) fun w hw ↦ ?_
    rw [det_fderiv_rayPolarMap w, abs_of_pos hw.1.1.1, smul_eq_mul]
  let F : ℝ × ℝ → ℝ := fun w ↦ if rayPolarMap w ∈ S then w.1 * g (rayPolarMap w) else 0
  have hF_ind : F = (rayPolarMap ⁻¹' S).indicator (fun w ↦ w.1 * g (rayPolarMap w)) := by
    funext w
    simp only [F, Set.indicator_apply, Set.mem_preimage]
  have h_ind : ∫ w in Q, w.1 * g (rayPolarMap w) = ∫ w in U, F w := by
    have hpre : MeasurableSet (rayPolarMap ⁻¹' S) := hSm.preimage hcont_ray.measurable
    rw [← setIntegral_indicator hpre, ← hF_ind]
  have h_int_F : IntegrableOn F U volume := by
    obtain ⟨C, hC⟩ := isCompact_unitClosedTriangle.exists_bound_of_continuousOn hg
    have hF_meas : AEStronglyMeasurable F (volume.restrict U) := by
      have hmaps : MapsTo rayPolarMap U unitClosedTriangle := fun w hw ↦
        unitOpenTriangle_subset_unitClosedTriangle (rayPolarMap_image ▸ mem_image_of_mem _ hw)
      have hcg : ContinuousOn (fun w ↦ w.1 * g (rayPolarMap w)) U :=
        continuous_fst.continuousOn.mul (hg.comp hcont_ray.continuousOn hmaps)
      have hmeas_base : AEStronglyMeasurable (fun w ↦ w.1 * g (rayPolarMap w))
          (volume.restrict U) := hcg.aestronglyMeasurable hUm
      have hpre : MeasurableSet (rayPolarMap ⁻¹' S) := hSm.preimage hcont_ray.measurable
      rw [hF_ind]
      exact hmeas_base.indicator hpre
    have hU_lt : volume U < ∞ := by
      have hU_sub : U ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
        Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
      refine lt_of_le_of_lt (measure_mono hU_sub) ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_lt⟩
    refine Integrable.of_bound hF_meas (max C 0) ?_
    filter_upwards [ae_restrict_mem hUm] with w hw
    dsimp only [F]
    split_ifs with hwS
    · have h1 : |w.1| ≤ 1 := by
        rw [abs_of_pos hw.1.1]
        exact hw.1.2.le
      have h2 : |g (rayPolarMap w)| ≤ max C 0 :=
        (hC (rayPolarMap w) (hS hwS)).trans (le_max_left C 0)
      rw [Real.norm_eq_abs, abs_mul]
      simpa [one_mul] using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    · simp
  have h_fubini : ∫ w in U, F w =
      ∫ t in Ioo (0 : ℝ) 1, ∫ ρ in Ioo (0 : ℝ) 1, F (ρ, t) := by
    have h_meas_eq : (volume : Measure (ℝ × ℝ)).restrict U =
        ((volume : Measure ℝ).restrict (Ioo 0 1)).prod
          ((volume : Measure ℝ).restrict (Ioo 0 1)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    change ∫ w, F w ∂((volume : Measure (ℝ × ℝ)).restrict U) = _
    rw [h_meas_eq]
    have h_int' : Integrable F (((volume : Measure ℝ).restrict (Ioo 0 1)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 1))) := by
      rwa [← h_meas_eq]
    exact integral_prod_symm F h_int'
  rw [h_cov, h_ind, h_fubini]

/-! ### Section 2: One-dimensional downward-closed interval integral inequalities -/

/-- Any downward-closed subset `I ⊆ Ioo 0 1` has `r := sSup (insert 0 I) ∈ Icc 0 1` and agrees
almost everywhere with `Ioo 0 r`. -/
theorem ae_eq_Ioo_of_downward {I : Set ℝ} (hIsub : I ⊆ Ioo (0 : ℝ) 1)
    (hIdown : ∀ ρ ρ', 0 < ρ → ρ ≤ ρ' → ρ' ∈ I → ρ ∈ I) :
    sSup (insert (0 : ℝ) I) ∈ Icc (0 : ℝ) 1 ∧
      I =ᵐ[volume] Ioo (0 : ℝ) (sSup (insert (0 : ℝ) I)) := by
  let S₀ : Set ℝ := insert (0 : ℝ) I
  let r : ℝ := sSup S₀
  have hS₀_ne : S₀.Nonempty := ⟨0, mem_insert _ _⟩
  have hS₀_bdd : BddAbove S₀ := ⟨1, fun x hx ↦ by
    rcases hx with rfl | hxI
    · exact zero_le_one
    · exact (hIsub hxI).2.le⟩
  have hr0 : 0 ≤ r := le_csSup hS₀_bdd (mem_insert _ _)
  have hr1 : r ≤ 1 := csSup_le hS₀_ne fun x hx ↦ by
    rcases hx with rfl | hxI
    · exact zero_le_one
    · exact (hIsub hxI).2.le
  have hIoo_sub : Ioo 0 r ⊆ I := by
    intro ρ hρ
    obtain ⟨ρ', hρ'_mem, hρ_lt⟩ := exists_lt_of_lt_csSup hS₀_ne hρ.2
    have hρ'_I : ρ' ∈ I := by
      rcases hρ'_mem with rfl | hmem
      · linarith [hρ.1]
      · exact hmem
    exact hIdown ρ ρ' hρ.1 hρ_lt.le hρ'_I
  have hI_sub_Ioc : I ⊆ Ioc 0 r := fun ρ hρ ↦
    ⟨(hIsub hρ).1, le_csSup hS₀_bdd (mem_insert_of_mem _ hρ)⟩
  have hnull_diff : volume (I \ Ioo 0 r) = 0 := by
    have hsub_sing : I \ Ioo 0 r ⊆ {r} := by
      intro x hx
      have hxIoc := hI_sub_Ioc hx.1
      have hnot : ¬ x < r := fun hlt ↦ hx.2 ⟨hxIoc.1, hlt⟩
      exact le_antisymm hxIoc.2 (not_lt.mp hnot)
    exact measure_mono_null hsub_sing Real.volume_singleton
  have hnull_empty : volume (Ioo 0 r \ I) = 0 := by
    rw [Set.sdiff_eq_empty.mpr hIoo_sub, measure_empty]
  exact ⟨⟨hr0, hr1⟩, ae_eq_set.mpr ⟨hnull_diff, hnull_empty⟩⟩

private lemma integral_Ioo_id (a b : ℝ) (hab : a ≤ b) :
    ∫ ρ in Ioo a b, ρ = (b ^ 2 - a ^ 2) / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_id]

private lemma integral_Ioo_sq (a b : ℝ) (hab : a ≤ b) :
    ∫ ρ in Ioo a b, ρ ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_pow]
  norm_num

/-- Moment comparison on a downward-closed subset `I ⊆ Ioo 0 1`:
`∫ ρ in I, ρ ^ 2 ≤ (2 / 3) * ∫ ρ in I, ρ`. -/
theorem oneDim_ray_subset_le {I : Set ℝ} (hIsub : I ⊆ Ioo (0 : ℝ) 1)
    (hIdown : ∀ ρ ρ', 0 < ρ → ρ ≤ ρ' → ρ' ∈ I → ρ ∈ I) :
    ∫ ρ in I, ρ ^ 2 ≤ (2 / 3 : ℝ) * ∫ ρ in I, ρ := by
  obtain ⟨⟨hr0, hr1⟩, hI_ae⟩ := ae_eq_Ioo_of_downward hIsub hIdown
  rw [setIntegral_congr_set hI_ae, setIntegral_congr_set hI_ae,
    integral_Ioo_sq 0 _ hr0, integral_Ioo_id 0 _ hr0]
  nlinarith [sq_nonneg (sSup (insert (0 : ℝ) I))]

/-- Complement moment comparison for a downward-closed subset `I ⊆ Ioo 0 1`:
`(2 / 3) * ∫ ρ in Ioo 0 1 \ I, ρ ≤ ∫ ρ in Ioo 0 1 \ I, ρ ^ 2`. -/
theorem oneDim_ray_sdiff_ge {I : Set ℝ} (hIsub : I ⊆ Ioo (0 : ℝ) 1)
    (hIdown : ∀ ρ ρ', 0 < ρ → ρ ≤ ρ' → ρ' ∈ I → ρ ∈ I) :
    (2 / 3 : ℝ) * ∫ ρ in (Ioo (0 : ℝ) 1 \ I), ρ ≤
      ∫ ρ in (Ioo (0 : ℝ) 1 \ I), ρ ^ 2 := by
  obtain ⟨⟨hr0, hr1⟩, hI_ae⟩ := ae_eq_Ioo_of_downward hIsub hIdown
  let r : ℝ := sSup (insert (0 : ℝ) I)
  have hne : ∀ᵐ x ∂volume, x ≠ r := by
    have hset : {x : ℝ | ¬x ≠ r} = {r} := by ext x; simp
    rw [ae_iff, hset]
    exact Real.volume_singleton
  have hcomp_ae : (Ioo (0 : ℝ) 1 \ I) =ᵐ[volume] Ioo r 1 := by
    filter_upwards [hI_ae, hne] with x hx hxr
    have hx_iff : x ∈ I ↔ x ∈ Ioo 0 r := by rw [← hx]
    simp only [Set.mem_sdiff, hx_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hnot⟩
      refine ⟨lt_of_le_of_ne ?_ hxr.symm, hx1⟩
      by_contra hlt
      exact hnot ⟨hx0, not_le.mp hlt⟩
    · rintro ⟨hrx, hx1⟩
      exact ⟨⟨hr0.trans_lt hrx, hx1⟩, fun h ↦ hrx.not_ge h.2.le⟩
  rw [setIntegral_congr_set hcomp_ae, setIntegral_congr_set hcomp_ae,
    integral_Ioo_id r 1 hr1, integral_Ioo_sq r 1 hr1]
  nlinarith [sq_nonneg r]

/-! ### Section 3: Unit-triangle convex-subset integral inequalities -/

private lemma raySlice_downward {S : Set (ℝ × ℝ)} (hSconv : Convex ℝ S) (h0 : (0, 0) ∈ S)
    (t : ℝ) :
    ∀ ρ ρ', 0 < ρ → ρ ≤ ρ' → ρ' ∈ {ρ ∈ Ioo (0 : ℝ) 1 | rayPolarMap (ρ, t) ∈ S} →
      ρ ∈ {ρ ∈ Ioo (0 : ℝ) 1 | rayPolarMap (ρ, t) ∈ S} := by
  rintro ρ ρ' hρ0 hρρ' ⟨hρ'mem, hS'⟩
  refine ⟨⟨hρ0, hρρ'.trans_lt hρ'mem.2⟩, ?_⟩
  have hc0 : 0 ≤ ρ / ρ' := div_nonneg hρ0.le hρ'mem.1.le
  have hc1 : 0 ≤ 1 - ρ / ρ' := sub_nonneg.mpr ((div_le_one hρ'mem.1).mpr hρρ')
  have hcomb := hSconv h0 hS' hc1 hc0 (sub_add_cancel _ _)
  have hpt : (1 - ρ / ρ') • ((0 : ℝ), (0 : ℝ)) + (ρ / ρ') • rayPolarMap (ρ', t) =
      rayPolarMap (ρ, t) := by
    ext <;> simp [rayPolarMap_apply] <;> field_simp [hρ'mem.1.ne']
  rwa [hpt] at hcomb

private lemma integrableOn_rayPolar_slice {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g unitClosedTriangle) :
    Integrable (fun w : ℝ × ℝ ↦
      @ite _ (rayPolarMap w ∈ S) (Classical.propDecidable _) (w.1 * g (rayPolarMap w)) 0)
      (((volume : Measure ℝ).restrict (Ioo 0 1)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 1))) := by
  classical
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let F : ℝ × ℝ → ℝ := fun w ↦
    @ite _ (rayPolarMap w ∈ S) (Classical.propDecidable _) (w.1 * g (rayPolarMap w)) 0
  have hF_ind : F = (rayPolarMap ⁻¹' S).indicator (fun w ↦ w.1 * g (rayPolarMap w)) := by
    funext w
    simp only [F, Set.indicator_apply, Set.mem_preimage]
  have hUm : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hcont_ray : Continuous rayPolarMap := by
    unfold rayPolarMap
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_unitClosedTriangle.exists_bound_of_continuousOn hg
  have hF_meas : AEStronglyMeasurable F (volume.restrict U) := by
    have hmaps : MapsTo rayPolarMap U unitClosedTriangle := fun w hw ↦
      unitOpenTriangle_subset_unitClosedTriangle (rayPolarMap_image ▸ mem_image_of_mem _ hw)
    have hcg : ContinuousOn (fun w ↦ w.1 * g (rayPolarMap w)) U :=
      continuous_fst.continuousOn.mul (hg.comp hcont_ray.continuousOn hmaps)
    have hmeas_base : AEStronglyMeasurable (fun w ↦ w.1 * g (rayPolarMap w))
        (volume.restrict U) := hcg.aestronglyMeasurable hUm
    have hpre : MeasurableSet (rayPolarMap ⁻¹' S) := hSm.preimage hcont_ray.measurable
    rw [hF_ind]
    exact hmeas_base.indicator hpre
  have hU_lt : volume U < ∞ := by
    refine lt_of_le_of_lt (measure_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hU_lt⟩
  have h_on : IntegrableOn F U volume := by
    refine Integrable.of_bound hF_meas (max C 0) ?_
    filter_upwards [ae_restrict_mem hUm] with w hw
    dsimp only [F]
    split_ifs with hwS
    · have hmem_tri : rayPolarMap w ∈ unitClosedTriangle :=
        unitOpenTriangle_subset_unitClosedTriangle (rayPolarMap_image ▸ mem_image_of_mem _ hw)
      have h1 : |w.1| ≤ 1 := by
        rw [abs_of_pos hw.1.1]
        exact hw.1.2.le
      have h2 : |g (rayPolarMap w)| ≤ max C 0 :=
        (hC (rayPolarMap w) hmem_tri).trans (le_max_left C 0)
      rw [Real.norm_eq_abs, abs_mul]
      simpa [one_mul] using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    · simp
  have h_meas_eq : (volume : Measure (ℝ × ℝ)).restrict U =
      ((volume : Measure ℝ).restrict (Ioo 0 1)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 1)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rwa [← h_meas_eq]

private lemma integrableOn_rayPolar_slice_prod {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g unitClosedTriangle) :
    IntegrableOn (fun t ↦ ∫ ρ in Ioo (0 : ℝ) 1,
      @ite _ (rayPolarMap (ρ, t) ∈ S) (Classical.propDecidable _)
        (ρ * g (rayPolarMap (ρ, t))) 0) (Ioo 0 1) volume :=
  (integrableOn_rayPolar_slice hSm hg).integral_prod_right

private lemma integrableOn_rayPolar_volume {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) :
    IntegrableOn (fun t ↦ ∫ ρ in Ioo (0 : ℝ) 1,
      @ite _ (rayPolarMap (ρ, t) ∈ S) (Classical.propDecidable _) ρ 0) (Ioo 0 1) volume := by
  have h := integrableOn_rayPolar_slice_prod hSm (g := fun _ ↦ (1 : ℝ)) continuousOn_const
  simpa only [mul_one] using h

private lemma integral_unitTriangle_volume_eq_rayPolar {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hS : S ⊆ unitClosedTriangle) :
    volume.real S =
      ∫ t in Ioo (0 : ℝ) 1, ∫ ρ in Ioo (0 : ℝ) 1,
        @ite _ (rayPolarMap (ρ, t) ∈ S) (Classical.propDecidable _) ρ 0 := by
  have h1 : volume.real S = ∫ _s in S, (1 : ℝ) := by
    simp [Measure.real]
  rw [h1, integral_unitTriangle_eq_rayPolar hSm hS continuousOn_const]
  simp

private lemma setIntegral_Ioo_ite_eq {T : Set ℝ} (hTm : MeasurableSet T)
    (hT : T ⊆ Ioo (0 : ℝ) 1) (P : ℝ → Prop)
    (hP : ∀ ρ ∈ Ioo (0 : ℝ) 1, P ρ ↔ ρ ∈ T) (f : ℝ → ℝ) :
    (∫ ρ in Ioo (0 : ℝ) 1, @ite _ (P ρ) (Classical.propDecidable _) (f ρ) 0) =
      ∫ ρ in T, f ρ := by
  classical
  have h_rew : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      (@ite _ (P ρ) (Classical.propDecidable _) (f ρ) 0) = T.indicator f ρ := by
    intro ρ hρ
    rw [Set.indicator_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hP ρ hρ).mp h1) h2
    · exact absurd ((hP ρ hρ).mpr h2) h1
    · rfl
  rw [setIntegral_congr_fun measurableSet_Ioo h_rew, setIntegral_indicator hTm,
    inter_eq_self_of_subset_right hT]

/-- Linear coordinate integral upper bound for a measurable convex subset `S ⊆ unitClosedTriangle`
containing `(0, 0)`: `∫ s in S, (s.1 * yA + s.2 * yB) ≤ (2 / 3) * max yA yB * volume.real S`. -/
theorem unitTriangle_subset_linear_le {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S)
    (hS : S ⊆ unitClosedTriangle) (hSconv : Convex ℝ S) (h0 : (0, 0) ∈ S)
    {yA yB : ℝ} (hyA : 0 ≤ yA) (hyB : 0 ≤ yB) :
    ∫ s in S, (s.1 * yA + s.2 * yB) ≤ (2 / 3 : ℝ) * max yA yB * volume.real S := by
  let g : ℝ × ℝ → ℝ := fun s ↦ s.1 * yA + s.2 * yB
  have hg : ContinuousOn g unitClosedTriangle :=
    ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).continuousOn
  rw [integral_unitTriangle_eq_rayPolar hSm hS hg,
    integral_unitTriangle_volume_eq_rayPolar hSm hS, ← integral_const_mul]
  have h_int_g := integrableOn_rayPolar_slice_prod hSm hg
  have h_int_v := (integrableOn_rayPolar_volume hSm).const_mul ((2 / 3 : ℝ) * max yA yB)
  refine setIntegral_mono_on h_int_g h_int_v measurableSet_Ioo fun t ht ↦ ?_
  let I : Set ℝ := {ρ ∈ Ioo (0 : ℝ) 1 | rayPolarMap (ρ, t) ∈ S}
  have hcont_t : Continuous (fun ρ : ℝ ↦ rayPolarMap (ρ, t)) := by
    unfold rayPolarMap
    fun_prop
  have hIm : MeasurableSet I := measurableSet_Ioo.inter (hSm.preimage hcont_t.measurable)
  have hIsub : I ⊆ Ioo (0 : ℝ) 1 := fun _ h ↦ h.1
  let w : ℝ := (1 - t) * yA + t * yB
  have hw0 : 0 ≤ w := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) hyA)
    (mul_nonneg ht.1.le hyB)
  have hw_le : w ≤ max yA yB := by
    have h1 : (1 - t) * yA ≤ (1 - t) * max yA yB :=
      mul_le_mul_of_nonneg_left (le_max_left yA yB) (sub_nonneg.mpr ht.2.le)
    have h2 : t * yB ≤ t * max yA yB :=
      mul_le_mul_of_nonneg_left (le_max_right yA yB) ht.1.le
    linarith
  have hI_iff : ∀ ρ ∈ Ioo (0 : ℝ) 1, (rayPolarMap (ρ, t) ∈ S ↔ ρ ∈ I) := fun ρ hρ ↦
    ⟨fun h ↦ ⟨hρ, h⟩, fun h ↦ h.2⟩
  have h_lhs : (∫ ρ in Ioo (0 : ℝ) 1,
      @ite _ (rayPolarMap (ρ, t) ∈ S) (Classical.propDecidable _)
        (ρ * g (rayPolarMap (ρ, t))) 0) = w * ∫ ρ in I, ρ ^ 2 := by
    rw [setIntegral_Ioo_ite_eq hIm hIsub _ hI_iff]
    have hcongr : ∀ ρ ∈ I, ρ * g (rayPolarMap (ρ, t)) = ρ ^ 2 * w := fun ρ _ ↦ by
      simp only [g, rayPolarMap_apply, w]
      ring
    rw [setIntegral_congr_fun hIm hcongr, integral_mul_const, mul_comm]
  have h_rhs : (∫ ρ in Ioo (0 : ℝ) 1,
      @ite _ (rayPolarMap (ρ, t) ∈ S) (Classical.propDecidable _) ρ 0) = ∫ ρ in I, ρ :=
    setIntegral_Ioo_ite_eq hIm hIsub _ hI_iff (fun ρ ↦ ρ)
  rw [h_lhs, h_rhs]
  have hI_nonneg : 0 ≤ ∫ ρ in I, ρ :=
    setIntegral_nonneg hIm fun ρ hρ ↦ hρ.1.1.le
  have h1d := oneDim_ray_subset_le hIsub (raySlice_downward hSconv h0 t)
  calc w * ∫ ρ in I, ρ ^ 2
      ≤ w * ((2 / 3 : ℝ) * ∫ ρ in I, ρ) := mul_le_mul_of_nonneg_left h1d hw0
    _ ≤ max yA yB * ((2 / 3 : ℝ) * ∫ ρ in I, ρ) :=
        mul_le_mul_of_nonneg_right hw_le (mul_nonneg (by norm_num) hI_nonneg)
    _ = ((2 / 3 : ℝ) * max yA yB) * ∫ ρ in I, ρ := by ring

/-- Linear coordinate integral lower bound on `unitClosedTriangle \ S` for a measurable convex
set `S : Set (ℝ × ℝ)` containing `(0, 0)`:
`(2 / 3) * min yA yB * volume.real (unitClosedTriangle \ S) ≤
∫ s in unitClosedTriangle \ S, (s.1 * yA + s.2 * yB)`. -/
theorem unitTriangle_sdiff_linear_ge {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S)
    (hSconv : Convex ℝ S) (h0 : (0, 0) ∈ S)
    {yA yB : ℝ} (hyA : 0 ≤ yA) (hyB : 0 ≤ yB) :
    (2 / 3 : ℝ) * min yA yB * volume.real (unitClosedTriangle \ S) ≤
      ∫ s in (unitClosedTriangle \ S), (s.1 * yA + s.2 * yB) := by
  let S' : Set (ℝ × ℝ) := unitClosedTriangle \ S
  have hS'm : MeasurableSet S' := measurableSet_unitClosedTriangle.diff hSm
  have hS'sub : S' ⊆ unitClosedTriangle := Set.sdiff_subset
  let g : ℝ × ℝ → ℝ := fun s ↦ s.1 * yA + s.2 * yB
  have hg : ContinuousOn g unitClosedTriangle :=
    ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).continuousOn
  rw [integral_unitTriangle_eq_rayPolar hS'm hS'sub hg,
    integral_unitTriangle_volume_eq_rayPolar hS'm hS'sub, ← integral_const_mul]
  have h_int_v := (integrableOn_rayPolar_volume hS'm).const_mul ((2 / 3 : ℝ) * min yA yB)
  have h_int_g := integrableOn_rayPolar_slice_prod hS'm hg
  refine setIntegral_mono_on h_int_v h_int_g measurableSet_Ioo fun t ht ↦ ?_
  let I : Set ℝ := {ρ ∈ Ioo (0 : ℝ) 1 | rayPolarMap (ρ, t) ∈ S}
  let J : Set ℝ := Ioo (0 : ℝ) 1 \ I
  have hcont_t : Continuous (fun ρ : ℝ ↦ rayPolarMap (ρ, t)) := by
    unfold rayPolarMap
    fun_prop
  have hIm : MeasurableSet I := measurableSet_Ioo.inter (hSm.preimage hcont_t.measurable)
  have hJm : MeasurableSet J := measurableSet_Ioo.diff hIm
  have hIsub : I ⊆ Ioo (0 : ℝ) 1 := fun _ h ↦ h.1
  have hJsub : J ⊆ Ioo (0 : ℝ) 1 := Set.sdiff_subset
  have hJ_iff : ∀ ρ ∈ Ioo (0 : ℝ) 1, (rayPolarMap (ρ, t) ∈ S' ↔ ρ ∈ J) := by
    intro ρ hρ
    have htri : rayPolarMap (ρ, t) ∈ unitClosedTriangle :=
      unitOpenTriangle_subset_unitClosedTriangle
        (rayPolarMap_image ▸ mem_image_of_mem _ ⟨hρ, ht⟩)
    simp only [S', J, I, Set.mem_sdiff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨hρ, fun h' ↦ h.2 h'.2⟩, fun h ↦ ⟨htri, fun hS' ↦ h.2 ⟨hρ, hS'⟩⟩⟩
  let w : ℝ := (1 - t) * yA + t * yB
  have hw0 : 0 ≤ w := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) hyA)
    (mul_nonneg ht.1.le hyB)
  have hw_ge : min yA yB ≤ w := by
    have h1 : (1 - t) * min yA yB ≤ (1 - t) * yA :=
      mul_le_mul_of_nonneg_left (min_le_left yA yB) (sub_nonneg.mpr ht.2.le)
    have h2 : t * min yA yB ≤ t * yB :=
      mul_le_mul_of_nonneg_left (min_le_right yA yB) ht.1.le
    linarith
  have h_lhs : (∫ ρ in Ioo (0 : ℝ) 1,
      @ite _ (rayPolarMap (ρ, t) ∈ S') (Classical.propDecidable _) ρ 0) = ∫ ρ in J, ρ :=
    setIntegral_Ioo_ite_eq hJm hJsub _ hJ_iff (fun ρ ↦ ρ)
  have h_rhs : (∫ ρ in Ioo (0 : ℝ) 1,
      @ite _ (rayPolarMap (ρ, t) ∈ S') (Classical.propDecidable _)
        (ρ * g (rayPolarMap (ρ, t))) 0) = w * ∫ ρ in J, ρ ^ 2 := by
    rw [setIntegral_Ioo_ite_eq hJm hJsub _ hJ_iff]
    have hcongr : ∀ ρ ∈ J, ρ * g (rayPolarMap (ρ, t)) = ρ ^ 2 * w := fun ρ _ ↦ by
      simp only [g, rayPolarMap_apply, w]
      ring
    rw [setIntegral_congr_fun hJm hcongr, integral_mul_const, mul_comm]
  rw [h_lhs, h_rhs]
  have hJ_nonneg : 0 ≤ ∫ ρ in J, ρ :=
    setIntegral_nonneg hJm fun ρ hρ ↦ hρ.1.1.le
  have h1d := oneDim_ray_sdiff_ge hIsub (raySlice_downward hSconv h0 t)
  calc ((2 / 3 : ℝ) * min yA yB) * ∫ ρ in J, ρ
      = min yA yB * ((2 / 3 : ℝ) * ∫ ρ in J, ρ) := by ring
    _ ≤ w * ((2 / 3 : ℝ) * ∫ ρ in J, ρ) :=
        mul_le_mul_of_nonneg_right hw_ge (mul_nonneg (by norm_num) hJ_nonneg)
    _ ≤ w * ∫ ρ in J, ρ ^ 2 := mul_le_mul_of_nonneg_left h1d hw0

/-! ### Section 4: Transport to arbitrary planar triangles -/

/-- Affine equivalence `(ℝ × ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)` sending
`(s₁, s₂) ↦ v + s₁ • (a - v) + s₂ • (b - v)` for affinely independent vertices `v, a, b`. -/
def triangleRayAffineEquiv {v a b : EuclideanSpace ℝ (Fin 2)}
    (h_ind : AffineIndependent ℝ ![v, a, b]) :
    (ℝ × ℝ) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  have hli : LinearIndependent ℝ ![a - v, b - v] := by
    have hli0 := (affineIndependent_iff_linearIndependent_vsub ℝ ![v, a, b] 0).mp h_ind
    let e : Fin 2 ≃ {i : Fin 3 // i ≠ 0} :=
      { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
        invFun := fun i ↦ ⟨i.1.pred i.2, by
          have := i.1.isLt
          have h0 : (i.1 : ℕ) ≠ 0 := Fin.val_ne_of_ne i.2
          omega⟩
        left_inv := fun i ↦ by ext; simp
        right_inv := fun ⟨i, hi⟩ ↦ by
          ext
          have hi0 : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne hi
          simp
          omega }
    have hli' : LinearIndependent ℝ (fun i : Fin 2 ↦ ![v, a, b] (e i).1 -ᵥ ![v, a, b] 0) :=
      hli0.comp e e.injective
    have h_eq : (fun i : Fin 2 ↦ ![v, a, b] (e i).1 -ᵥ ![v, a, b] 0) = ![a - v, b - v] := by
      ext i j
      fin_cases i <;> simp [e, vsub_eq_sub]
    rwa [← h_eq]
  let bTri : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let L : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans bTri.equivFun.symm
  (L.toAffineEquiv).trans (AffineEquiv.vaddConst ℝ v)

@[simp, grind =]
theorem triangleRayAffineEquiv_apply {v a b : EuclideanSpace ℝ (Fin 2)}
    (h_ind : AffineIndependent ℝ ![v, a, b]) (s : ℝ × ℝ) :
    triangleRayAffineEquiv h_ind s = v + s.1 • (a - v) + s.2 • (b - v) := by
  dsimp only [triangleRayAffineEquiv]
  simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
    AffineEquiv.vaddConst_apply, vadd_eq_add, LinearEquiv.trans_apply,
    Module.Basis.equivFun_symm_apply]
  rw [Fin.sum_univ_two]
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank, LinearEquiv.finTwoArrow_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  abel

private lemma unitClosedTriangle_eq_convexHull :
    unitClosedTriangle = convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
  let T₀ : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
  apply Subset.antisymm
  · rintro ⟨s₁, s₂⟩ ⟨hs₁, hs₂, hs12⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ T₀ := subset_convexHull ℝ T₀ (by simp [T₀])
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ T₀ := subset_convexHull ℝ T₀ (by simp [T₀])
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ convexHull ℝ T₀ := subset_convexHull ℝ T₀ (by simp [T₀])
    by_cases hsum : s₁ + s₂ = 0
    · have h1 : s₁ = 0 := by linarith
      have h2 : s₂ = 0 := by linarith
      simpa [h1, h2] using h00
    · have hpos : 0 < s₁ + s₂ := lt_of_le_of_ne (add_nonneg hs₁ hs₂) (Ne.symm hsum)
      let q : ℝ × ℝ := (s₁ / (s₁ + s₂)) • (1, 0) + (s₂ / (s₁ + s₂)) • (0, 1)
      have hq : q ∈ convexHull ℝ T₀ :=
        (convex_convexHull ℝ T₀) h10 h01 (div_nonneg hs₁ hpos.le) (div_nonneg hs₂ hpos.le)
          (by field_simp [hpos.ne'])
      have hp : (s₁, s₂) = (1 - (s₁ + s₂)) • (0, 0) + (s₁ + s₂) • q := by
        ext <;> simp [q] <;> field_simp [hpos.ne']
      rw [hp]
      exact (convex_convexHull ℝ T₀) h00 hq (sub_nonneg.mpr hs12) hpos.le (sub_add_cancel _ _)
  · refine convexHull_min ?_ ?_
    · rintro p (rfl | rfl | rfl) <;> simp [mem_unitClosedTriangle]
    · rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy a b ha hb hab
      refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
        add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      nlinarith [hx.2.2, hy.2.2]

/-- `triangleRayAffineEquiv h_ind` maps `unitClosedTriangle` onto `convexHull ℝ {v, a, b}`. -/
theorem triangleRayAffineEquiv_image_unitClosedTriangle {v a b : EuclideanSpace ℝ (Fin 2)}
    (h_ind : AffineIndependent ℝ ![v, a, b]) :
    triangleRayAffineEquiv h_ind '' unitClosedTriangle = convexHull ℝ {v, a, b} := by
  rw [unitClosedTriangle_eq_convexHull, ← AffineEquiv.coe_toAffineMap,
    AffineMap.image_convexHull]
  congr 1
  ext x
  simp only [mem_image, mem_insert_iff, mem_singleton_iff,
    AffineEquiv.coe_toAffineMap, triangleRayAffineEquiv_apply]
  constructor
  · rintro ⟨p, rfl | rfl | rfl, rfl⟩
    · left; simp
    · right; left; simp
    · right; right; simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0, 0), Or.inl rfl, by simp⟩
    · exact ⟨(1, 0), Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨(0, 1), Or.inr (Or.inr rfl), by simp⟩

private noncomputable def euclidFinTwoToProd :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (ℝ × ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)

private noncomputable def euclidFinTwoToProdMeas :
    EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma euclidFinTwoToProdMeas_coe :
    (euclidFinTwoToProdMeas : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) = euclidFinTwoToProd := by
  funext x
  rfl

private lemma euclidFinTwoToProdMeas_symm_coe :
    (euclidFinTwoToProdMeas.symm : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      euclidFinTwoToProd.symm := by
  funext p
  ext i
  fin_cases i <;> rfl

private lemma measurePreserving_euclidFinTwoToProdMeas :
    MeasurePreserving euclidFinTwoToProdMeas volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _) volume volume :=
    volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

private lemma exists_pos_volume_eq_map_triangleRayAffineEquiv
    {v a b : EuclideanSpace ℝ (Fin 2)} (h_ind : AffineIndependent ℝ ![v, a, b]) :
    ∃ c : ℝ, 0 < c ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
        ENNReal.ofReal c • Measure.map (triangleRayAffineEquiv h_ind) volume := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let Φ := triangleRayAffineEquiv h_ind
  let M : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := Φ.linear.trans euclidFinTwoToProd
  have hdet_ne : LinearMap.det (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≠ 0 :=
    (LinearEquiv.isUnit_det' M).ne_zero
  let c : ℝ := |LinearMap.det (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))|
  have hc_pos : 0 < c := abs_pos.mpr hdet_ne
  refine ⟨c, hc_pos, ?_⟩
  have hL : ∀ s : ℝ × ℝ, Φ.linear s = s.1 • (a - v) + s.2 • (b - v) := fun s ↦ by
    have hvadd := Φ.map_vadd (0 : ℝ × ℝ) s
    have h0 : Φ 0 = v := by simp [Φ]
    simp only [vadd_eq_add, add_zero] at hvadd
    rw [triangleRayAffineEquiv_apply, h0, add_assoc, add_comm (Φ.linear s) v] at hvadd
    exact (add_left_cancel hvadd).symm
  have hΦ_comp : (Φ : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) =
      (fun x ↦ v + x) ∘ euclidFinTwoToProdMeas.symm ∘ (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
    funext s
    simp only [Function.comp_apply, euclidFinTwoToProdMeas_symm_coe, LinearEquiv.coe_coe, M,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hL s, triangleRayAffineEquiv_apply, Φ]
    abel
  have hmap_M : Measure.map (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal |(LinearMap.det (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
  have h_euclid_symm : Measure.map euclidFinTwoToProdMeas.symm volume = volume :=
    measurePreserving_euclidFinTwoToProdMeas.symm.map_eq
  have h_vadd : Measure.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ v + x) volume = volume := by
    simpa [vadd_eq_add] using
      (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2))) v).map_eq
  have hmap_Φ : Measure.map (Φ : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) volume =
      ENNReal.ofReal c⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    have hm1 : Measurable (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :=
      (M : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).continuous_of_finiteDimensional.measurable
    have hm2 : Measurable (euclidFinTwoToProdMeas.symm :
        ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) :=
      euclidFinTwoToProdMeas.symm.measurable
    have hm3 : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ v + x) :=
      (continuous_const_add v).measurable
    rw [hΦ_comp, ← Measure.map_map hm3 (hm2.comp hm1),
      ← Measure.map_map hm2 hm1, hmap_M, Measure.map_smul _ hm2.aemeasurable,
      h_euclid_symm, Measure.map_smul _ hm3.aemeasurable, h_vadd]
    simp [c, abs_inv]
  rw [hmap_Φ, smul_smul, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
    ENNReal.ofReal_one, one_smul]

private lemma triangleRayAffineEquiv_continuous {v a b : EuclideanSpace ℝ (Fin 2)}
    (h_ind : AffineIndependent ℝ ![v, a, b]) :
    Continuous (triangleRayAffineEquiv h_ind) := by
  have h_eq : (triangleRayAffineEquiv h_ind : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) =
      fun s ↦ v + s.1 • (a - v) + s.2 • (b - v) := by
    funext s
    exact triangleRayAffineEquiv_apply h_ind s
  rw [h_eq]
  fun_prop

private noncomputable def triangleRayAffineEquivMeas {v a b : EuclideanSpace ℝ (Fin 2)}
    (h_ind : AffineIndependent ℝ ![v, a, b]) :
    (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  let Φ := triangleRayAffineEquiv h_ind
  let h_cont_inv : Continuous Φ.symm :=
    Φ.symm.toAffineMap.continuous_of_finiteDimensional
  let H : (ℝ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := Φ.toEquiv
      continuous_toFun := triangleRayAffineEquiv_continuous h_ind
      continuous_invFun := h_cont_inv }
  H.toMeasurableEquiv

/-- Second-coordinate integral upper bound for a measurable convex subset `K` of a planar
triangle `convexHull ℝ {v, a, b}` with `v ∈ K`, `v 1 = 0`, `0 ≤ a 1`, and `0 ≤ b 1`:
`∫ x in K, x 1 ≤ (2 / 3) * max (a 1) (b 1) * volume.real K`. -/
theorem triangle_subset_secondCoord_le {v a b : EuclideanSpace ℝ (Fin 2)}
    (h_ind : AffineIndependent ℝ ![v, a, b]) (hv1 : v 1 = 0)
    (ha1 : 0 ≤ a 1) (hb1 : 0 ≤ b 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKm : MeasurableSet K) (hKconv : Convex ℝ K)
    (hKsub : K ⊆ convexHull ℝ {v, a, b}) (hvK : v ∈ K) :
    ∫ x in K, x 1 ≤ (2 / 3 : ℝ) * max (a 1) (b 1) * volume.real K := by
  let Φ := triangleRayAffineEquiv h_ind
  let Φm := triangleRayAffineEquivMeas h_ind
  have hΦm_coe : (Φm : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) = Φ := rfl
  let S : Set (ℝ × ℝ) := Φ ⁻¹' K
  have hSm : MeasurableSet S := hKm.preimage (triangleRayAffineEquiv_continuous h_ind).measurable
  have hSsub : S ⊆ unitClosedTriangle := by
    intro s hs
    have hx : Φ s ∈ convexHull ℝ {v, a, b} := hKsub hs
    rw [← triangleRayAffineEquiv_image_unitClosedTriangle h_ind] at hx
    obtain ⟨s', hs', hEq⟩ := hx
    exact (Φ.injective hEq) ▸ hs'
  have hSconv : Convex ℝ S := hKconv.affine_preimage Φ.toAffineMap
  have h0S : (0, 0) ∈ S := by
    change Φ (0, 0) ∈ K
    simpa [Φ] using hvK
  obtain ⟨c, hc_pos, hvol⟩ := exists_pos_volume_eq_map_triangleRayAffineEquiv h_ind
  have h_volK : volume.real K = c * volume.real S := by
    rw [Measure.real, hvol, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_pos.le, Measure.map_apply
      (triangleRayAffineEquiv_continuous h_ind).measurable hKm]
    rfl
  have h_intK : ∫ x in K, x 1 = c * ∫ s in S, (s.1 * a 1 + s.2 * b 1) := by
    conv_lhs => rw [hvol]
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le,
      smul_eq_mul, ← hΦm_coe, setIntegral_map_equiv]
    congr 1
    refine setIntegral_congr_fun hSm fun s _ ↦ ?_
    simp [Φm, Φ, hΦm_coe, hv1]
  have h_unit := unitTriangle_subset_linear_le hSm hSsub hSconv h0S ha1 hb1
  rw [h_intK, h_volK]
  calc c * ∫ s in S, (s.1 * a 1 + s.2 * b 1)
      ≤ c * ((2 / 3 : ℝ) * max (a 1) (b 1) * volume.real S) :=
        mul_le_mul_of_nonneg_left h_unit hc_pos.le
    _ = (2 / 3 : ℝ) * max (a 1) (b 1) * (c * volume.real S) := by ring

/-- Second-coordinate integral lower bound on the complement `convexHull ℝ {v, a, b} \ K` for a
measurable convex set `K` in `EuclideanSpace ℝ (Fin 2)` with `v ∈ K`, `v 1 = 0`, `0 ≤ a 1`, and
`0 ≤ b 1`:
`(2 / 3) * min (a 1) (b 1) * volume.real (convexHull ℝ {v, a, b} \ K) ≤
∫ x in convexHull ℝ {v, a, b} \ K, x 1`. -/
theorem triangle_sdiff_secondCoord_ge {v a b : EuclideanSpace ℝ (Fin 2)}
    (h_ind : AffineIndependent ℝ ![v, a, b]) (hv1 : v 1 = 0)
    (ha1 : 0 ≤ a 1) (hb1 : 0 ≤ b 1)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hKm : MeasurableSet K) (hKconv : Convex ℝ K)
    (hvK : v ∈ K) :
    (2 / 3 : ℝ) * min (a 1) (b 1) * volume.real (convexHull ℝ {v, a, b} \ K) ≤
      ∫ x in (convexHull ℝ {v, a, b} \ K), x 1 := by
  let Φ := triangleRayAffineEquiv h_ind
  let Φm := triangleRayAffineEquivMeas h_ind
  have hΦm_coe : (Φm : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) = Φ := rfl
  let S : Set (ℝ × ℝ) := Φ ⁻¹' K
  have hSm : MeasurableSet S := hKm.preimage (triangleRayAffineEquiv_continuous h_ind).measurable
  have hSconv : Convex ℝ S := hKconv.affine_preimage Φ.toAffineMap
  have h0S : (0, 0) ∈ S := by
    change Φ (0, 0) ∈ K
    simpa [Φ] using hvK
  have h_pre_sdiff : Φ ⁻¹' (convexHull ℝ {v, a, b} \ K) = unitClosedTriangle \ S := by
    rw [← triangleRayAffineEquiv_image_unitClosedTriangle h_ind, Set.preimage_sdiff,
      Set.preimage_image_eq _ Φ.injective]
  have h_sdiff_m : MeasurableSet (convexHull ℝ {v, a, b} \ K) := by
    have htri_comp : IsCompact (convexHull ℝ {v, a, b}) := by
      rw [← triangleRayAffineEquiv_image_unitClosedTriangle h_ind]
      exact isCompact_unitClosedTriangle.image (triangleRayAffineEquiv_continuous h_ind)
    exact htri_comp.isClosed.measurableSet.diff hKm
  obtain ⟨c, hc_pos, hvol⟩ := exists_pos_volume_eq_map_triangleRayAffineEquiv h_ind
  have h_vol_sdiff : volume.real (convexHull ℝ {v, a, b} \ K) =
      c * volume.real (unitClosedTriangle \ S) := by
    rw [Measure.real, hvol, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc_pos.le, Measure.map_apply
      (triangleRayAffineEquiv_continuous h_ind).measurable h_sdiff_m, h_pre_sdiff]
    rfl
  have h_int_sdiff : ∫ x in (convexHull ℝ {v, a, b} \ K), x 1 =
      c * ∫ s in (unitClosedTriangle \ S), (s.1 * a 1 + s.2 * b 1) := by
    conv_lhs => rw [hvol]
    rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le,
      smul_eq_mul, ← hΦm_coe, setIntegral_map_equiv, hΦm_coe, h_pre_sdiff]
    congr 1
    refine setIntegral_congr_fun (measurableSet_unitClosedTriangle.diff hSm) fun s _ ↦ ?_
    simp [Φ, hv1]
  have h_unit := unitTriangle_sdiff_linear_ge hSm hSconv h0S ha1 hb1
  rw [h_int_sdiff, h_vol_sdiff]
  calc (2 / 3 : ℝ) * min (a 1) (b 1) * (c * volume.real (unitClosedTriangle \ S))
      = c * ((2 / 3 : ℝ) * min (a 1) (b 1) * volume.real (unitClosedTriangle \ S)) := by ring
    _ ≤ c * ∫ s in (unitClosedTriangle \ S), (s.1 * a 1 + s.2 * b 1) :=
        mul_le_mul_of_nonneg_left h_unit hc_pos.le

end Papers.arxiv_2202_01815
