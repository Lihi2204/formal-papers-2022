module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daher Mohammad, "Caracterisation d'une
   norme Frechet differentiable pour les Banach duaux complexes", arXiv:2209.02773 (v1),
   https://arxiv.org/abs/2209.02773v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Batteries.Tactic.Lint.Misc
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Characterization of Fréchet Differentiable Norms on Complex Dual Banach Spaces

This module formalizes the first part of Daher Mohammad's preprint `arXiv:2209.02773v1` under
standard Lean axioms, establishing the equivalence between Fréchet differentiability of the dual
norm on `StrongDual 𝕜 X`, uniform smoothness of dual slices of `StrongDual 𝕜 X` in its bidual, and
the primal sequential unit-sphere property on `X` over `ℝ` or `ℂ` (`[RCLike 𝕜]`).

## Main declarations

- `Papers.arxiv_2209_02773.IsFrechetDifferentiableNorm`: symmetric second-difference-quotient
  characterization of a Fréchet differentiable norm away from the origin, with unit-sphere
  reduction `isFrechetDifferentiableNorm_iff_sphere`, linear-isometric invariance
  `isFrechetDifferentiableNorm_iff`, equivalence `isFrechetDifferentiableNorm_iff_differentiableAt`
  with Mathlib's `DifferentiableAt ℝ (fun y ↦ ‖y‖) x`, and uniform-smoothness implication
  `IsUniformlySmooth.isFrechetDifferentiableNorm`.
- `Papers.arxiv_2209_02773.IsUniformlySmoothDualSlice`: uniform smoothness via shrinking dual
  slices `{g ∈ B_{X*} : ⟨x, g⟩ > 1 - δ}` around a unique unit support functional `x* ∈ S_{X*}`,
  together with complex-order (`isUniformlySmoothDualSlice_complex_iff`), real
  (`isUniformlySmoothDualSlice_real_iff`), existence (`isUniformlySmoothDualSlice_iff_exists`), and
  real-part (`isUniformlySmoothDualSlice_iff_re`) reformulations.
- `Papers.arxiv_2209_02773.SatisfiesPrimalSphereSeqProp`,
  `Papers.arxiv_2209_02773.SatisfiesDualSphereSeqProp`: primal and dual sequential unit-sphere
  convergence properties.
- `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_strongDual_iff`: `StrongDual 𝕜 X` has
  uniformly smooth dual slices in its bidual if and only if `X` satisfies the primal sequential
  unit-sphere property (proved via polar rotation in the bidual and Goldstine weak-star density).
- `Papers.arxiv_2209_02773.isFrechetDifferentiableNorm_iff_isUniformlySmoothDualSlice`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_iff_satisfiesDualSphereSeqProp`,
  `Papers.arxiv_2209_02773.isFrechetDifferentiableNorm_iff_satisfiesDualSphereSeqProp`:
  Šmulian's equivalence between Fréchet differentiability of the norm, uniform smoothness of dual
  slices, and the dual sequential unit-sphere property over `RCLike` scalars.
- `Papers.arxiv_2209_02773.frechet_strongDual_tfae`,
  `Papers.arxiv_2209_02773.frechet_strongDual_complex_tfae`: three-way equivalence for
  `StrongDual 𝕜 X` and its complex Banach specialization.
- `Papers.arxiv_2209_02773.completeSpace_lp_three_count`,
  `Papers.arxiv_2209_02773.not_finiteDimensional_lp_three_count`,
  `Papers.arxiv_2209_02773.not_parallelogram_lp_three_count`,
  `Papers.arxiv_2209_02773.uniformConvexSpace_lp_three_count`,
  `Papers.arxiv_2209_02773.isUniformlySmooth_strongDual_lp_three_count`,
  `Papers.arxiv_2209_02773.isFrechetDifferentiableNorm_strongDual_lp_three_count`,
  `Papers.arxiv_2209_02773.not_satisfiesPrimalSphereSeqProp_piLp_one_fin_two`,
  `Papers.arxiv_2209_02773.not_isFrechetDifferentiableNorm_strongDual_piLp_one_fin_two`:
  infinite-dimensional non-Hilbert positive witness `Lp ℂ 3 Measure.count` and two-dimensional
  `ℓ¹_2(ℂ)` sharpness counterexample.

## Source correspondence

- Source file: `main.tex` (`arXiv:2209.02773v1`, lines 109–325).
- `\label{tz}`: `Papers.arxiv_2209_02773.IsFrechetDifferentiableNorm`,
  `Papers.arxiv_2209_02773.isFrechetDifferentiableNorm_def`,
  `Papers.arxiv_2209_02773.isFrechetDifferentiableNorm_iff_sphere`,
  `Papers.arxiv_2209_02773.isFrechetDifferentiableNorm_iff`,
  `Papers.arxiv_2209_02773.isFrechetDifferentiableNorm_iff_differentiableAt`,
  `Papers.arxiv_2209_02773.IsUniformlySmooth.isFrechetDifferentiableNorm`.
- `\label{UL}`: `Papers.arxiv_2209_02773.IsUniformlySmoothDualSlice`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_def`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_complex_iff`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_real_iff`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_iff_exists`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_iff_re`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_iff_existsUnique_re`.
- `\label{K}`: `Papers.arxiv_2209_02773.SatisfiesPrimalSphereSeqProp`,
  `Papers.arxiv_2209_02773.satisfiesPrimalSphereSeqProp_def`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_strongDual_iff`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_strongDual_banach_iff`.
- `\label{wq}`: `Papers.arxiv_2209_02773.frechet_strongDual_tfae`,
  `Papers.arxiv_2209_02773.frechet_strongDual_complex_tfae`,
  `Papers.arxiv_2209_02773.isFrechetDifferentiableNorm_strongDual_complex_iff_primalSphereSeq`,
  `isFrechetDifferentiableNorm_strongDual_complex_iff_uniformlySmoothDualSlice`.
- `\label{GT}`: `Papers.arxiv_2209_02773.SatisfiesDualSphereSeqProp`,
  `Papers.arxiv_2209_02773.satisfiesDualSphereSeqProp_def`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_iff_satisfiesDualSphereSeqProp`,
  `Papers.arxiv_2209_02773.isUniformlySmoothDualSlice_complex_iff_satisfiesDualSphereSeqProp`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric RCLike Set
open scoped ComplexOrder ENNReal Topology

namespace Papers.arxiv_2209_02773

/-! ### 1. Fréchet Differentiable Norms -/

/-- A seminormed group `X` has a Fréchet differentiable norm if at every nonzero point `x`, the
symmetric second difference quotient `(‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖` converges to `0` as
`h → 0` through nonzero increments. -/
def IsFrechetDifferentiableNorm (X : Type*) [SeminormedAddCommGroup X] : Prop :=
  ∀ x : X, x ≠ 0 →
    Filter.Tendsto (fun h : X ↦ (‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖)
      (nhdsWithin 0 {0}ᶜ) (nhds 0)

/-- Defining symmetric-quotient characterization of `IsFrechetDifferentiableNorm`. -/
theorem isFrechetDifferentiableNorm_def (X : Type*) [SeminormedAddCommGroup X] :
    IsFrechetDifferentiableNorm X ↔
      ∀ x : X, x ≠ 0 →
        Filter.Tendsto (fun h : X ↦ (‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
  Iff.rfl

private lemma two_mul_norm_le_norm_add_add_norm_sub {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (x h : X) : 2 * ‖x‖ ≤ ‖x + h‖ + ‖x - h‖ := by
  have hsum : (x + h) + (x - h) = (2 : ℝ) • x := by
    rw [two_smul]
    abel
  calc
    2 * ‖x‖ = ‖(2 : ℝ) • x‖ := by rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    _ = ‖(x + h) + (x - h)‖ := by rw [hsum]
    _ ≤ ‖x + h‖ + ‖x - h‖ := norm_add_le _ _

private lemma isFrechetDifferentiableNorm_of_linearIsometryEquiv {R₁ R₂ X Y : Type*}
    [Semiring R₁] [Semiring R₂] {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁}
    [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [Module R₁ X] [Module R₂ Y]
    (e : X ≃ₛₗᵢ[σ₁₂] Y) (hY : IsFrechetDifferentiableNorm Y) :
    IsFrechetDifferentiableNorm X := by
  intro x hx
  have hex : e x ≠ 0 := fun h0 ↦ hx (e.injective (h0.trans (map_zero e).symm))
  have he_nhds : Tendsto e (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa using e.continuous.tendsto (0 : X) :
          Tendsto e (nhds 0) (nhds 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) h0 ↦
          hh (e.injective (h0.trans (map_zero e).symm))⟩
  refine ((hY (e x) hex).comp he_nhds).congr fun h ↦ ?_
  simp only [Function.comp_apply, ← map_add, ← map_sub, e.norm_map]

/-- Semilinear isometric equivalences preserve `IsFrechetDifferentiableNorm`. -/
theorem isFrechetDifferentiableNorm_iff {R₁ R₂ X Y : Type*}
    [Semiring R₁] [Semiring R₂] {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁}
    [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [Module R₁ X] [Module R₂ Y]
    (e : X ≃ₛₗᵢ[σ₁₂] Y) :
    IsFrechetDifferentiableNorm X ↔ IsFrechetDifferentiableNorm Y :=
  ⟨isFrechetDifferentiableNorm_of_linearIsometryEquiv e.symm,
    isFrechetDifferentiableNorm_of_linearIsometryEquiv e⟩

/-- Positive homogeneity reduces `IsFrechetDifferentiableNorm` on a real normed space to unit
vectors on `Metric.sphere 0 1`. -/
theorem isFrechetDifferentiableNorm_iff_sphere {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsFrechetDifferentiableNorm X ↔
      ∀ x ∈ Metric.sphere (0 : X) 1,
        Filter.Tendsto (fun h : X ↦ (‖x + h‖ + ‖x - h‖ - 2) / ‖h‖)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  constructor
  · intro hF x hx
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx_norm
      exact zero_ne_one hx_norm
    refine (hF x hx_ne).congr fun h ↦ ?_
    rw [hx_norm, mul_one]
  · intro hS x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c : ℝ := ‖x‖
    set u : X := c⁻¹ • x
    have hu_mem : u ∈ Metric.sphere (0 : X) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    let φ : X → X := fun h ↦ c⁻¹ • h
    have hφ_nhds : Tendsto φ (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(by simpa [φ] using (continuous_const_smul c⁻¹).tendsto (0 : X) :
            Tendsto φ (nhds 0) (nhds 0)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) ↦
            smul_ne_zero (inv_ne_zero hx_pos.ne') hh⟩
    refine ((hS u hu_mem).comp hφ_nhds).congr fun h ↦ ?_
    dsimp [φ]
    have hadd : x + h = c • (u + c⁻¹ • h) := by
      simp only [u, smul_add, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    have hsub : x - h = c • (u - c⁻¹ • h) := by
      simp only [u, smul_sub, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    have hh_eq : h = c • (c⁻¹ • h) := by
      rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    have hadd_n : ‖x + h‖ = c * ‖u + c⁻¹ • h‖ := by
      rw [hadd, norm_smul, Real.norm_of_nonneg hx_pos.le]
    have hsub_n : ‖x - h‖ = c * ‖u - c⁻¹ • h‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hx_pos.le]
    have hh_n : ‖h‖ = c * ‖c⁻¹ • h‖ := by
      conv_lhs => rw [hh_eq]
      rw [norm_smul, Real.norm_of_nonneg hx_pos.le]
    rw [hadd_n, hsub_n, hh_n]
    have hnum : c * ‖u + c⁻¹ • h‖ + c * ‖u - c⁻¹ • h‖ - 2 * c =
        c * (‖u + c⁻¹ • h‖ + ‖u - c⁻¹ • h‖ - 2) := by ring
    rw [hnum, mul_div_mul_left _ _ hx_pos.ne']

/-- Equivalence between `IsFrechetDifferentiableNorm` and Mathlib's `DifferentiableAt ℝ` of the
norm away from the origin, proved via Hahn–Banach support functionals. -/
theorem isFrechetDifferentiableNorm_iff_differentiableAt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsFrechetDifferentiableNorm X ↔
      ∀ x : X, x ≠ 0 → DifferentiableAt ℝ (fun y : X ↦ ‖y‖) x := by
  constructor
  · intro hF x hx
    obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    have hfx' : f x = ‖x‖ := by simpa using hfx
    have hfderiv : HasFDerivAt (fun y : X ↦ ‖y‖) f x := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨δ, hδ, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF x hx) c hc
      filter_upwards [Metric.ball_mem_nhds (0 : X) hδ] with h hh
      by_cases hh0 : h = 0
      · simp [hh0]
      · have hquot := hbound hh0 hh
        have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
        have hlow : 0 ≤ ‖x + h‖ - ‖x‖ - f h := by
          have h1 : f (x + h) ≤ ‖x + h‖ := by
            calc
              f (x + h) ≤ ‖f (x + h)‖ := le_abs_self _
              _ ≤ ‖f‖ * ‖x + h‖ := f.le_opNorm _
              _ = ‖x + h‖ := by rw [hf_norm, one_mul]
          rw [map_add, hfx'] at h1
          linarith
        have hlow_neg : 0 ≤ ‖x - h‖ - ‖x‖ + f h := by
          have h2 : f (x - h) ≤ ‖x - h‖ := by
            calc
              f (x - h) ≤ ‖f (x - h)‖ := le_abs_self _
              _ ≤ ‖f‖ * ‖x - h‖ := f.le_opNorm _
              _ = ‖x - h‖ := by rw [hf_norm, one_mul]
          rw [map_sub, hfx'] at h2
          linarith
        have hupper : ‖x + h‖ - ‖x‖ - f h ≤ ‖x + h‖ + ‖x - h‖ - 2 * ‖x‖ := by linarith
        have hdiv_nonneg : 0 ≤ (‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖ :=
          div_nonneg (by linarith) hpos.le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg, div_lt_iff₀ hpos] at hquot
        rw [Real.norm_eq_abs, abs_of_nonneg hlow]
        linarith
    exact hfderiv.differentiableAt
  · intro hD x hx
    have hf := (hD x hx).hasFDerivAt
    set L := fderiv ℝ (fun y : X ↦ ‖y‖) x
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlo := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf))
      (c := ε / 3) (by positivity)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hlo
    refine ⟨δ, hδ, fun h hh_ne hh_dist ↦ ?_⟩
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    have hh_mem : h ∈ Metric.ball (0 : X) δ := hh_dist
    have hnh_mem : -h ∈ Metric.ball (0 : X) δ := by
      rw [mem_ball_zero_iff, norm_neg]
      exact mem_ball_zero_iff.mp hh_mem
    have hb1 := hball h hh_mem
    have hb2 := hball (-h) hnh_mem
    simp only [← sub_eq_add_neg, map_neg, sub_neg_eq_add, Real.norm_eq_abs, norm_neg] at hb1 hb2
    have h1 : ‖x + h‖ - ‖x‖ - L h ≤ (ε / 3) * ‖h‖ := (le_abs_self _).trans hb1
    have h2 : ‖x - h‖ - ‖x‖ + L h ≤ (ε / 3) * ‖h‖ := (le_abs_self _).trans hb2
    have hnonneg : 0 ≤ ‖x + h‖ + ‖x - h‖ - 2 * ‖x‖ :=
      sub_nonneg.mpr (two_mul_norm_le_norm_add_add_norm_sub x h)
    have hdiv_nonneg : 0 ≤ (‖x + h‖ + ‖x - h‖ - 2 * ‖x‖) / ‖h‖ :=
      div_nonneg hnonneg hpos.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg, div_lt_iff₀ hpos]
    nlinarith

/-- Every uniformly smooth real normed space has a Fréchet differentiable norm. -/
theorem IsUniformlySmooth.isFrechetDifferentiableNorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace.IsUniformlySmooth X] :
    IsFrechetDifferentiableNorm X := by
  rw [isFrechetDifferentiableNorm_iff_sphere]
  intro x hx
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hnorm_tendsto : Tendsto (fun h : X ↦ ‖h‖) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(by simpa using continuous_norm.tendsto (0 : X) :
          Tendsto (fun h : X ↦ ‖h‖) (nhds 0) (nhds 0)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun h (hh : h ≠ 0) ↦ norm_pos_iff.mpr hh⟩
  have hupper_lim :
      Tendsto (fun h : X ↦ 2 * (NormedSpace.modulusOfSmoothness X ‖h‖ / ‖h‖))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using
      (NormedSpace.IsUniformlySmooth.tendsto_modulusOfSmoothness_div.comp hnorm_tendsto).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have htri := two_mul_norm_le_norm_add_add_norm_sub x h
    rw [hx_norm, mul_one] at htri
    exact div_nonneg (sub_nonneg.mpr htri) hpos.le
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    set y : X := ‖h‖⁻¹ • h
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hh_eq : h = ‖h‖ • y := by
      simp only [y, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hmod := NormedSpace.le_modulusOfSmoothness X (τ := ‖h‖) hx_norm.le hy_norm.le
    rw [← hh_eq] at hmod
    have hnum : ‖x + h‖ + ‖x - h‖ - 2 ≤ 2 * NormedSpace.modulusOfSmoothness X ‖h‖ := by linarith
    calc
      (‖x + h‖ + ‖x - h‖ - 2) / ‖h‖ ≤ (2 * NormedSpace.modulusOfSmoothness X ‖h‖) / ‖h‖ :=
        div_le_div_of_nonneg_right hnum hpos.le
      _ = 2 * (NormedSpace.modulusOfSmoothness X ‖h‖ / ‖h‖) := mul_div_assoc _ _ _

/-! ### 2. Uniformly Smooth Dual Slices -/

/-- Uniform smoothness of dual slices over `RCLike` scalars: for every unit vector `x ∈ S_X`, there
exists a unique unit functional `xStar ∈ S_{X*}` such that the real-valued dual slices
`{g ∈ B_{X*} : im (g x) = 0 ∧ g x > 1 - δ}` have arbitrarily small diameter around `xStar` as
`δ → 0⁺`. -/
def IsUniformlySmoothDualSlice (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ x ∈ Metric.sphere (0 : X) 1, ∃! xStar : StrongDual 𝕜 X,
    xStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1 ∧
      ∀ ε > 0, ∃ δ > 0, ∀ g ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1,
        RCLike.im (g x) = 0 → 1 - δ < RCLike.re (g x) → ‖xStar - g‖ < ε

/-- Defining slice characterization of `IsUniformlySmoothDualSlice`. -/
theorem isUniformlySmoothDualSlice_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    IsUniformlySmoothDualSlice 𝕜 X ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, ∃! xStar : StrongDual 𝕜 X,
        xStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1 ∧
          ∀ ε > 0, ∃ δ > 0, ∀ g ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1,
            RCLike.im (g x) = 0 → 1 - δ < RCLike.re (g x) → ‖xStar - g‖ < ε :=
  Iff.rfl

/-- Over `ℂ` equipped with `ComplexOrder`, the real-slice condition
`im (g x) = 0 ∧ 1 - δ < re (g x)` is equivalent to `(1 - (δ : ℂ)) < g x`. -/
theorem isUniformlySmoothDualSlice_complex_iff (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] :
    IsUniformlySmoothDualSlice ℂ X ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, ∃! xStar : StrongDual ℂ X,
        xStar ∈ Metric.sphere (0 : StrongDual ℂ X) 1 ∧
          ∀ ε > 0, ∃ δ : ℝ, δ > 0 ∧ ∀ g ∈ Metric.closedBall (0 : StrongDual ℂ X) 1,
            (1 - (δ : ℂ)) < g x → ‖xStar - g‖ < ε := by
  rw [isUniformlySmoothDualSlice_def]
  refine forall₂_congr fun x _ ↦ existsUnique_congr fun xStar ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun ε _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun g _ ↦ ?_
  have hlt : (1 - (δ : ℂ)) < g x ↔ RCLike.im (g x) = 0 ∧ 1 - δ < RCLike.re (g x) := by
    rw [Complex.lt_def]
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
      Complex.one_im, Complex.ofReal_im, sub_zero, RCLike.im_eq_complex_im,
      RCLike.re_eq_complex_re]
    exact ⟨fun ⟨hre, him⟩ ↦ ⟨him.symm, hre⟩, fun ⟨him, hre⟩ ↦ ⟨hre, him.symm⟩⟩
  rw [hlt, and_imp]

/-- Over `ℝ`, the imaginary part vanishes identically and `IsUniformlySmoothDualSlice ℝ X` reduces
to `1 - δ < g x`. -/
theorem isUniformlySmoothDualSlice_real_iff (X : Type*) [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] :
    IsUniformlySmoothDualSlice ℝ X ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, ∃! xStar : StrongDual ℝ X,
        xStar ∈ Metric.sphere (0 : StrongDual ℝ X) 1 ∧
          ∀ ε > 0, ∃ δ > 0, ∀ g ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
            1 - δ < g x → ‖xStar - g‖ < ε := by
  rw [isUniformlySmoothDualSlice_def]
  simp

private lemma norm_sub_one_sq_le_two_mul_one_sub_re {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : ‖z‖ ≤ 1) : ‖z - 1‖ ^ 2 ≤ 2 * (1 - RCLike.re z) := by
  have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have h1 := RCLike.norm_sq_eq_def (z := z)
  have h2 := RCLike.norm_sq_eq_def (z := z - 1)
  simp only [map_sub, one_re, one_im, sub_zero] at h2
  nlinarith

private lemma tendsto_one_of_norm_le_one_of_tendsto_re {𝕜 : Type*} [RCLike 𝕜] {u : ℕ → 𝕜}
    (hu : ∀ n, ‖u n‖ ≤ 1) (hre : Tendsto (fun n ↦ RCLike.re (u n)) atTop (nhds 1)) :
    Tendsto u atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε_sq : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hre (ε ^ 2 / 2) hε_sq
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq] at hdist
  have hsub : 1 - RCLike.re (u n) < ε ^ 2 / 2 := by linarith [abs_lt.mp hdist]
  have hsq : ‖u n - 1‖ ^ 2 < ε ^ 2 := by
    have hle := norm_sub_one_sq_le_two_mul_one_sub_re (hu n)
    linarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (u n - 1)]

private lemma eq_of_forall_slice_lt {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {x : X} {xStar g₀ : StrongDual 𝕜 X}
    (hg₀_norm : ‖g₀‖ ≤ 1) (hg₀_val : g₀ x = 1)
    (hslice : ∀ ε > 0, ∃ δ > 0, ∀ g ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1,
      RCLike.im (g x) = 0 → 1 - δ < RCLike.re (g x) → ‖xStar - g‖ < ε) :
    xStar = g₀ := by
  have hnorm_zero : ‖xStar - g₀‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hslice ε hε
    have hg₀_mem : g₀ ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1 :=
      mem_closedBall_zero_iff.mpr hg₀_norm
    have him : RCLike.im (g₀ x) = 0 := by simp [hg₀_val]
    have hre : 1 - δ < RCLike.re (g₀ x) := by
      rw [hg₀_val, one_re]
      linarith
    simpa [zero_add] using h g₀ hg₀_mem him hre
  ext y
  have hy : ‖(xStar - g₀) y‖ ≤ 0 := by
    simpa [hnorm_zero] using (xStar - g₀).le_opNorm y
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hy)

private lemma polar_rotation_norm_sub_one_sq_lt {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} {δ : ℝ}
    (hz_norm : ‖z‖ ≤ 1) (hδ_half : δ ≤ 1 / 2) (hre : 1 - δ < RCLike.re z) :
    z ≠ 0 ∧ ‖((‖z‖ : 𝕜) / z)‖ = 1 ∧ ((‖z‖ : 𝕜) / z) * z = (‖z‖ : 𝕜) ∧
      ‖((‖z‖ : 𝕜) / z) - 1‖ ^ 2 < 4 * δ := by
  have hz_re_pos : 1 / 2 < RCLike.re z := by linarith
  have hz_pos : 1 / 2 < ‖z‖ := hz_re_pos.trans_le (RCLike.re_le_norm z)
  have hz_pos0 : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos0.ne'
  set c : 𝕜 := (‖z‖ : 𝕜) / z
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hz_pos0, div_self hz_pos0.ne']
  have hc_mul : c * z = (‖z‖ : 𝕜) := div_mul_cancel₀ _ hz_ne
  have hsub_mul : (c - 1) * z = (‖z‖ : 𝕜) - z := by rw [sub_mul, hc_mul, one_mul]
  have hsq_lhs : ‖(c - 1) * z‖ ^ 2 = ‖c - 1‖ ^ 2 * ‖z‖ ^ 2 := by rw [norm_mul, mul_pow]
  have hsq_rhs : ‖(‖z‖ : 𝕜) - z‖ ^ 2 = 2 * ‖z‖ * (‖z‖ - RCLike.re z) := by
    have h1 := RCLike.norm_sq_eq_def (z := (‖z‖ : 𝕜) - z)
    have h2 := RCLike.norm_sq_eq_def (z := z)
    simp only [map_sub, ofReal_re, ofReal_im, zero_sub] at h1
    nlinarith
  have hprod : ‖c - 1‖ ^ 2 * ‖z‖ ^ 2 = 2 * ‖z‖ * (‖z‖ - RCLike.re z) := by
    rw [← hsq_lhs, hsub_mul, hsq_rhs]
  have hcancel : ‖c - 1‖ ^ 2 * ‖z‖ = 2 * (‖z‖ - RCLike.re z) := by
    refine mul_right_cancel₀ hz_pos0.ne' ?_
    nlinarith
  have hdiff_lt : ‖z‖ - RCLike.re z < δ := by linarith
  have hsq_lt : ‖c - 1‖ ^ 2 < 4 * δ := by nlinarith [sq_nonneg ‖c - 1‖]
  exact ⟨hz_ne, hc_norm, hc_mul, hsq_lt⟩

/-- Hahn–Banach forces uniqueness of the unit functional in `IsUniformlySmoothDualSlice`, so `∃!`
is equivalent to mere existence `∃`. -/
theorem isUniformlySmoothDualSlice_iff_exists (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsUniformlySmoothDualSlice 𝕜 X ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, ∃ xStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1,
        ∀ ε > 0, ∃ δ > 0, ∀ g ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1,
          RCLike.im (g x) = 0 → 1 - δ < RCLike.re (g x) → ‖xStar - g‖ < ε := by
  rw [isUniformlySmoothDualSlice_def]
  refine forall₂_congr fun x hx ↦ ?_
  constructor
  · rintro ⟨xStar, ⟨hxStar_mem, hxStar_slice⟩, _⟩
    exact ⟨xStar, hxStar_mem, hxStar_slice⟩
  · rintro ⟨xStar, hxStar_mem, hxStar_slice⟩
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    obtain ⟨g₀, hg₀_norm, hg₀_val⟩ := exists_dual_vector 𝕜 x (by rw [hx_norm]; exact one_ne_zero)
    rw [hx_norm, RCLike.ofReal_one] at hg₀_val
    refine ⟨xStar, ⟨hxStar_mem, hxStar_slice⟩, fun yStar ⟨_, hyStar_slice⟩ ↦ ?_⟩
    have hx_eq := eq_of_forall_slice_lt hg₀_norm.le hg₀_val hxStar_slice
    have hy_eq := eq_of_forall_slice_lt hg₀_norm.le hg₀_val hyStar_slice
    exact hy_eq.trans hx_eq.symm

/-- Equivalence of `IsUniformlySmoothDualSlice` with mere existence of `xStar ∈ S_{X*}` and the
unrestricted real-part slice condition `1 - δ < re (g x)`, proved by polar rotation
`g ↦ (‖g x‖ / g x) • g`. -/
theorem isUniformlySmoothDualSlice_iff_re (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsUniformlySmoothDualSlice 𝕜 X ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, ∃ xStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1,
        ∀ ε > 0, ∃ δ > 0, ∀ g ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1,
          1 - δ < RCLike.re (g x) → ‖xStar - g‖ < ε := by
  rw [isUniformlySmoothDualSlice_iff_exists]
  refine forall₂_congr fun x hx ↦ ?_
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  constructor
  · rintro ⟨xStar, hxStar_mem, hxStar_slice⟩
    refine ⟨xStar, hxStar_mem, fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, h₁⟩ := hxStar_slice (ε / 2) (half_pos hε)
    set δ := min (1 / 2) (min δ₁ (ε ^ 2 / 16))
    have hδ_pos : 0 < δ := by
      refine lt_min (by norm_num) (lt_min hδ₁ ?_)
      positivity
    refine ⟨δ, hδ_pos, fun g hg hre ↦ ?_⟩
    have hg_norm : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
    have hgx_norm : ‖g x‖ ≤ 1 := by
      calc
        ‖g x‖ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
        _ ≤ 1 * 1 := mul_le_mul hg_norm hx_norm.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_ε : δ ≤ ε ^ 2 / 16 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨_, hc_norm, hc_mul, hc_sq⟩ :=
      polar_rotation_norm_sub_one_sq_lt hgx_norm hδ_half hre
    set c : 𝕜 := (‖g x‖ : 𝕜) / g x
    set h : StrongDual 𝕜 X := c • g
    have hh_mem : h ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, hc_norm, one_mul]
      exact hg_norm
    have hhx : h x = (‖g x‖ : 𝕜) := by
      simp only [h, smul_apply, smul_eq_mul, hc_mul]
    have hhim : RCLike.im (h x) = 0 := by rw [hhx, ofReal_im]
    have hhre : 1 - δ₁ < RCLike.re (h x) := by
      rw [hhx, ofReal_re]
      linarith [RCLike.re_le_norm (g x)]
    have hxStar_h : ‖xStar - h‖ < ε / 2 := h₁ h hh_mem hhim hhre
    have hc_lt : ‖c - 1‖ < ε / 2 := by
      have hsq : ‖c - 1‖ ^ 2 < (ε / 2) ^ 2 := by linarith
      nlinarith [norm_nonneg (c - 1)]
    have hhg : ‖h - g‖ < ε / 2 := by
      have hsub : h - g = (c - 1) • g := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul]
      calc
        ‖c - 1‖ * ‖g‖ ≤ ‖c - 1‖ * 1 := mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)
        _ = ‖c - 1‖ := mul_one _
        _ < ε / 2 := hc_lt
    calc
      ‖xStar - g‖ = ‖(xStar - h) + (h - g)‖ := by abel_nf
      _ ≤ ‖xStar - h‖ + ‖h - g‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hxStar_h hhg
      _ = ε := add_halves ε
  · rintro ⟨xStar, hxStar_mem, hxStar_re⟩
    exact ⟨xStar, hxStar_mem, fun ε hε ↦
      let ⟨δ, hδ, h⟩ := hxStar_re ε hε
      ⟨δ, hδ, fun g hg _ hre ↦ h g hg hre⟩⟩

/-- Unique-existence variant of `isUniformlySmoothDualSlice_iff_re`. -/
theorem isUniformlySmoothDualSlice_iff_existsUnique_re (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsUniformlySmoothDualSlice 𝕜 X ↔
      ∀ x ∈ Metric.sphere (0 : X) 1, ∃! xStar : StrongDual 𝕜 X,
        xStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1 ∧
          ∀ ε > 0, ∃ δ > 0, ∀ g ∈ Metric.closedBall (0 : StrongDual 𝕜 X) 1,
            1 - δ < RCLike.re (g x) → ‖xStar - g‖ < ε := by
  rw [isUniformlySmoothDualSlice_iff_re]
  refine forall₂_congr fun x hx ↦ ?_
  constructor
  · rintro ⟨xStar, hxStar_mem, hxStar_re⟩
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    obtain ⟨g₀, hg₀_norm, hg₀_val⟩ := exists_dual_vector 𝕜 x (by rw [hx_norm]; exact one_ne_zero)
    rw [hx_norm, RCLike.ofReal_one] at hg₀_val
    refine ⟨xStar, ⟨hxStar_mem, hxStar_re⟩, fun yStar ⟨_, hyStar_re⟩ ↦ ?_⟩
    have hx_eq := eq_of_forall_slice_lt hg₀_norm.le hg₀_val
      fun ε hε ↦ let ⟨δ, hδ, h⟩ := hxStar_re ε hε; ⟨δ, hδ, fun g hg _ hre ↦ h g hg hre⟩
    have hy_eq := eq_of_forall_slice_lt hg₀_norm.le hg₀_val
      fun ε hε ↦ let ⟨δ, hδ, h⟩ := hyStar_re ε hε; ⟨δ, hδ, fun g hg _ hre ↦ h g hg hre⟩
    exact hy_eq.trans hx_eq.symm
  · rintro ⟨xStar, ⟨hxStar_mem, hxStar_re⟩, _⟩
    exact ⟨xStar, hxStar_mem, hxStar_re⟩

/-! ### 3. Primal and Dual Sequential Sphere Properties -/

/-- The primal sequential unit-sphere property: whenever two sequences `x, y : ℕ → S_X` satisfy
`aStar (x n) → 1` and `aStar (y n) → 1` for some unit functional `aStar ∈ S_{X*}`, one has
`‖x n - y n‖ → 0`. -/
def SatisfiesPrimalSphereSeqProp (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ (x y : ℕ → X) (aStar : StrongDual 𝕜 X),
    (∀ n, x n ∈ Metric.sphere (0 : X) 1) →
    (∀ n, y n ∈ Metric.sphere (0 : X) 1) →
    aStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1 →
    Filter.Tendsto (fun n ↦ aStar (x n)) Filter.atTop (nhds 1) →
    Filter.Tendsto (fun n ↦ aStar (y n)) Filter.atTop (nhds 1) →
    Filter.Tendsto (fun n ↦ ‖x n - y n‖) Filter.atTop (nhds 0)

/-- Defining formula for `SatisfiesPrimalSphereSeqProp`. -/
theorem satisfiesPrimalSphereSeqProp_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    SatisfiesPrimalSphereSeqProp 𝕜 X ↔
      ∀ (x y : ℕ → X) (aStar : StrongDual 𝕜 X),
        (∀ n, x n ∈ Metric.sphere (0 : X) 1) →
        (∀ n, y n ∈ Metric.sphere (0 : X) 1) →
        aStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1 →
        Filter.Tendsto (fun n ↦ aStar (x n)) Filter.atTop (nhds 1) →
        Filter.Tendsto (fun n ↦ aStar (y n)) Filter.atTop (nhds 1) →
        Filter.Tendsto (fun n ↦ ‖x n - y n‖) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- The dual sequential unit-sphere property: whenever two sequences `fStar, gStar : ℕ → S_{X*}`
satisfy `fStar n x → 1` and `gStar n x → 1` at some unit vector `x ∈ S_X`, one has
`‖fStar n - gStar n‖ → 0`. -/
def SatisfiesDualSphereSeqProp (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ (fStar gStar : ℕ → StrongDual 𝕜 X) (x : X),
    (∀ n, fStar n ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1) →
    (∀ n, gStar n ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1) →
    x ∈ Metric.sphere (0 : X) 1 →
    Filter.Tendsto (fun n ↦ fStar n x) Filter.atTop (nhds 1) →
    Filter.Tendsto (fun n ↦ gStar n x) Filter.atTop (nhds 1) →
    Filter.Tendsto (fun n ↦ ‖fStar n - gStar n‖) Filter.atTop (nhds 0)

/-- Defining formula for `SatisfiesDualSphereSeqProp`. -/
theorem satisfiesDualSphereSeqProp_def (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    SatisfiesDualSphereSeqProp 𝕜 X ↔
      ∀ (fStar gStar : ℕ → StrongDual 𝕜 X) (x : X),
        (∀ n, fStar n ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1) →
        (∀ n, gStar n ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1) →
        x ∈ Metric.sphere (0 : X) 1 →
        Filter.Tendsto (fun n ↦ fStar n x) Filter.atTop (nhds 1) →
        Filter.Tendsto (fun n ↦ gStar n x) Filter.atTop (nhds 1) →
        Filter.Tendsto (fun n ↦ ‖fStar n - gStar n‖) Filter.atTop (nhds 0) :=
  Iff.rfl

/-! ### 4. Dual-Slice Uniform Smoothness of `StrongDual` vs Primal Sphere Sequences -/

private lemma exists_closedBall_approx_two {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {φ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (hφ : φ ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1)
    (f₁ f₂ : StrongDual 𝕜 X) {r : ℝ} (hr : 0 < r) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ ‖f₁ x - φ f₁‖ < r ∧ ‖f₂ x - φ f₂‖ < r := by
  let φw : WeakDual 𝕜 (StrongDual 𝕜 X) := StrongDual.toWeakDual φ
  have hφw_mem :
      φw ∈ closure (NormedSpace.inclusionInDoubleDualWeak 𝕜 X ''
        (toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1)) := by
    rw [NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one]
    exact hφ
  set U : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    {ψ | ‖ψ f₁ - φ f₁‖ < r} ∩ {ψ | ‖ψ f₂ - φ f₂‖ < r}
  have hU_open : IsOpen U := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_Iio.preimage (((WeakDual.eval_continuous f₁).sub continuous_const).norm)
    · exact isOpen_Iio.preimage (((WeakDual.eval_continuous f₂).sub continuous_const).norm)
  have hφw_U : φw ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp [φw, hr]
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, ⟨_, ⟨x, hx_ball, rfl⟩, rfl⟩⟩ :=
    mem_closure_iff.mp hφw_mem U hU_open hφw_U
  refine ⟨x, mem_closedBall_zero_iff.mp hx_ball, ?_, ?_⟩
  · simpa [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply] using hψ₁
  · simpa [NormedSpace.inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply] using hψ₂

private lemma tendsto_inv_add_one :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def radialProjectSphere {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (s₀ z : X) : X := by
  classical
  exact if z = 0 then s₀ else (‖z‖⁻¹ : 𝕜) • z

private lemma radialProjectSphere_eq_of_ne {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (s₀ : X) {z : X} (hz : z ≠ 0) :
    radialProjectSphere (𝕜 := 𝕜) s₀ z = (‖z‖⁻¹ : 𝕜) • z := by
  classical
  simp [radialProjectSphere, hz]

private lemma radialProjectSphere_mem_sphere {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {s₀ : X} (hs₀ : s₀ ∈ Metric.sphere (0 : X) 1) (z : X) :
    radialProjectSphere (𝕜 := 𝕜) s₀ z ∈ Metric.sphere (0 : X) 1 := by
  classical
  dsimp [radialProjectSphere]
  split_ifs with h0
  · exact hs₀
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr h0
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private lemma radialProjectSphere_tendsto {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {aStar : StrongDual 𝕜 X}
    (haStar : aStar ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1)
    (s₀ : X) {z : ℕ → X}
    (hz_norm : ∀ n, ‖z n‖ ≤ 1) (hz_lim : Tendsto (fun n ↦ aStar (z n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ ‖radialProjectSphere (𝕜 := 𝕜) s₀ (z n) - z n‖) atTop (nhds 0) ∧
      Tendsto (fun n ↦ aStar (radialProjectSphere (𝕜 := 𝕜) s₀ (z n))) atTop (nhds 1) := by
  have haStar_norm : ‖aStar‖ = 1 := mem_sphere_zero_iff_norm.mp haStar
  have hnorm_lim : Tendsto (fun n ↦ ‖z n‖) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hz_lim.norm) tendsto_const_nhds
      (fun n ↦ by simpa [haStar_norm] using aStar.le_opNorm (z n)) hz_norm
  have hev_ne : ∀ᶠ n in atTop, z n ≠ 0 := by
    filter_upwards [hnorm_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n (hn : 1 / 2 < ‖z n‖) h0
    rw [h0, norm_zero] at hn
    linarith
  have hw_diff :
      Tendsto (fun n ↦ ‖radialProjectSphere (𝕜 := 𝕜) s₀ (z n) - z n‖) atTop (nhds 0) := by
    have htarget : Tendsto (fun n ↦ 1 - ‖z n‖) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnorm_lim
    refine htarget.congr' ?_
    filter_upwards [hev_ne] with n hn
    have hpos : 0 < ‖z n‖ := norm_pos_iff.mpr hn
    have hle1 : ‖z n‖ ≤ 1 := hz_norm n
    change 1 - ‖z n‖ = ‖radialProjectSphere (𝕜 := 𝕜) s₀ (z n) - z n‖
    rw [radialProjectSphere_eq_of_ne s₀ hn]
    have hsub : (‖z n‖⁻¹ : 𝕜) • z n - z n = ((‖z n‖⁻¹ : 𝕜) - 1) • z n := by
      rw [sub_smul, one_smul]
    have hsc_eq : ((‖z n‖⁻¹ : 𝕜) - 1) = (((‖z n‖⁻¹ - 1 : ℝ) : 𝕜)) := by
      push_cast
      rfl
    have hinv_ge : 0 ≤ ‖z n‖⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hpos |>.mpr hle1)
    rw [hsub, hsc_eq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hinv_ge, sub_mul,
      inv_mul_cancel₀ hpos.ne', one_mul]
  have hw_eval :
      Tendsto (fun n ↦ aStar (radialProjectSphere (𝕜 := 𝕜) s₀ (z n))) atTop (nhds 1) := by
    have hdiff_eval :
        Tendsto (fun n ↦ aStar (radialProjectSphere (𝕜 := 𝕜) s₀ (z n) - z n)) atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hw_diff
      simpa [haStar_norm] using aStar.le_opNorm (radialProjectSphere (𝕜 := 𝕜) s₀ (z n) - z n)
    have hsum := hdiff_eval.add hz_lim
    simpa [map_sub, sub_add_cancel, zero_add] using hsum
  exact ⟨hw_diff, hw_eval⟩

private lemma satisfiesPrimalSphereSeqProp_of_dualSlice_strongDual {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hSlice : IsUniformlySmoothDualSlice 𝕜 (StrongDual 𝕜 X)) :
    SatisfiesPrimalSphereSeqProp 𝕜 X := by
  intro f g aStar hf hg haStar hf_lim hg_lim
  obtain ⟨xStarStar, _, hxStarStar_re⟩ :=
    (isUniformlySmoothDualSlice_iff_re 𝕜 (StrongDual 𝕜 X)).mp hSlice aStar haStar
  let J := NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := hxStarStar_re (ε / 2) (half_pos hε)
  have hf_re : Tendsto (fun n ↦ RCLike.re (aStar (f n))) atTop (nhds 1) := by
    simpa [Function.comp_def] using (RCLike.reCLM.continuous.tendsto (1 : 𝕜)).comp hf_lim
  have hg_re : Tendsto (fun n ↦ RCLike.re (aStar (g n))) atTop (nhds 1) := by
    simpa [Function.comp_def] using (RCLike.reCLM.continuous.tendsto (1 : 𝕜)).comp hg_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hf_re.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))).and
      (hg_re.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hfn_re, hgn_re⟩ := hN n hn
  have hJf_mem : J (f n) ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 := by
    rw [mem_closedBall_zero_iff, J.norm_map, mem_sphere_zero_iff_norm.mp (hf n)]
  have hJg_mem : J (g n) ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 := by
    rw [mem_closedBall_zero_iff, J.norm_map, mem_sphere_zero_iff_norm.mp (hg n)]
  have h1 : ‖xStarStar - J (f n)‖ < ε / 2 := hδ_bound (J (f n)) hJf_mem hfn_re
  have h2 : ‖xStarStar - J (g n)‖ < ε / 2 := hδ_bound (J (g n)) hJg_mem hgn_re
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← J.norm_map (f n - g n), map_sub]
  calc
    ‖J (f n) - J (g n)‖ = ‖(J (f n) - xStarStar) + (xStarStar - J (g n))‖ := by abel_nf
    _ ≤ ‖J (f n) - xStarStar‖ + ‖xStarStar - J (g n)‖ := norm_add_le _ _
    _ = ‖xStarStar - J (f n)‖ + ‖xStarStar - J (g n)‖ := by rw [norm_sub_rev]
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma dualSlice_strongDual_of_satisfiesPrimalSphereSeqProp {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hPrimal : SatisfiesPrimalSphereSeqProp 𝕜 X) :
    IsUniformlySmoothDualSlice 𝕜 (StrongDual 𝕜 X) := by
  by_contra hNotSlice
  rw [isUniformlySmoothDualSlice_iff_re] at hNotSlice
  push Not at hNotSlice
  obtain ⟨aStar, haStar, hNoWitness⟩ := hNotSlice
  have haStar_norm : ‖aStar‖ = 1 := mem_sphere_zero_iff_norm.mp haStar
  obtain ⟨aStarStar, haStarStar_norm, haStarStar_val⟩ :=
    exists_dual_vector 𝕜 aStar (by rw [haStar_norm]; exact one_ne_zero)
  rw [haStar_norm, RCLike.ofReal_one] at haStarStar_val
  have haStarStar_ball : aStarStar ∈ Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1 :=
    mem_closedBall_zero_iff.mpr haStarStar_norm.le
  obtain ⟨ε, hε, hFail⟩ :=
    hNoWitness aStarStar (mem_sphere_zero_iff_norm.mpr haStarStar_norm)
  choose xStarStar hxStarStar_ball hxStarStar_re hxStarStar_sep using
    fun n : ℕ ↦ hFail (1 / ((n : ℝ) + 1)) (by positivity)
  have hu_ex : ∀ n : ℕ, ∃ uStar : StrongDual 𝕜 X, ‖uStar‖ ≤ 1 ∧
      ε / 2 ≤ RCLike.re ((xStarStar n - aStarStar) uStar) := fun n ↦ by
    obtain ⟨uStar, hu_norm, hu_re⟩ :=
      (xStarStar n - aStarStar).exists_norm_le_one_re_ge (half_pos hε)
    have hsep : ε ≤ ‖xStarStar n - aStarStar‖ := by rw [norm_sub_rev]; exact hxStarStar_sep n
    exact ⟨uStar, hu_norm, by linarith⟩
  choose uStar huStar_norm huStar_re using hu_ex
  have hx₀_ex : ∀ n : ℕ, ∃ x : X, ‖x‖ ≤ 1 ∧ ‖aStar x - 1‖ < 1 / ((n : ℝ) + 1) ∧
      ‖uStar n x - aStarStar (uStar n)‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨x, hx_norm, hx1, hx2⟩ := exists_closedBall_approx_two haStarStar_ball aStar (uStar n)
      (by positivity : 0 < 1 / ((n : ℝ) + 1))
    rw [haStarStar_val] at hx1
    exact ⟨x, hx_norm, hx1, hx2⟩
  choose x₀ hx₀_norm hx₀_aStar hx₀_uStar using hx₀_ex
  choose y₀ hy₀_norm hy₀_aStar hy₀_uStar using fun n : ℕ ↦
    exists_closedBall_approx_two (hxStarStar_ball n) aStar (uStar n)
      (by positivity : 0 < 1 / ((n : ℝ) + 1))
  have hx₀_lim : Tendsto (fun n ↦ aStar (x₀ n)) atTop (nhds 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hx₀_aStar n).le) tendsto_inv_add_one)
  have hxStarStar_le1 : ∀ n, ‖xStarStar n aStar‖ ≤ 1 := fun n ↦ by
    simpa [haStar_norm] using ((xStarStar n).le_opNorm aStar).trans
      (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hxStarStar_ball n))
        (norm_nonneg _))
  have hxStarStar_lim : Tendsto (fun n ↦ xStarStar n aStar) atTop (nhds 1) :=
    tendsto_one_of_norm_le_one_of_tendsto_re hxStarStar_le1
      (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_add_one)
        tendsto_const_nhds (fun n ↦ (hxStarStar_re n).le)
        (fun n ↦ (RCLike.re_le_norm _).trans (hxStarStar_le1 n)))
  have hy₀_lim : Tendsto (fun n ↦ aStar (y₀ n)) atTop (nhds 1) := by
    have hdiff : Tendsto (fun n ↦ aStar (y₀ n) - xStarStar n aStar) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hy₀_aStar n).le) tendsto_inv_add_one)
    simpa [sub_add_cancel, zero_add] using hdiff.add hxStarStar_lim
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : X, s₀ ∈ Metric.sphere (0 : X) 1 := by
    obtain ⟨w₀, _, hw₀_re⟩ := aStar.exists_norm_le_one_re_ge (by norm_num : (0 : ℝ) < 1 / 2)
    rw [haStar_norm] at hw₀_re
    have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hw₀_re; linarith
    refine ⟨(‖w₀‖⁻¹ : 𝕜) • w₀, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hw₀_pos, inv_mul_cancel₀ hw₀_pos.ne']
  set x : ℕ → X := fun n ↦ radialProjectSphere (𝕜 := 𝕜) s₀ (x₀ n)
  set y : ℕ → X := fun n ↦ radialProjectSphere (𝕜 := 𝕜) s₀ (y₀ n)
  obtain ⟨hx_diff, hx_eval⟩ := radialProjectSphere_tendsto haStar s₀ hx₀_norm hx₀_lim
  obtain ⟨hy_diff, hy_eval⟩ := radialProjectSphere_tendsto haStar s₀ hy₀_norm hy₀_lim
  have hxy_lim : Tendsto (fun n ↦ ‖x n - y n‖) atTop (nhds 0) :=
    hPrimal x y aStar (fun n ↦ radialProjectSphere_mem_sphere hs₀ (x₀ n))
      (fun n ↦ radialProjectSphere_mem_sphere hs₀ (y₀ n)) haStar hx_eval hy_eval
  have hx₀y₀_lim : Tendsto (fun n ↦ ‖x₀ n - y₀ n‖) atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (hx_diff.add hxy_lim).add hy_diff)
    have h1 := norm_add_le ((x₀ n - x n) + (x n - y n)) (y n - y₀ n)
    have h2 := norm_add_le (x₀ n - x n) (x n - y n)
    have h3 : (x₀ n - x n) + (x n - y n) + (y n - y₀ n) = x₀ n - y₀ n := by abel
    rw [h3] at h1
    rw [norm_sub_rev (x₀ n)] at h2
    linarith
  obtain ⟨n, hn_inv, hn_xy⟩ := ((tendsto_inv_add_one.eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and
    (hx₀y₀_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).exists
  have hsep_u : ε / 2 ≤ ‖xStarStar n (uStar n) - aStarStar (uStar n)‖ :=
    (huStar_re n).trans (RCLike.re_le_norm _)
  have hb1 : ‖uStar n (x₀ n) - aStarStar (uStar n)‖ < ε / 8 := (hx₀_uStar n).trans hn_inv
  have hb2 : ‖uStar n (y₀ n) - xStarStar n (uStar n)‖ < ε / 8 := (hy₀_uStar n).trans hn_inv
  have hid : xStarStar n (uStar n) - aStarStar (uStar n) =
      (uStar n (x₀ n) - aStarStar (uStar n)) - uStar n (x₀ n - y₀ n) +
        (xStarStar n (uStar n) - uStar n (y₀ n)) := by rw [map_sub]; abel
  have htri1 := norm_add_le ((uStar n (x₀ n) - aStarStar (uStar n)) - uStar n (x₀ n - y₀ n))
    (xStarStar n (uStar n) - uStar n (y₀ n))
  have htri2 := norm_sub_le (uStar n (x₀ n) - aStarStar (uStar n)) (uStar n (x₀ n - y₀ n))
  rw [← hid, norm_sub_rev (xStarStar n (uStar n)) (uStar n (y₀ n))] at htri1
  have hupper : ‖uStar n (x₀ n - y₀ n)‖ ≤ ‖x₀ n - y₀ n‖ := by
    simpa using ((uStar n).le_opNorm (x₀ n - y₀ n)).trans
      (mul_le_mul_of_nonneg_right (huStar_norm n) (norm_nonneg _))
  have hlt_xy : ‖x₀ n - y₀ n‖ < ε / 4 := hn_xy
  linarith

/-- For any normed space `X` over `𝕜` (`[RCLike 𝕜]`), the dual `StrongDual 𝕜 X` has uniformly
smooth dual slices in its bidual if and only if `X` satisfies `SatisfiesPrimalSphereSeqProp 𝕜 X`. -/
theorem isUniformlySmoothDualSlice_strongDual_iff {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    IsUniformlySmoothDualSlice 𝕜 (StrongDual 𝕜 X) ↔ SatisfiesPrimalSphereSeqProp 𝕜 X :=
  ⟨satisfiesPrimalSphereSeqProp_of_dualSlice_strongDual,
    dualSlice_strongDual_of_satisfiesPrimalSphereSeqProp⟩

/-- Banach-space specialization of `isUniformlySmoothDualSlice_strongDual_iff`. -/
@[nolint unusedArguments]
theorem isUniformlySmoothDualSlice_strongDual_banach_iff {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] :
    IsUniformlySmoothDualSlice 𝕜 (StrongDual 𝕜 X) ↔ SatisfiesPrimalSphereSeqProp 𝕜 X :=
  isUniformlySmoothDualSlice_strongDual_iff

/-! ### 5. Šmulian's Equivalence and Complex Dual Banach Characterizations -/

/-- A normed space `E` over `𝕜` (`[RCLike 𝕜]`) has uniformly smooth dual slices if and only if it
satisfies the dual sequential unit-sphere property `SatisfiesDualSphereSeqProp 𝕜 E`. -/
theorem isUniformlySmoothDualSlice_iff_satisfiesDualSphereSeqProp {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsUniformlySmoothDualSlice 𝕜 E ↔ SatisfiesDualSphereSeqProp 𝕜 E := by
  constructor
  · intro hSlice fStar gStar x hf hg hx hf_lim hg_lim
    obtain ⟨xStar, _, hxStar_re⟩ := (isUniformlySmoothDualSlice_iff_re 𝕜 E).mp hSlice x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hxStar_re (ε / 2) (half_pos hε)
    have hf_re : Tendsto (fun n ↦ RCLike.re (fStar n x)) atTop (nhds 1) := by
      have h := (RCLike.reCLM.continuous.tendsto (1 : 𝕜)).comp hf_lim
      simpa [Function.comp_def] using h
    have hg_re : Tendsto (fun n ↦ RCLike.re (gStar n x)) atTop (nhds 1) := by
      have h := (RCLike.reCLM.continuous.tendsto (1 : 𝕜)).comp hg_lim
      simpa [Function.comp_def] using h
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hf_re.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))).and
        (hg_re.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hfn, hgn⟩ := hN n hn
    have hf_ball : fStar n ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1 :=
      mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp (hf n)).le
    have hg_ball : gStar n ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1 :=
      mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp (hg n)).le
    have h1 := hbound (fStar n) hf_ball hfn
    have h2 := hbound (gStar n) hg_ball hgn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    calc
      ‖fStar n - gStar n‖ = ‖(fStar n - xStar) + (xStar - gStar n)‖ := by abel_nf
      _ ≤ ‖fStar n - xStar‖ + ‖xStar - gStar n‖ := norm_add_le _ _
      _ = ‖xStar - fStar n‖ + ‖xStar - gStar n‖ := by rw [norm_sub_rev]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · intro hSeq
    rw [isUniformlySmoothDualSlice_iff_re]
    intro x hx
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    obtain ⟨xStar, hxStar_norm, hxStar_val⟩ :=
      exists_dual_vector 𝕜 x (by rw [hx_norm]; exact one_ne_zero)
    rw [hx_norm, RCLike.ofReal_one] at hxStar_val
    have hxStar_sph : xStar ∈ Metric.sphere (0 : StrongDual 𝕜 E) 1 :=
      mem_sphere_zero_iff_norm.mpr hxStar_norm
    refine ⟨xStar, hxStar_sph, ?_⟩
    by_contra hFail
    push Not at hFail
    obtain ⟨ε, hε, hBad⟩ := hFail
    have hChoice : ∀ n : ℕ, ∃ g ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1,
        1 - 1 / ((n : ℝ) + 2) < RCLike.re (g x) ∧ ε ≤ ‖xStar - g‖ :=
      fun n ↦ hBad (1 / ((n : ℝ) + 2)) (by positivity)
    choose g hg_ball hg_re hg_sep using hChoice
    have hg_norm_le : ∀ n, ‖g n‖ ≤ 1 := fun n ↦ mem_closedBall_zero_iff.mp (hg_ball n)
    have hgx_norm_le : ∀ n, ‖g n x‖ ≤ ‖g n‖ := fun n ↦ by
      simpa [hx_norm] using (g n).le_opNorm x
    have hg_pos : ∀ n, 1 / 2 < ‖g n‖ := fun n ↦ by
      have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hre_gt : 1 / 2 < RCLike.re (g n x) := by linarith [hg_re n]
      exact (hre_gt.trans_le (RCLike.re_le_norm _)).trans_le (hgx_norm_le n)
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
      refine (tendsto_inv_add_one.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      dsimp
      push_cast
      ring
    have hre_lim : Tendsto (fun n ↦ RCLike.re (g n x)) atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ (hg_re n).le)
        (fun n ↦ (RCLike.re_le_norm _).trans ((hgx_norm_le n).trans (hg_norm_le n)))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tendsto
    have hgx_lim : Tendsto (fun n ↦ g n x) atTop (nhds 1) :=
      tendsto_one_of_norm_le_one_of_tendsto_re
        (fun n ↦ (hgx_norm_le n).trans (hg_norm_le n)) hre_lim
    have hgnorm_lim : Tendsto (fun n ↦ ‖g n‖) atTop (nhds 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using hgx_lim.norm) tendsto_const_nhds hgx_norm_le hg_norm_le
    let gUnit : ℕ → StrongDual 𝕜 E := fun n ↦ (‖g n‖⁻¹ : ℝ) • g n
    have hgUnit_sph : ∀ n, gUnit n ∈ Metric.sphere (0 : StrongDual 𝕜 E) 1 := by
      intro n
      have hp : 0 < ‖g n‖ := by linarith [hg_pos n]
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    have hgUnit_diff : Tendsto (fun n ↦ ‖gUnit n - g n‖) atTop (nhds 0) := by
      have htarget : Tendsto (fun n ↦ 1 - ‖g n‖) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hgnorm_lim
      refine htarget.congr fun n ↦ ?_
      have hp : 0 < ‖g n‖ := by linarith [hg_pos n]
      have hsub : gUnit n - g n = (‖g n‖⁻¹ - 1 : ℝ) • g n := by
        dsimp [gUnit]
        rw [sub_smul, one_smul]
      have hinv_ge : 0 ≤ ‖g n‖⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hp |>.mpr (hg_norm_le n))
      rw [hsub, norm_smul, Real.norm_of_nonneg hinv_ge, sub_mul, inv_mul_cancel₀ hp.ne', one_mul]
    have hgUnit_val : Tendsto (fun n ↦ gUnit n x) atTop (nhds 1) := by
      have hinv_lim : Tendsto (fun n ↦ (‖g n‖⁻¹ : ℝ)) atTop (nhds 1) := by
        simpa using hgnorm_lim.inv₀ one_ne_zero
      simpa [gUnit, smul_apply] using hinv_lim.smul hgx_lim
    have hxStar_gUnit : Tendsto (fun n ↦ ‖xStar - gUnit n‖) atTop (nhds 0) :=
      hSeq (fun _ ↦ xStar) gUnit x (fun _ ↦ hxStar_sph) hgUnit_sph hx
        (by simp [hxStar_val]) hgUnit_val
    have hxStar_g : Tendsto (fun n ↦ ‖xStar - g n‖) atTop (nhds 0) := by
      have hsum_zero :
          Tendsto (fun n ↦ ‖xStar - gUnit n‖ + ‖gUnit n - g n‖) atTop (nhds 0) := by
        simpa using hxStar_gUnit.add hgUnit_diff
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_zero
      calc
        ‖xStar - g n‖ = ‖(xStar - gUnit n) + (gUnit n - g n)‖ := by abel_nf
        _ ≤ ‖xStar - gUnit n‖ + ‖gUnit n - g n‖ := norm_add_le _ _
    obtain ⟨n, hn⟩ := (hxStar_g.eventually (Iio_mem_nhds hε)).exists
    have hlt : ‖xStar - g n‖ < ε := hn
    linarith [hg_sep n]

/-- Complex Banach specialization of `isUniformlySmoothDualSlice_iff_satisfiesDualSphereSeqProp`. -/
@[nolint unusedArguments]
theorem isUniformlySmoothDualSlice_complex_iff_satisfiesDualSphereSeqProp (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    IsUniformlySmoothDualSlice ℂ X ↔ SatisfiesDualSphereSeqProp ℂ X :=
  isUniformlySmoothDualSlice_iff_satisfiesDualSphereSeqProp

private lemma isUniformlySmoothDualSlice_of_isFrechetDifferentiableNorm {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hF : IsFrechetDifferentiableNorm E) :
    IsUniformlySmoothDualSlice 𝕜 E := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [isFrechetDifferentiableNorm_iff_sphere] at hF
  rw [isUniformlySmoothDualSlice_iff_re]
  intro x hx
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  obtain ⟨xStar, hxStar_norm, hxStar_val⟩ :=
    exists_dual_vector 𝕜 x (by rw [hx_norm]; exact one_ne_zero)
  rw [hx_norm, RCLike.ofReal_one] at hxStar_val
  refine ⟨xStar, mem_sphere_zero_iff_norm.mpr hxStar_norm, fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, hr_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF x hx) (ε / 4) (by positivity)
  set t : ℝ := r / 2
  have ht_pos : 0 < t := half_pos hr
  have hquot : ∀ u : E, ‖u‖ ≤ 1 → ‖x + t • u‖ + ‖x - t • u‖ - 2 ≤ t * (ε / 4) := fun u hu ↦ by
    by_cases hu0 : u = 0
    · simp only [hu0, smul_zero, add_zero, sub_zero, hx_norm]
      have hpos_rhs : 0 ≤ t * (ε / 4) := mul_nonneg ht_pos.le (by positivity)
      linarith
    · have htu_ne : t • u ≠ 0 := smul_ne_zero ht_pos.ne' hu0
      have htu_norm : ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have htu_le : t * ‖u‖ ≤ t := mul_le_of_le_one_right ht_pos.le hu
      have hlt := hr_bound htu_ne
        (mem_ball_zero_iff.mpr (htu_norm ▸ htu_le.trans_lt (half_lt_self hr)))
      have hpos : 0 < ‖t • u‖ := norm_pos_iff.mpr htu_ne
      have hnonneg : 0 ≤ (‖x + t • u‖ + ‖x - t • u‖ - 2) / ‖t • u‖ := by
        have htri := two_mul_norm_le_norm_add_add_norm_sub x (t • u)
        rw [hx_norm, mul_one] at htri
        exact div_nonneg (sub_nonneg.mpr htri) hpos.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, div_lt_iff₀ hpos, htu_norm] at hlt
      linarith [mul_le_mul_of_nonneg_left htu_le (by positivity : 0 ≤ ε / 4)]
  refine ⟨t * (ε / 4), by positivity, fun g hg hre ↦ ?_⟩
  have hg_norm : ‖g‖ ≤ 1 := mem_closedBall_zero_iff.mp hg
  have hre_bound : ∀ u ∈ Metric.closedBall (0 : E) 1, RCLike.re ((g - xStar) u) ≤ ε / 2 := by
    intro u hu
    have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hgtu : g (t • u) = t • g u := by rw [← algebraMap_smul 𝕜 t u, map_smul, algebraMap_smul]
    have hxtu : xStar (t • u) = t • xStar u := by
      rw [← algebraMap_smul 𝕜 t u, map_smul, algebraMap_smul]
    have hb1 : RCLike.re (g x) + t * RCLike.re (g u) ≤ ‖x + t • u‖ := by
      calc
        RCLike.re (g x) + t * RCLike.re (g u) = RCLike.re (g (x + t • u)) := by
          simp [map_add, hgtu, smul_re]
        _ ≤ ‖g‖ * ‖x + t • u‖ := (RCLike.re_le_norm _).trans (g.le_opNorm _)
        _ ≤ ‖x + t • u‖ := by simpa using mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
    have hb2 : 1 - t * RCLike.re (xStar u) ≤ ‖x - t • u‖ := by
      calc
        1 - t * RCLike.re (xStar u) = RCLike.re (xStar (x - t • u)) := by
          simp [map_sub, hxStar_val, hxtu, smul_re]
        _ ≤ ‖x - t • u‖ :=
          (RCLike.re_le_norm (xStar (x - t • u))).trans
            (by simpa [hxStar_norm] using xStar.le_opNorm (x - t • u))
    have hq := hquot u hu_norm
    have hdiff_re : RCLike.re ((g - xStar) u) = RCLike.re (g u) - RCLike.re (xStar u) := by simp
    rw [hdiff_re]
    nlinarith
  have hnorm_le : ‖g - xStar‖ ≤ ε / 2 := by
    simpa using StrongDual.re_apply_add_mul_norm_le (f := g - xStar) (x := 0) (r := 1)
      zero_le_one hre_bound
  rw [norm_sub_rev]
  linarith

private lemma isFrechetDifferentiableNorm_of_isUniformlySmoothDualSlice {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hSlice : IsUniformlySmoothDualSlice 𝕜 E) :
    IsFrechetDifferentiableNorm E := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  rw [isFrechetDifferentiableNorm_iff_sphere]
  rw [isUniformlySmoothDualSlice_iff_re] at hSlice
  intro x hx
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  obtain ⟨xStar, _, hxStar_re⟩ := hSlice x hx
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := hxStar_re (ε / 2) (half_pos hε)
  set r : ℝ := min (1 / 2) (δ / 2)
  refine ⟨r, lt_min (by norm_num) (half_pos hδ), fun h hh_ne hh_ball ↦ ?_⟩
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
  have hh_lt_r : ‖h‖ < r := mem_ball_zero_iff.mp hh_ball
  have hh_lt_half : ‖h‖ < 1 / 2 := hh_lt_r.trans_le (min_le_left _ _)
  have hh_lt_δ : ‖h‖ < δ / 2 := hh_lt_r.trans_le (min_le_right _ _)
  have hadd_ge : 1 - ‖h‖ ≤ ‖x + h‖ := by
    have htri := norm_sub_norm_le x (-h)
    rw [sub_neg_eq_add, hx_norm, norm_neg] at htri
    linarith
  have hsub_ge : 1 - ‖h‖ ≤ ‖x - h‖ := by
    have htri := norm_sub_norm_le x h
    rw [hx_norm] at htri
    linarith
  obtain ⟨f₁, hf₁_norm, hf₁_val⟩ := exists_dual_vector 𝕜 (x + h) (by linarith : 0 < ‖x + h‖).ne'
  obtain ⟨f₂, hf₂_norm, hf₂_val⟩ := exists_dual_vector 𝕜 (x - h) (by linarith : 0 < ‖x - h‖).ne'
  have hf₁_re_sum : RCLike.re (f₁ x) + RCLike.re (f₁ h) = ‖x + h‖ := by
    simpa [map_add] using congrArg RCLike.re hf₁_val
  have hf₂_re_sub : RCLike.re (f₂ x) - RCLike.re (f₂ h) = ‖x - h‖ := by
    simpa [map_sub] using congrArg RCLike.re hf₂_val
  have hf₁h_le : RCLike.re (f₁ h) ≤ ‖h‖ :=
    (RCLike.re_le_norm _).trans (by simpa [hf₁_norm] using f₁.le_opNorm h)
  have hf₂h_ge : -‖h‖ ≤ RCLike.re (f₂ h) := by
    have hre_neg := (RCLike.re_le_norm (f₂ (-h))).trans
      (by simpa [hf₂_norm, norm_neg] using f₂.le_opNorm (-h))
    simp only [map_neg] at hre_neg
    linarith
  have hf₁_close : ‖xStar - f₁‖ < ε / 2 :=
    hδ_bound f₁ (mem_closedBall_zero_iff.mpr hf₁_norm.le) (by linarith)
  have hf₂_close : ‖xStar - f₂‖ < ε / 2 :=
    hδ_bound f₂ (mem_closedBall_zero_iff.mpr hf₂_norm.le) (by linarith)
  have hf₁x_le : RCLike.re (f₁ x) ≤ 1 :=
    (RCLike.re_le_norm _).trans (by simpa [hf₁_norm, hx_norm] using f₁.le_opNorm x)
  have hf₂x_le : RCLike.re (f₂ x) ≤ 1 :=
    (RCLike.re_le_norm _).trans (by simpa [hf₂_norm, hx_norm] using f₂.le_opNorm x)
  have hre_diff : RCLike.re (f₁ h) - RCLike.re (f₂ h) ≤ ‖f₁ - f₂‖ * ‖h‖ := by
    simpa using (RCLike.re_le_norm ((f₁ - f₂) h)).trans ((f₁ - f₂).le_opNorm h)
  have hnum_le : ‖x + h‖ + ‖x - h‖ - 2 ≤ ‖f₁ - f₂‖ * ‖h‖ := by linarith
  have hf_diff_lt : ‖f₁ - f₂‖ < ε := by
    have htri := norm_add_le (f₁ - xStar) (xStar - f₂)
    have hsum : (f₁ - xStar) + (xStar - f₂) = f₁ - f₂ := by abel
    rw [hsum, norm_sub_rev f₁ xStar] at htri
    linarith
  have hnonneg : 0 ≤ (‖x + h‖ + ‖x - h‖ - 2) / ‖h‖ := by
    have htri := two_mul_norm_le_norm_add_add_norm_sub x h
    rw [hx_norm, mul_one] at htri
    exact div_nonneg (sub_nonneg.mpr htri) hh_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, div_lt_iff₀ hh_pos]
  nlinarith

/-- **Šmulian's theorem (slice form)**: for any normed space `E` over `𝕜` (`[RCLike 𝕜]`), `E` has a
Fréchet differentiable norm if and only if `E` has uniformly smooth dual slices over `𝕜`. -/
theorem isFrechetDifferentiableNorm_iff_isUniformlySmoothDualSlice {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsFrechetDifferentiableNorm E ↔ IsUniformlySmoothDualSlice 𝕜 E :=
  ⟨isUniformlySmoothDualSlice_of_isFrechetDifferentiableNorm,
    isFrechetDifferentiableNorm_of_isUniformlySmoothDualSlice⟩

/-- **Šmulian's theorem (sequential form)**: for any normed space `E` over `𝕜` (`[RCLike 𝕜]`), `E`
has a Fréchet differentiable norm if and only if `E` satisfies `SatisfiesDualSphereSeqProp 𝕜 E`. -/
theorem isFrechetDifferentiableNorm_iff_satisfiesDualSphereSeqProp {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsFrechetDifferentiableNorm E ↔ SatisfiesDualSphereSeqProp 𝕜 E :=
  isFrechetDifferentiableNorm_iff_isUniformlySmoothDualSlice.trans
    isUniformlySmoothDualSlice_iff_satisfiesDualSphereSeqProp

/-- Three-way equivalence characterizing Fréchet differentiability of the dual norm on
`StrongDual 𝕜 X` for any normed space `X` over `𝕜` (`[RCLike 𝕜]`). -/
theorem frechet_strongDual_tfae {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    List.TFAE
      [IsFrechetDifferentiableNorm (StrongDual 𝕜 X),
        SatisfiesPrimalSphereSeqProp 𝕜 X,
        IsUniformlySmoothDualSlice 𝕜 (StrongDual 𝕜 X)] := by
  tfae_have 1 ↔ 3 := isFrechetDifferentiableNorm_iff_isUniformlySmoothDualSlice
  tfae_have 3 ↔ 2 := isUniformlySmoothDualSlice_strongDual_iff
  tfae_finish

/-- Three-way equivalence characterizing Fréchet differentiability of the dual norm on a complex
Banach space `X`. -/
@[nolint unusedArguments]
theorem frechet_strongDual_complex_tfae (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] :
    List.TFAE
      [IsFrechetDifferentiableNorm (StrongDual ℂ X),
        SatisfiesPrimalSphereSeqProp ℂ X,
        IsUniformlySmoothDualSlice ℂ (StrongDual ℂ X)] :=
  frechet_strongDual_tfae

/-- For a complex Banach space `X`, `StrongDual ℂ X` has a Fréchet differentiable norm if and only
if `X` satisfies `SatisfiesPrimalSphereSeqProp ℂ X`. -/
@[nolint unusedArguments]
theorem isFrechetDifferentiableNorm_strongDual_complex_iff_primalSphereSeq (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    IsFrechetDifferentiableNorm (StrongDual ℂ X) ↔ SatisfiesPrimalSphereSeqProp ℂ X :=
  isFrechetDifferentiableNorm_iff_isUniformlySmoothDualSlice.trans
    isUniformlySmoothDualSlice_strongDual_iff

/-- For a complex Banach space `X`, `StrongDual ℂ X` has a Fréchet differentiable norm if and only
if `StrongDual ℂ X` has uniformly smooth dual slices in its bidual. -/
@[nolint unusedArguments]
theorem isFrechetDifferentiableNorm_strongDual_complex_iff_uniformlySmoothDualSlice (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    IsFrechetDifferentiableNorm (StrongDual ℂ X) ↔
      IsUniformlySmoothDualSlice ℂ (StrongDual ℂ X) :=
  isFrechetDifferentiableNorm_iff_isUniformlySmoothDualSlice

/-! ### 6. Concrete Non-Degenerate Benchmarks and Sharpness Counterexample -/

section Benchmarks

/-- Exponent witness `1 ≤ 3` for the sequence space `Lp ℂ 3 Measure.count`. -/
local instance instFactOneLeThreeENNReal : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- The complex sequence space `Lp ℂ 3 Measure.count` is a complete Banach space. -/
theorem completeSpace_lp_three_count :
    CompleteSpace (MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ)) :=
  inferInstance

private noncomputable def lpThreeBasisVec (k : ℕ) :
    MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ) :=
  MeasureTheory.indicatorConstLp 3 (MeasurableSet.singleton k) (by simp) (1 : ℂ)

private lemma lpThreeBasisVec_apply (k n : ℕ) :
    lpThreeBasisVec k n = if n = k then (1 : ℂ) else 0 := by
  have hae := MeasureTheory.indicatorConstLp_coeFn (p := (3 : ℝ≥0∞))
    (μ := (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))
    (hs := MeasurableSet.singleton k) (hμs := by simp) (c := (1 : ℂ))
  have hpt := (MeasureTheory.Measure.ae_count_iff.mp hae) n
  simpa [lpThreeBasisVec, Set.indicator_apply] using hpt

/-- The complex Banach space `Lp ℂ 3 Measure.count` is infinite-dimensional over `ℂ`. -/
theorem not_finiteDimensional_lp_three_count :
    ¬ FiniteDimensional ℂ
      (MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ)) := by
  have hli : LinearIndependent ℂ lpThreeBasisVec := by
    rw [linearIndependent_iff']
    intro s c hsum k hk
    have hzero_ae :
        (⇑(∑ i ∈ s, c i • lpThreeBasisVec i) : ℕ → ℂ) =ᵐ[MeasureTheory.Measure.count] 0 := by
      rw [hsum]
      exact MeasureTheory.Lp.coeFn_zero ℂ 3 MeasureTheory.Measure.count
    have hsum_ae := MeasureTheory.Lp.coeFn_fun_finsetSum s (fun i ↦ c i • lpThreeBasisVec i)
    have hsmul_ae : ∀ i : ℕ,
        (⇑(c i • lpThreeBasisVec i) : ℕ → ℂ) =ᵐ[MeasureTheory.Measure.count]
          c i • ⇑(lpThreeBasisVec i) :=
      fun i ↦ MeasureTheory.Lp.coeFn_smul (c i) (lpThreeBasisVec i)
    have hval_zero : (∑ i ∈ s, c i • lpThreeBasisVec i) k = 0 :=
      (MeasureTheory.Measure.ae_count_iff.mp hzero_ae) k
    have hval_sum : (∑ i ∈ s, c i • lpThreeBasisVec i) k =
        ∑ i ∈ s, (c i • lpThreeBasisVec i) k := by
      simpa [Finset.sum_apply] using (MeasureTheory.Measure.ae_count_iff.mp hsum_ae) k
    rw [hval_sum] at hval_zero
    have hsimp : (∑ i ∈ s, (c i • lpThreeBasisVec i) k) = c k := by
      calc
        (∑ i ∈ s, (c i • lpThreeBasisVec i) k) = ∑ i ∈ s, c i * lpThreeBasisVec i k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := (MeasureTheory.Measure.ae_count_iff.mp (hsmul_ae i)) k
          simpa using hi
        _ = ∑ i ∈ s, if k = i then c i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [lpThreeBasisVec_apply]
          split_ifs <;> simp
        _ = c k := by simp [hk]
    rwa [hsimp] at hval_zero
  intro hfd
  exact Infinite.not_finite hli.finite

/-- The norm on `Lp ℂ 3 Measure.count` fails the parallelogram identity, confirming that this
benchmark is genuinely non-Hilbert. -/
theorem not_parallelogram_lp_three_count :
    ∃ f g : MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ),
      ‖f + g‖ ^ 2 + ‖f - g‖ ^ 2 ≠ 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  let f := lpThreeBasisVec 0
  let g := lpThreeBasisVec 1
  refine ⟨f, g, ?_⟩
  have hf_norm : ‖f‖ = 1 := by
    simp [f, lpThreeBasisVec, MeasureTheory.norm_indicatorConstLp]
  have hg_norm : ‖g‖ = 1 := by
    simp [g, lpThreeBasisVec, MeasureTheory.norm_indicatorConstLp]
  let pairSet : Finset ℕ := {0, 1}
  have hadd_eq : f + g = MeasureTheory.indicatorConstLp 3
      pairSet.measurableSet (by simp [pairSet]) (1 : ℂ) := by
    apply MeasureTheory.Lp.ext
    refine MeasureTheory.Measure.ae_count_iff.mpr fun n ↦ ?_
    have h1 := (MeasureTheory.Measure.ae_count_iff.mp (MeasureTheory.Lp.coeFn_add f g)) n
    have h2 := (MeasureTheory.Measure.ae_count_iff.mp
      (MeasureTheory.indicatorConstLp_coeFn (p := (3 : ℝ≥0∞))
        (μ := (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))
        (hs := pairSet.measurableSet) (hμs := by simp [pairSet]) (c := (1 : ℂ)))) n
    rw [h1, h2, Pi.add_apply, lpThreeBasisVec_apply, lpThreeBasisVec_apply, Set.indicator_apply]
    by_cases hn0 : n = 0
    · subst hn0; simp [pairSet]
    · by_cases hn1 : n = 1
      · subst hn1; simp [pairSet]
      · simp [pairSet, hn0, hn1]
  have hadd_norm : ‖f + g‖ = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hadd_eq, MeasureTheory.norm_indicatorConstLp (by norm_num) (by simp)]
    have hmeas : (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ).real
        (pairSet : Set ℕ) = 2 := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.count_apply_finset]
      simp [pairSet]
    rw [hmeas]
    norm_num
  have hsub_eq_add : ‖f - g‖ = ‖f + g‖ := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
    congr 1
    refine MeasureTheory.eLpNorm_congr_norm_ae
      (MeasureTheory.Lp.aestronglyMeasurable (f - g))
      (MeasureTheory.Lp.aestronglyMeasurable (f + g))
      (MeasureTheory.Measure.ae_count_iff.mpr fun n ↦ ?_)
    have hs := (MeasureTheory.Measure.ae_count_iff.mp (MeasureTheory.Lp.coeFn_sub f g)) n
    have ha := (MeasureTheory.Measure.ae_count_iff.mp (MeasureTheory.Lp.coeFn_add f g)) n
    rw [hs, ha, Pi.sub_apply, Pi.add_apply, lpThreeBasisVec_apply, lpThreeBasisVec_apply]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hn1 : n = 1
      · subst hn1; simp
      · simp [hn0, hn1]
  have hadd_sq_lt : ‖f + g‖ ^ 2 < 2 := by
    rw [hadd_norm]
    have h23 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [h23]
    calc
      (2 : ℝ) ^ (2 / 3 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [hsub_eq_add, hf_norm, hg_norm]
  linarith

/-- The complex sequence space `Lp ℂ 3 Measure.count` is uniformly convex. -/
theorem uniformConvexSpace_lp_three_count :
    UniformConvexSpace
      (MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ)) :=
  MeasureTheory.Lp.uniformConvexSpace (E := ℂ) (p := 3)
    (μ := (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ)) (by norm_num) (by simp)

/-- The continuous dual of `Lp ℂ 3 Measure.count` is uniformly smooth. -/
theorem isUniformlySmooth_strongDual_lp_three_count :
    NormedSpace.IsUniformlySmooth
      (StrongDual ℂ
        (MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))) := by
  have : UniformConvexSpace
      (MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ)) :=
    uniformConvexSpace_lp_three_count
  exact (NormedSpace.isUniformlySmooth_strongDual_iff (𝕜 := ℂ)
    (E := MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))).mpr
    inferInstance

/-- The continuous dual of `Lp ℂ 3 Measure.count` has a Fréchet differentiable norm. -/
theorem isFrechetDifferentiableNorm_strongDual_lp_three_count :
    IsFrechetDifferentiableNorm
      (StrongDual ℂ
        (MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))) := by
  have : NormedSpace.IsUniformlySmooth
      (StrongDual ℂ
        (MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))) :=
    isUniformlySmooth_strongDual_lp_three_count
  exact IsUniformlySmooth.isFrechetDifferentiableNorm

/-- The continuous dual of `Lp ℂ 3 Measure.count` has uniformly smooth dual slices in its bidual. -/
theorem isUniformlySmoothDualSlice_strongDual_lp_three_count :
    IsUniformlySmoothDualSlice ℂ
      (StrongDual ℂ
        (MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ))) :=
  isFrechetDifferentiableNorm_iff_isUniformlySmoothDualSlice.mp
    isFrechetDifferentiableNorm_strongDual_lp_three_count

/-- `Lp ℂ 3 Measure.count` satisfies the primal sequential unit-sphere property over `ℂ`. -/
theorem satisfiesPrimalSphereSeqProp_lp_three_count :
    SatisfiesPrimalSphereSeqProp ℂ
      (MeasureTheory.Lp ℂ 3 (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ)) :=
  isUniformlySmoothDualSlice_strongDual_iff.mp
    isUniformlySmoothDualSlice_strongDual_lp_three_count

/-- Sharpness witness: the two-dimensional complex `ℓ¹` plane `PiLp 1 (fun _ : Fin 2 ↦ ℂ)` fails
`SatisfiesPrimalSphereSeqProp ℂ`. -/
theorem not_satisfiesPrimalSphereSeqProp_piLp_one_fin_two :
    ¬ SatisfiesPrimalSphereSeqProp ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) := by
  intro hPrimal
  let fLin : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v 0 + v 1
      map_add' := fun u v ↦ by simp [add_add_add_comm]
      map_smul' := fun c v ↦ by simp [mul_add] }
  let aStar : StrongDual ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ)) :=
    fLin.mkContinuous 1 fun v ↦ by
      rw [one_mul, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      exact norm_add_le (v 0) (v 1)
  let e₀ : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 1 ![1, 0]
  let e₁ : PiLp 1 (fun _ : Fin 2 ↦ ℂ) := WithLp.toLp 1 ![0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  have he₁_norm : ‖e₁‖ = 1 := by
    simp [e₁, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
  have haStar_e₀ : aStar e₀ = 1 := by
    change (1 : ℂ) + 0 = 1
    norm_num
  have haStar_e₁ : aStar e₁ = 1 := by
    change (0 : ℂ) + 1 = 1
    norm_num
  have haStar_norm : ‖aStar‖ = 1 := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
    have h := aStar.le_opNorm e₀
    rw [haStar_e₀, he₀_norm, norm_one, mul_one] at h
    exact h
  have hdiff_norm : ‖e₀ - e₁‖ = 2 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [e₀, e₁]
    norm_num
  have hlim := hPrimal (fun _ ↦ e₀) (fun _ ↦ e₁) aStar
    (fun _ ↦ mem_sphere_zero_iff_norm.mpr he₀_norm)
    (fun _ ↦ mem_sphere_zero_iff_norm.mpr he₁_norm)
    (mem_sphere_zero_iff_norm.mpr haStar_norm)
    (by simp [haStar_e₀])
    (by simp [haStar_e₁])
  simp only [hdiff_norm] at hlim
  have h20 : (0 : ℝ) = 2 := tendsto_nhds_unique hlim (tendsto_const_nhds (x := (2 : ℝ)))
  norm_num at h20

/-- Consequently, the dual norm on `StrongDual ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ))` (isometric to
`ℓ^∞_2(ℂ)`) is not Fréchet differentiable. -/
theorem not_isFrechetDifferentiableNorm_strongDual_piLp_one_fin_two :
    ¬ IsFrechetDifferentiableNorm (StrongDual ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ))) :=
  mt (isFrechetDifferentiableNorm_strongDual_complex_iff_primalSphereSeq _).mp
    not_satisfiesPrimalSphereSeqProp_piLp_one_fin_two

/-- Equivalently, `StrongDual ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ))` fails to have uniformly smooth dual
slices in its bidual. -/
theorem not_isUniformlySmoothDualSlice_strongDual_piLp_one_fin_two :
    ¬ IsUniformlySmoothDualSlice ℂ (StrongDual ℂ (PiLp 1 (fun _ : Fin 2 ↦ ℂ))) :=
  mt isUniformlySmoothDualSlice_strongDual_iff.mp
    not_satisfiesPrimalSphereSeqProp_piLp_one_fin_two

end Benchmarks

end Papers.arxiv_2209_02773
