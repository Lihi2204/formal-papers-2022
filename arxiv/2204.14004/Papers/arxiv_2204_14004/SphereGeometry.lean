module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Schnabel, Wolfhard Janke, "A simple
   algorithm for uniform sampling on the surface of a hypersphere", arXiv:2204.14004v2,
   https://arxiv.org/abs/2204.14004v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2204_14004.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.CDF
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Uniform.AddCircle
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Hypersphere Geometry, Recursive Decompositions, and Low-Dimensional Samplers

This module establishes the distributional geometry underlying Schnabel and Janke
(arXiv:2204.14004) under standard Lean axioms:

- Polar decomposition of `uniformBallMeasure` and Beta square-root law (§1.2, §2.2, §2.3).
- Gaussian block splitting, coordinate-drop normalization for odd dimensions (§2, Appendix A),
  the lift and projection theorems (§2.3, Eq. (16)), and the even-dimensional sphere recursion
  (§2.3, Eq. (17)).
- Low-dimensional samplers: 3D coordinate uniformity, sharp polar-method proofs and literal
  disproof of the `2π`-scaled phase on `[0, 2π)` (§1.1), and Marsaglia's methods for
  `n = 3` and `n = 4` (§1.2–1.3).
-/

namespace Papers.arxiv_2204_14004

open Metric Real MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace

public section

/-! ### Private Helpers -/

private theorem nontrivial_euclideanSpace_fin (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨0⟩
  infer_instance

private theorem sphereDirection_smul_of_pos_vec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : sphere (0 : E) 1) {c : ℝ} (hc : 0 < c) (x : E) :
    TauCeti.sphereDirection e (c • x) = TauCeti.sphereDirection e x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact Subtype.ext <| by
      rw [TauCeti.coe_sphereDirection_of_ne_zero e (smul_ne_zero hc.ne' hx),
        TauCeti.coe_sphereDirection_of_ne_zero e hx, NormedSpace.normalize_smul_of_pos hc x]

private theorem ae_ne_zero_stdGaussian (n : ℕ) [NeZero n] :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ≠ 0 := by
  have hpos : ∀ᵐ r ∂chiMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) 1, 0 < r := by
    rw [finrank_euclideanSpace_fin]
    exact ae_pos_chiMeasure (Nat.cast_pos.mpr (NeZero.pos n))
  rw [← stdGaussian_map_norm] at hpos
  filter_upwards [ae_of_ae_map continuous_norm.measurable.aemeasurable hpos] with x hx
  exact norm_pos_iff.mp hx

private theorem ae_ne_zero_uniformBallMeasure (n : ℕ) [NeZero n] :
    ∀ᵐ x ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1, x ≠ 0 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin n
  have hIoo : ∀ᵐ r ∂betaMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) 1,
      r ∈ Set.Ioo (0 : ℝ) 1 := ae_mem_Ioo_betaMeasure _ _
  have hmap : (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1).map (fun x ↦ ‖x‖) =
      betaMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) 1 := by
    simpa using map_norm_sub_div_uniformBallMeasure (E := EuclideanSpace ℝ (Fin n)) 0 one_pos
  rw [← hmap] at hIoo
  filter_upwards [ae_of_ae_map continuous_norm.measurable.aemeasurable hIoo] with x hx
  exact norm_pos_iff.mp hx.1

private theorem sphereLiftPoint_eq_ballLift {d : ℕ}
    (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereLiftPoint y r u = sphereBallLiftPoint (r • (y : EuclideanSpace ℝ (Fin d))) u := by
  rw [sphereLiftPoint_def, sphereBallLiftPoint_def, sphereLiftVec_def]

private theorem measurable_sphereLiftPoint {d : ℕ} :
    Measurable (fun q : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ) ×
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      sphereLiftPoint q.1.1 q.1.2 q.2) := by
  have hfun : (fun q : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ sphereLiftPoint q.1.1 q.1.2 q.2) =
      (fun p : EuclideanSpace ℝ (Fin d) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        sphereBallLiftPoint p.1 p.2) ∘
        fun q ↦ (q.1.2 • (q.1.1 : EuclideanSpace ℝ (Fin d)), q.2) :=
    funext fun q ↦ sphereLiftPoint_eq_ballLift q.1.1 q.1.2 q.2
  rw [hfun]
  exact measurable_sphereBallLiftPoint.comp
    (((measurable_snd.comp measurable_fst).smul
      (continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_fst))).prodMk
      measurable_snd)

private theorem map_prod_rearrange {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (ν₁ : Measure β) (μ₂ : Measure γ) (ν₂ : Measure δ)
    [SFinite ν₁] [SFinite μ₂] [SFinite ν₂] :
    ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
      (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  have h1 := (measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)).map_eq
  have h2 : (μ₁.prod (ν₁.prod (μ₂.prod ν₂))).map
      (Prod.map id MeasurableEquiv.prodAssoc.symm) = μ₁.prod ((ν₁.prod μ₂).prod ν₂) := by
    rw [← Measure.map_prod_map μ₁ _ measurable_id MeasurableEquiv.prodAssoc.symm.measurable,
      Measure.map_id, (measurePreserving_prodAssoc ν₁ μ₂ ν₂).symm.map_eq]
  have h3 : (μ₁.prod ((ν₁.prod μ₂).prod ν₂)).map
      (Prod.map id (Prod.map Prod.swap id)) = μ₁.prod ((μ₂.prod ν₁).prod ν₂) := by
    rw [← Measure.map_prod_map μ₁ _ measurable_id (measurable_swap.prodMap measurable_id),
      Measure.map_id, ← Measure.map_prod_map _ _ measurable_swap measurable_id,
      Measure.prod_swap, Measure.map_id]
  have h4 : (μ₁.prod ((μ₂.prod ν₁).prod ν₂)).map
      (Prod.map id MeasurableEquiv.prodAssoc) = μ₁.prod (μ₂.prod (ν₁.prod ν₂)) := by
    rw [← Measure.map_prod_map μ₁ _ measurable_id MeasurableEquiv.prodAssoc.measurable,
      Measure.map_id, (measurePreserving_prodAssoc μ₂ ν₁ ν₂).map_eq]
  have h5 := (measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂)).symm.map_eq
  rw [← h5, ← h4, ← h3, ← h2, ← h1,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable),
    Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable.comp
        (measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable))
      (measurable_id.prodMap (measurable_swap.prodMap measurable_id)),
    Measure.map_map ((MeasurableEquiv.prodAssoc.symm.measurable.comp
        (measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable)).comp
        (measurable_id.prodMap (measurable_swap.prodMap measurable_id)))
      (measurable_id.prodMap MeasurableEquiv.prodAssoc.symm.measurable),
    Measure.map_map (((MeasurableEquiv.prodAssoc.symm.measurable.comp
        (measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable)).comp
        (measurable_id.prodMap (measurable_swap.prodMap measurable_id))).comp
        (measurable_id.prodMap MeasurableEquiv.prodAssoc.symm.measurable))
      MeasurableEquiv.prodAssoc.measurable]
  rfl

private theorem map_prod_swap_right {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (κ : Measure γ)
    [SFinite ν] [SFinite κ] :
    ((μ.prod ν).prod κ).map (fun q ↦ ((q.1.1, q.2), q.1.2)) = (μ.prod κ).prod ν := by
  have h1 := (measurePreserving_prodAssoc μ ν κ).map_eq
  have h2 : (μ.prod (ν.prod κ)).map (Prod.map id Prod.swap) = μ.prod (κ.prod ν) := by
    rw [← Measure.map_prod_map μ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  have h3 := (measurePreserving_prodAssoc μ κ ν).symm.map_eq
  rw [← h3, ← h2, ← h1,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id.prodMap measurable_swap),
    Measure.map_map
      (MeasurableEquiv.prodAssoc.symm.measurable.comp (measurable_id.prodMap measurable_swap))
      MeasurableEquiv.prodAssoc.measurable]
  rfl

private noncomputable def finOneIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun z := WithLp.toLp 2 (fun _ : Fin 1 ↦ z)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    exact Real.sqrt_sq (norm_nonneg z)

private noncomputable def rot3 :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }

private theorem rot3_apply_0 (v : EuclideanSpace ℝ (Fin 3)) : rot3 v 0 = v 1 := rfl
private theorem rot3_apply_1 (v : EuclideanSpace ℝ (Fin 3)) : rot3 v 1 = v 2 := rfl
private theorem rot3_apply_2 (v : EuclideanSpace ℝ (Fin 3)) : rot3 v 2 = v 0 := rfl

private noncomputable def rot3Sphere :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Subtype.map rot3 fun x hx ↦ by simpa using hx

private theorem coe_rot3Sphere (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (rot3Sphere u : EuclideanSpace ℝ (Fin 3)) = rot3 (u : EuclideanSpace ℝ (Fin 3)) := rfl

private theorem measurable_rot3Sphere : Measurable rot3Sphere :=
  (rot3.continuous.comp continuous_subtype_val).measurable.subtype_mk

private theorem map_rot3Sphere_uniformSphereMeasure :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map rot3Sphere =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) :=
  rot3.map_uniformSphereMeasure

private theorem uniformBallMeasure_real_zero_one :
    uniformBallMeasure (0 : ℝ) 1 = uniformMeasure (-1) 1 := by
  ext s hs
  rw [uniformBallMeasure_apply one_ne_zero s, uniformMeasure_apply]
  have hball : ball (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by ext x; simp [Metric.mem_ball, abs_lt]
  have hinter : volume (ball (0 : ℝ) 1 ∩ s) = volume (s ∩ Set.Ioc (-1 : ℝ) 1) := by
    rw [hball, Set.inter_comm]
    refine le_antisymm
      (measure_mono (Set.inter_subset_inter_right s Set.Ioo_subset_Ioc_self)) ?_
    calc
      volume (s ∩ Set.Ioc (-1 : ℝ) 1)
          ≤ volume ((s ∩ Set.Ioo (-1 : ℝ) 1) ∪ ({1} : Set ℝ)) :=
            measure_mono fun x hx ↦ by
              rcases eq_or_lt_of_le hx.2.2 with rfl | hlt
              · exact Or.inr rfl
              · exact Or.inl ⟨hx.1, hx.2.1, hlt⟩
      _ ≤ volume (s ∩ Set.Ioo (-1 : ℝ) 1) + volume ({1} : Set ℝ) := measure_union_le _ _
      _ = volume (s ∩ Set.Ioo (-1 : ℝ) 1) := by simp
  rw [hinter, hball, Real.volume_Ioo, div_eq_mul_inv, mul_comm]

private theorem map_one_sub_two_mul_uniformMeasure_zero_one :
    (uniformMeasure 0 1).map (fun s : ℝ ↦ 1 - 2 * s) = uniformMeasure (-1) 1 := by
  have _ : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hm : Measurable (fun s : ℝ ↦ 1 - 2 * s) :=
    measurable_const.sub (measurable_const.mul measurable_id)
  have _ : IsProbabilityMeasure ((uniformMeasure 0 1).map (fun s : ℝ ↦ 1 - 2 * s)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [Measure.cdf_map (uniformMeasure 0 1) _ hm.aemeasurable x,
    cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 1) x]
  have hpre : (fun s : ℝ ↦ 1 - 2 * s) ⁻¹' Set.Iic x = Set.Ici ((1 - x) / 2) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpre]
  by_cases hx1 : x ≤ -1
  · simp only [hx1, ↓reduceIte]
    have hsub : Set.Ici ((1 - x) / 2) ∩ Set.Ioc (0 : ℝ) 1 ⊆ {1} := fun s hs ↦ by
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_singleton_iff] at hs ⊢
      linarith
    have hzero : uniformMeasure 0 1 (Set.Ici ((1 - x) / 2)) = 0 := by
      rw [uniformMeasure_apply, measure_mono_null hsub (by simp)]; simp
    simp [Measure.real, hzero]
  · push Not at hx1
    by_cases hx2 : 1 ≤ x
    · simp only [not_le.mpr hx1, ↓reduceIte, hx2]
      have hsup : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ici ((1 - x) / 2) := fun s hs ↦ by
        simp only [Set.mem_Ioc, Set.mem_Ici] at hs ⊢; linarith
      have hone : uniformMeasure 0 1 (Set.Ici ((1 - x) / 2)) = 1 := by
        rw [uniformMeasure_apply, Set.inter_eq_right.mpr hsup, Real.volume_Ioc]; simp
      simp [Measure.real, hone]
    · push Not at hx2
      simp only [not_le.mpr hx1, not_le.mpr hx2, ↓reduceIte]
      rw [Measure.real, uniformMeasure_Ici zero_lt_one (by linarith : (0 : ℝ) ≤ (1 - x) / 2),
        ENNReal.toReal_ofReal (by linarith)]
      ring

/-! ### 1. Polar Decomposition of `uniformBallMeasure` -/

/-- Polar reconstruction of the uniform distribution on the unit ball in `ℝ^n` from an independent
uniform direction on `S^(n-1)` and a `Beta(n, 1)` radius. -/
theorem map_smul_uniformSphereMeasure_prod_betaMeasure (n : ℕ) [NeZero n] :
    ((uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod (betaMeasure (n : ℝ) 1)).map
        (fun p ↦ p.2 • (p.1 : EuclideanSpace ℝ (Fin n))) =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin n
  let e := defaultSpherePoint n
  have hpol : (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin n)) 1).map
      (fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).prod (betaMeasure (n : ℝ) 1) := by
    simpa [finrank_euclideanSpace_fin] using
      map_sphereDirection_prod_uniformBallMeasure e (0 : EuclideanSpace ℝ (Fin n)) one_pos
  have hf : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
      p.2 • (p.1 : EuclideanSpace ℝ (Fin n))) :=
    measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)
  rw [← hpol, Measure.map_map hf ((TauCeti.measurable_sphereDirection e).prodMk
    continuous_norm.measurable)]
  have hid : (fun p : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × ℝ ↦
      p.2 • (p.1 : EuclideanSpace ℝ (Fin n))) ∘ (fun x ↦ (TauCeti.sphereDirection e x, ‖x‖)) =
      id := funext fun x ↦ TauCeti.norm_smul_sphereDirection (e := e) x
  rw [hid, Measure.map_id]

/-- Taking the square root of a `Beta(d / 2, 1)` random variable yields `Beta(d, 1)`. -/
theorem map_sqrt_betaMeasure_half_one {d : ℝ} (hd : 0 < d) :
    (betaMeasure (d / 2) 1).map Real.sqrt = betaMeasure d 1 := by
  have hd2 : 0 < d / 2 := half_pos hd
  have _ : IsProbabilityMeasure (betaMeasure (d / 2) 1) := isProbabilityMeasureBeta hd2 one_pos
  have _ : IsProbabilityMeasure (betaMeasure d 1) := isProbabilityMeasureBeta hd one_pos
  have _ : IsProbabilityMeasure ((betaMeasure (d / 2) 1).map Real.sqrt) :=
    (Measure.isProbabilityMeasure_map_iff Real.continuous_sqrt.measurable.aemeasurable).mpr
      inferInstance
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  have hsqrt : (betaMeasure (d / 2) 1).map Real.sqrt =
      (betaMeasure (d / 2) 1).map (fun y ↦ (1 : ℝ) * √y) := by simp
  rw [hsqrt, Measure.cdf_map_const_mul_sqrt (betaMeasure (d / 2) 1) one_pos x]
  by_cases hx0 : x < 0
  · simp only [hx0, ↓reduceIte]
    symm
    refine Measure.cdf_eq_zero_of_ae_lt _ ?_
    filter_upwards [ae_mem_Ioo_betaMeasure d 1] with y hy; linarith [hy.1]
  · push Not at hx0
    simp only [not_lt.mpr hx0, ↓reduceIte, div_one]
    by_cases hx1 : x ≤ 1
    · rw [cdf_betaMeasure_one_right hd2 ⟨sq_nonneg x, by nlinarith⟩,
        cdf_betaMeasure_one_right hd ⟨hx0, hx1⟩, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx0]
      congr 1; ring
    · push Not at hx1
      have h1 : cdf (betaMeasure (d / 2) 1) (x ^ 2) = 1 :=
        Measure.cdf_eq_one_of_ae_le _ <| by
          filter_upwards [ae_mem_Icc_betaMeasure (d / 2) 1] with y hy; nlinarith [hy.2]
      have h2 : cdf (betaMeasure d 1) x = 1 :=
        Measure.cdf_eq_one_of_ae_le _ <| by
          filter_upwards [ae_mem_Icc_betaMeasure d 1] with y hy; linarith [hy.2]
      rw [h1, h2]

private theorem map_sq_betaMeasure_one {d : ℝ} (hd : 0 < d) :
    (betaMeasure d 1).map (fun r : ℝ ↦ r ^ 2) = betaMeasure (d / 2) 1 := by
  rw [← map_sqrt_betaMeasure_half_one hd,
    Measure.map_map (continuous_pow 2).measurable Real.continuous_sqrt.measurable]
  have hcongr : ((fun r : ℝ ↦ r ^ 2) ∘ Real.sqrt) =ᵐ[betaMeasure (d / 2) 1] id := by
    filter_upwards [ae_mem_Icc_betaMeasure (d / 2) 1] with x hx; exact Real.sq_sqrt hx.1
  rw [Measure.map_congr hcongr, Measure.map_id]

/-- Direction and radius of a uniform point in the unit disk `B_2` are independent with laws
`uniformSphereMeasure` and `Beta(2, 1)`. -/
theorem map_sphereDirection_prod_norm_uniformBallMeasure_two :
    (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun p ↦ (TauCeti.sphereDirection (defaultSpherePoint 2) p, ‖p‖)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod (betaMeasure 2 1) := by
  simpa [finrank_euclideanSpace_fin] using
    map_sphereDirection_prod_uniformBallMeasure (defaultSpherePoint 2)
      (0 : EuclideanSpace ℝ (Fin 2)) one_pos

/-- Direction and squared radius of a uniform point in the unit disk `B_2` are independent with
laws `uniformSphereMeasure` and `Uniform(0, 1)`. -/
theorem map_sphereDirection_prod_sq_norm_uniformBallMeasure_two :
    (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
        (fun p ↦ (TauCeti.sphereDirection (defaultSpherePoint 2) p, ‖p‖ ^ 2)) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod (uniformMeasure 0 1) := by
  have _ : IsProbabilityMeasure (betaMeasure (2 : ℝ) 1) :=
    isProbabilityMeasureBeta (by norm_num) one_pos
  have hsq : (betaMeasure (2 : ℝ) 1).map (fun r : ℝ ↦ r ^ 2) = uniformMeasure 0 1 := by
    rw [map_sq_betaMeasure_one (by norm_num : (0 : ℝ) < 2)]; norm_num [betaMeasure_one_one]
  have hmap := congrArg (Measure.map (Prod.map id (fun r : ℝ ↦ r ^ 2)))
    map_sphereDirection_prod_norm_uniformBallMeasure_two
  rw [Measure.map_map (measurable_id.prodMap (continuous_pow 2).measurable)
      ((TauCeti.measurable_sphereDirection _).prodMk continuous_norm.measurable),
    ← Measure.map_prod_map _ _ measurable_id (continuous_pow 2).measurable,
    Measure.map_id, hsq] at hmap
  exact hmap

/-! ### 2. Gaussian Split, Coordinate-Drop Normalization, Lift, Projection, and Recursion -/

/-- Concatenating independent standard Gaussians in `ℝ^d` and `ℝ^k` yields a standard Gaussian
in `ℝ^(d + k)`. -/
theorem map_appendVec_stdGaussian (d k : ℕ) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin k)))).map (fun p ↦ appendVec p.1 p.2) =
      stdGaussian (EuclideanSpace ℝ (Fin (d + k))) := by
  have _ : IsProbabilityMeasure (((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin k)))).map (fun p ↦ appendVec p.1 p.2)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_appendVec.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  funext t
  rw [charFun_apply, charFun_stdGaussian]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin (d + k)) ↦
      Complex.exp ((⟪z, t⟫ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  rw [integral_map measurable_appendVec.aemeasurable hcont.aestronglyMeasurable]
  have hinner : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k),
      ⟪appendVec p.1 p.2, t⟫ = ⟪p.1, projFirst d k t⟫ + ⟪p.2, projLast d k t⟫ := fun p ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp
  have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
      Complex.exp ((⟪appendVec p.1 p.2, t⟫ : ℂ) * Complex.I)) =
      fun p ↦ Complex.exp ((⟪p.1, projFirst d k t⟫ : ℂ) * Complex.I) *
        Complex.exp ((⟪p.2, projLast d k t⟫ : ℂ) * Complex.I) :=
    funext fun p ↦ by rw [hinner p, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hfun, integral_prod_mul (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪x, projFirst d k t⟫ : ℂ) * Complex.I))
      (fun y : EuclideanSpace ℝ (Fin k) ↦
        Complex.exp ((⟪y, projLast d k t⟫ : ℂ) * Complex.I)),
    ← charFun_apply, ← charFun_apply,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hnorm : ‖projFirst d k t‖ ^ 2 + ‖projLast d k t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← norm_sq_appendVec, appendVec_projFirst_projLast]
  have hnormC : (‖projFirst d k t‖ : ℂ) ^ 2 + (‖projLast d k t‖ : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  linear_combination -(hnormC / 2)

private theorem map_dropCoord_stdGaussian {n : ℕ} (k : Fin (n + 1)) :
    (stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))).map (dropCoord k) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have _ : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))).map
      (dropCoord k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_dropCoord k).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  funext t
  let t' : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (k.insertNth 0 t.ofLp)
  have hinner : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), ⟪dropCoord k x, t⟫ = ⟪x, t'⟫ := fun x ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succAbove _ k]
    have h0 : ⟪x k, t' k⟫ = 0 := by simp [t']
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [t']
  have hnorm : ‖t'‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
    simp [t']
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp ((⟪z, t⟫ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)
  rw [charFun_apply, integral_map (measurable_dropCoord k).aemeasurable hcont.aestronglyMeasurable]
  simp_rw [hinner]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian]
  congr 1
  have hnormC : (‖t'‖ : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 := by exact_mod_cast hnorm
  rw [hnormC]

/-- Dropping one coordinate from a uniform point on `S^n ⊂ ℝ^(n + 1)` and renormalizing produces
a uniform point on `S^(n - 1) ⊂ ℝ^n`. -/
theorem map_sphereDirection_dropCoord_uniformSphereMeasure {n : ℕ} [NeZero n] (k : Fin (n + 1)) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          TauCeti.sphereDirection (defaultSpherePoint n)
            (dropCoord k (u : EuclideanSpace ℝ (Fin (n + 1))))) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin n
  have hf : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
      TauCeti.sphereDirection (defaultSpherePoint n)
        (dropCoord k (u : EuclideanSpace ℝ (Fin (n + 1))))) :=
    (TauCeti.measurable_sphereDirection _).comp
      ((measurable_dropCoord k).comp continuous_subtype_val.measurable)
  rw [← stdGaussian_map_sphereDirection (defaultSpherePoint (n + 1)),
    Measure.map_map hf (TauCeti.measurable_sphereDirection _)]
  have hcongr :
      ((fun u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          TauCeti.sphereDirection (defaultSpherePoint n)
            (dropCoord k (u : EuclideanSpace ℝ (Fin (n + 1))))) ∘
        TauCeti.sphereDirection (defaultSpherePoint (n + 1)))
        =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin (n + 1)))]
      (TauCeti.sphereDirection (defaultSpherePoint n) ∘ dropCoord k) := by
    filter_upwards [ae_ne_zero_stdGaussian (n + 1)] with x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hdir : (TauCeti.sphereDirection (defaultSpherePoint (n + 1)) x :
        EuclideanSpace ℝ (Fin (n + 1))) = ‖x‖⁻¹ • x := by
      have hsm := TauCeti.norm_smul_sphereDirection (e := defaultSpherePoint (n + 1)) x
      calc
        (TauCeti.sphereDirection (defaultSpherePoint (n + 1)) x :
            EuclideanSpace ℝ (Fin (n + 1)))
            = ‖x‖⁻¹ • (‖x‖ • (TauCeti.sphereDirection (defaultSpherePoint (n + 1)) x :
                EuclideanSpace ℝ (Fin (n + 1)))) := by
              rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
        _ = ‖x‖⁻¹ • x := by rw [hsm]
    have hdrop : dropCoord k (‖x‖⁻¹ • x) = ‖x‖⁻¹ • dropCoord k x := by ext i; simp
    simp only [Function.comp_apply]
    rw [hdir, hdrop, sphereDirection_smul_of_pos_vec _ (inv_pos.mpr hr)]
  rw [Measure.map_congr hcongr,
    ← Measure.map_map (TauCeti.measurable_sphereDirection _) (measurable_dropCoord k),
    map_dropCoord_stdGaussian k, stdGaussian_map_sphereDirection]

private theorem map_chi_prod_chi_radial (d : ℕ) [NeZero d] :
    ((chiMeasure (d : ℝ) 1).prod (chiMeasure 2 1)).map
        (fun r : ℝ × ℝ ↦ √(r.1 ^ 2 / (r.1 ^ 2 + r.2 ^ 2))) =
      betaMeasure (d : ℝ) 1 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have _ : IsProbabilityMeasure (chiMeasure (d : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure hd.le one_pos
  have _ : IsProbabilityMeasure (chiMeasure 2 1) :=
    isProbabilityMeasure_chiMeasure (by norm_num) one_pos
  have hsq_d : (chiMeasure (d : ℝ) 1).map (fun x : ℝ ↦ x ^ 2) =
      gammaMeasure ((d : ℝ) / 2) (1 / 2) := by
    rw [chiMeasure_map_sq one_pos]; simp [chiSquaredMeasure_eq_gammaMeasure hd]
  have hsq_2 : (chiMeasure 2 1).map (fun x : ℝ ↦ x ^ 2) = gammaMeasure 1 (1 / 2) := by
    rw [chiMeasure_map_sq one_pos]
    simp [chiSquaredMeasure_eq_gammaMeasure (by norm_num : (0 : ℝ) < 2)]
  have hprod : ((chiMeasure (d : ℝ) 1).prod (chiMeasure 2 1)).map
      (fun r : ℝ × ℝ ↦ (r.1 ^ 2, r.2 ^ 2)) =
      (gammaMeasure ((d : ℝ) / 2) (1 / 2)).prod (gammaMeasure 1 (1 / 2)) := by
    rw [← hsq_d, ← hsq_2, Measure.map_prod_map _ _
      (continuous_pow 2).measurable (continuous_pow 2).measurable]
    rfl
  have hdiv_m : Measurable (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) :=
    measurable_fst.div (measurable_fst.add measurable_snd)
  have hsq_m : Measurable (fun r : ℝ × ℝ ↦ (r.1 ^ 2, r.2 ^ 2)) :=
    ((continuous_pow 2).measurable.comp measurable_fst).prodMk
      ((continuous_pow 2).measurable.comp measurable_snd)
  have hbeta : ((chiMeasure (d : ℝ) 1).prod (chiMeasure 2 1)).map
      (fun r : ℝ × ℝ ↦ r.1 ^ 2 / (r.1 ^ 2 + r.2 ^ 2)) = betaMeasure ((d : ℝ) / 2) 1 := by
    rw [← map_div_add_gammaMeasure (half_pos hd) one_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← hprod, Measure.map_map hdiv_m hsq_m]
    rfl
  have hrat_m : Measurable (fun r : ℝ × ℝ ↦ r.1 ^ 2 / (r.1 ^ 2 + r.2 ^ 2)) :=
    hdiv_m.comp hsq_m
  rw [← map_sqrt_betaMeasure_half_one hd, ← hbeta,
    Measure.map_map Real.continuous_sqrt.measurable hrat_m]
  rfl

/-- Lift theorem: combining independent `y ~ S^(d-1)`, `r ~ Beta(d, 1)`, and `u ~ S^1` via
`(r • y, √(1 - r²) • u)` produces a uniform point on `S^(d+1) ⊂ ℝ^(d+2)`. -/
theorem map_sphereLiftPoint_prod (d : ℕ) [NeZero d] :
    (((uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).prod (betaMeasure (d : ℝ) 1)).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))).map
        (fun q ↦ sphereLiftPoint q.1.1 q.1.2 q.2) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2))) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have _ : IsProbabilityMeasure (chiMeasure (d : ℝ) 1) :=
    isProbabilityMeasure_chiMeasure hd.le one_pos
  have _ : IsProbabilityMeasure (chiMeasure 2 1) :=
    isProbabilityMeasure_chiMeasure (by norm_num) one_pos
  have _ : IsProbabilityMeasure (betaMeasure (d : ℝ) 1) := isProbabilityMeasureBeta hd one_pos
  let μd := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μ2 := stdGaussian (EuclideanSpace ℝ (Fin 2))
  let σd := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let σ2 := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let χd := chiMeasure (d : ℝ) 1
  let χ2 := chiMeasure 2 1
  let ed := defaultSpherePoint d
  let e2 := defaultSpherePoint 2
  let es := defaultSpherePoint (d + 2)
  let ψd : EuclideanSpace ℝ (Fin d) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ :=
    fun x ↦ (TauCeti.sphereDirection ed x, ‖x‖)
  let ψ2 : EuclideanSpace ℝ (Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ :=
    fun y ↦ (TauCeti.sphereDirection e2 y, ‖y‖)
  have hpol_d : μd.map ψd = σd.prod χd := by
    simpa [μd, σd, χd, ψd, finrank_euclideanSpace_fin] using
      stdGaussian_map_sphereDirection_prod_norm ed
  have hpol_2 : μ2.map ψ2 = σ2.prod χ2 := by
    simpa [μ2, σ2, χ2, ψ2, finrank_euclideanSpace_fin] using
      stdGaussian_map_sphereDirection_prod_norm e2
  have hψ_d : Measurable ψd :=
    (TauCeti.measurable_sphereDirection ed).prodMk continuous_norm.measurable
  have hψ_2 : Measurable ψ2 :=
    (TauCeti.measurable_sphereDirection e2).prodMk continuous_norm.measurable
  have hrad_m : Measurable (fun r : ℝ × ℝ ↦ √(r.1 ^ 2 / (r.1 ^ 2 + r.2 ^ 2))) :=
    Real.continuous_sqrt.measurable.comp
      (((continuous_pow 2).measurable.comp measurable_fst).div
        (((continuous_pow 2).measurable.comp measurable_fst).add
          ((continuous_pow 2).measurable.comp measurable_snd)))
  have hstep1 : (μd.prod μ2).map (Prod.map ψd ψ2) = (σd.prod χd).prod (σ2.prod χ2) := by
    rw [← hpol_d, ← hpol_2, Measure.map_prod_map μd μ2 hψ_d hψ_2]
  have hstep2 : ((σd.prod σ2).prod (χd.prod χ2)).map
      (Prod.map id (fun r : ℝ × ℝ ↦ √(r.1 ^ 2 / (r.1 ^ 2 + r.2 ^ 2)))) =
      (σd.prod σ2).prod (betaMeasure (d : ℝ) 1) := by
    rw [← Measure.map_prod_map _ _ measurable_id hrad_m, Measure.map_id,
      map_chi_prod_chi_radial d]
  have hrearr1_m : Measurable
      (fun q : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ) ×
          (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) ↦
        ((q.1.1, q.2.1), (q.1.2, q.2.2))) :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have hrearr2_m : Measurable
      (fun q : (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ℝ ↦
        ((q.1.1, q.2), q.1.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  let Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 2) →
      (sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ) ×
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun p ↦ ((TauCeti.sphereDirection ed p.1, √(‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))),
      TauCeti.sphereDirection e2 p.2)
  have hΦ_m : Measurable Φ :=
    ((TauCeti.measurable_sphereDirection ed).comp measurable_fst |>.prodMk
      (hrad_m.comp ((continuous_norm.measurable.comp measurable_fst).prodMk
        (continuous_norm.measurable.comp measurable_snd)))).prodMk
      ((TauCeti.measurable_sphereDirection e2).comp measurable_snd)
  have hlaw : (μd.prod μ2).map Φ = (σd.prod (betaMeasure (d : ℝ) 1)).prod σ2 := by
    rw [← map_prod_swap_right σd σ2 (betaMeasure (d : ℝ) 1), ← hstep2,
      ← map_prod_rearrange σd χd σ2 χ2, ← hstep1,
      Measure.map_map hrearr2_m (measurable_id.prodMap hrad_m),
      Measure.map_map (hrearr2_m.comp (measurable_id.prodMap hrad_m)) hrearr1_m,
      Measure.map_map ((hrearr2_m.comp (measurable_id.prodMap hrad_m)).comp hrearr1_m)
        (hψ_d.prodMap hψ_2)]
    rfl
  rw [← hlaw, Measure.map_map measurable_sphereLiftPoint hΦ_m]
  have hcongr :
      ((fun q ↦ sphereLiftPoint q.1.1 q.1.2 q.2) ∘ Φ) =ᵐ[μd.prod μ2]
      (TauCeti.sphereDirection es ∘ fun p ↦ appendVec p.1 p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_ne_zero_stdGaussian d),
      Measure.quasiMeasurePreserving_snd.ae (ae_ne_zero_stdGaussian 2)] with p hp1 hp2
    have h1 : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
    have h2 : 0 < ‖p.2‖ := norm_pos_iff.mpr hp2
    have hsum : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by positivity
    let R : ℝ := √(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr hsum
    have hr : √(‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) = ‖p.1‖ / R := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h1.le]
    have hrc : √(1 - (√(‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) ^ 2) = ‖p.2‖ / R := by
      have hr2 : 1 - (√(‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) ^ 2 =
          ‖p.2‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) hsum.le)]; field_simp [hsum.ne']; ring
      rw [hr2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h2.le]
    have hvec : sphereLiftVec (TauCeti.sphereDirection ed p.1)
        (√(‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))) (TauCeti.sphereDirection e2 p.2) =
        R⁻¹ • appendVec p.1 p.2 := by
      rw [sphereLiftVec_eq_appendVec, hrc, hr, div_eq_inv_mul, div_eq_inv_mul, mul_smul,
        mul_smul, TauCeti.norm_smul_sphereDirection, TauCeti.norm_smul_sphereDirection]
      ext i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp
    simp only [Function.comp_apply, Φ]
    rw [sphereLiftPoint_def, hvec, sphereDirection_smul_of_pos_vec es (inv_pos.mpr hR)]
  rw [Measure.map_congr hcongr,
    ← Measure.map_map (TauCeti.measurable_sphereDirection es) measurable_appendVec,
    map_appendVec_stdGaussian d 2, stdGaussian_map_sphereDirection]

/-- Ball-lift theorem: combining independent `b ~ B_d` and `u ~ S^1` via
`(b, √(1 - ‖b‖²) • u)` produces a uniform point on `S^(d+1) ⊂ ℝ^(d+2)`. -/
theorem map_sphereBallLiftPoint_prod (d : ℕ) [NeZero d] :
    ((uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))).map
        (fun q ↦ sphereBallLiftPoint q.1 q.2) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2))) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have _ : IsProbabilityMeasure (betaMeasure (d : ℝ) 1) :=
    isProbabilityMeasureBeta (Nat.cast_pos.mpr (NeZero.pos d)) one_pos
  have hsmul : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) :=
    measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)
  rw [← map_smul_uniformSphereMeasure_prod_betaMeasure d,
    ← Measure.map_id (μ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))),
    Measure.map_prod_map _ _ hsmul measurable_id,
    Measure.map_map measurable_sphereBallLiftPoint (hsmul.prodMap measurable_id)]
  have hfun : ((fun p : EuclideanSpace ℝ (Fin d) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      sphereBallLiftPoint p.1 p.2) ∘
      Prod.map (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
        p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) id) =
      fun q ↦ sphereLiftPoint q.1.1 q.1.2 q.2 :=
    funext fun q ↦ (sphereLiftPoint_eq_ballLift q.1.1 q.1.2 q.2).symm
  rw [hfun]
  exact map_sphereLiftPoint_prod d

/-- Projection theorem: projecting a uniform point on `S^(d+1) ⊂ ℝ^(d+2)` onto its first `d`
coordinates yields the uniform distribution on the unit ball `B_d`. -/
theorem map_projFirst_uniformSphereMeasure_eq_uniformBallMeasure (d : ℕ) [NeZero d] :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 2)))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
          projFirst d 2 (u : EuclideanSpace ℝ (Fin (d + 2)))) =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hproj_m : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
      projFirst d 2 (u : EuclideanSpace ℝ (Fin (d + 2)))) :=
    (measurable_projFirst d 2).comp continuous_subtype_val.measurable
  rw [← map_sphereBallLiftPoint_prod d, Measure.map_map hproj_m measurable_sphereBallLiftPoint]
  have hcongr :
      ((fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
          projFirst d 2 (u : EuclideanSpace ℝ (Fin (d + 2)))) ∘
        fun q : EuclideanSpace ℝ (Fin d) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          sphereBallLiftPoint q.1 q.2)
        =ᵐ[(uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1).prod
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))] Prod.fst := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin d)) 1)] with q hq
    have hq' : ‖q.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
    simp only [Function.comp_apply, sphereBallLiftPoint_def]
    rw [coe_sphereDirection_of_norm_eq_one _ (norm_sphereBallLiftVec_eq_one hq' q.2),
      sphereBallLiftVec_def, projFirst_appendVec]
  rw [Measure.map_congr hcongr, Measure.map_fst_prod, measure_univ, one_smul]

private theorem norm_sphereRecursionVec_eq_one :
    ∀ {m : ℕ} (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {r : Fin m → ℝ},
      (∀ j, |r j| ≤ 1) → ‖sphereRecursionVec u r‖ = 1
  | 0, u, r, _ => by
    have heq : sphereRecursionVec u r = (u 0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [sphereRecursionVec_zero]; ext j; fin_cases j <;> simp [pairBlock_apply]
    rw [heq]; simp
  | m + 1, u, r, hr => by
    have hih : ‖sphereRecursionVec (Fin.init u) (Fin.init r)‖ = 1 :=
      norm_sphereRecursionVec_eq_one (Fin.init u) (fun j ↦ hr j.castSucc)
    have h1 : 0 ≤ 1 - (r (Fin.last m)) ^ 2 := by nlinarith [abs_le.mp (hr (Fin.last m))]
    have hu : ‖(u (Fin.last (m + 1)) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
    have hnsq : ‖sphereRecursionVec u r‖ ^ 2 = 1 := by
      rw [sphereRecursionVec_succ, norm_sq_appendVec, norm_smul, norm_smul, hih, hu,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt h1]
      ring
    nlinarith [norm_nonneg (sphereRecursionVec u r)]

private theorem map_pi_split_last {k : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin (k + 1) → Measure α) [∀ i, SigmaFinite (μ i)] :
    (Measure.pi μ).map (fun x : Fin (k + 1) → α ↦ (Fin.init x, x (Fin.last k))) =
      (Measure.pi fun i : Fin k ↦ μ i.castSucc).prod (μ (Fin.last k)) := by
  have h2 := congrArg (Measure.map Prod.swap)
    (measurePreserving_piFinSuccAbove μ (Fin.last k)).map_eq
  have hm : Measurable (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α)
      (Fin.last k))) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) (Fin.last k)).measurable
  rw [Measure.prod_swap, Measure.map_map measurable_swap hm] at h2
  have hfun : (Prod.swap ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α)
      (Fin.last k))) = fun x : Fin (k + 1) → α ↦ (Fin.init x, x (Fin.last k)) := by
    funext x; ext i
    · change x ((Fin.last k).succAbove i) = x i.castSucc; simp [Fin.succAbove_last]
    · rfl
  have hpi : (Measure.pi fun i : Fin k ↦ μ ((Fin.last k).succAbove i)) =
      Measure.pi fun i : Fin k ↦ μ i.castSucc := by
    congr 1; funext i; simp [Fin.succAbove_last]
  rw [hfun, hpi] at h2
  exact h2

/-- Even-dimensional sphere recursion theorem: combining `m + 1` independent uniform circle
points with independent radii `r_j ~ Beta(2(j + 1), 1)` produces a uniform point on
`S^(2m + 1) ⊂ ℝ^(2(m + 1))`. -/
theorem map_sphereRecursionPoint (m : ℕ) :
    ((Measure.pi fun _ : Fin (m + 1) ↦
          uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).prod
        (Measure.pi fun j : Fin m ↦
          betaMeasure (2 * ((j : ℕ) + 1 : ℝ)) 1)).map
        (fun q ↦ sphereRecursionPoint q.1 q.2) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1)))) := by
  induction m with
  | zero =>
    have _ : ∀ j : Fin 0, IsProbabilityMeasure (betaMeasure (2 * ((j : ℕ) + 1 : ℝ)) 1) :=
      fun j ↦ j.elim0
    have hrec : ∀ q : (Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin 0 → ℝ),
        sphereRecursionPoint q.1 q.2 = q.1 0 := fun q ↦ by
      have hvec : sphereRecursionVec q.1 q.2 = (q.1 0 : EuclideanSpace ℝ (Fin 2)) := by
        rw [sphereRecursionVec_zero]; ext j; fin_cases j <;> simp [pairBlock_apply]
      rw [sphereRecursionPoint_def, hvec, TauCeti.sphereDirection_coe]
    simp_rw [hrec]
    have hcomp : (fun q : (Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin 0 → ℝ) ↦
        q.1 0) = (Function.eval 0) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) 0).map_eq
  | succ m ih =>
    let σ2 := uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
    let β : Fin (m + 1) → Measure ℝ := fun j ↦ betaMeasure (2 * ((j : ℕ) + 1 : ℝ)) 1
    have hβ_prob : ∀ j : Fin (m + 1), IsProbabilityMeasure (β j) := fun j ↦
      isProbabilityMeasureBeta (by positivity) one_pos
    have _ : ∀ j : Fin m, IsProbabilityMeasure (β j.castSucc) := fun j ↦ hβ_prob j.castSucc
    let πu_next := Measure.pi (fun _ : Fin (m + 2) ↦ σ2)
    let πu := Measure.pi (fun _ : Fin (m + 1) ↦ σ2)
    let πr_next := Measure.pi β
    let πr := Measure.pi (fun j : Fin m ↦ β j.castSucc)
    let fu : (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun u ↦ (Fin.init u, u (Fin.last (m + 1)))
    let fr : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ := fun r ↦ (Fin.init r, r (Fin.last m))
    have hβ_last : β (Fin.last m) = betaMeasure ((2 * (m + 1) : ℕ) : ℝ) 1 := by
      simp only [β, Fin.val_last]; push_cast; ring_nf
    have hmu : Measurable fu :=
      (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc).prodMk
        (measurable_pi_apply (Fin.last (m + 1)))
    have hmr : Measurable fr :=
      (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc).prodMk
        (measurable_pi_apply (Fin.last m))
    have hprod1 : (πu_next.prod πr_next).map (Prod.map fu fr) =
        (πu.prod σ2).prod (πr.prod (β (Fin.last m))) := by
      rw [← map_pi_split_last (fun _ : Fin (m + 2) ↦ σ2), ← map_pi_split_last β,
        Measure.map_prod_map πu_next πr_next hmu hmr]
    have hrearr1_m : Measurable
        (fun q : ((Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
            sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ((Fin m → ℝ) × ℝ) ↦
          ((q.1.1, q.2.1), (q.1.2, q.2.2))) :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have hswap2_m : Measurable
        (fun q : ((Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin m → ℝ)) ×
            (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) ↦
          ((q.1, q.2.2), q.2.1)) :=
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp measurable_snd)
    have hswap2 : ((πu.prod πr).prod (σ2.prod (β (Fin.last m)))).map
        (fun q ↦ ((q.1, q.2.2), q.2.1)) =
        ((πu.prod πr).prod (β (Fin.last m))).prod σ2 := by
      have ha : ((πu.prod πr).prod (σ2.prod (β (Fin.last m)))).map
          (Prod.map id Prod.swap) = (πu.prod πr).prod ((β (Fin.last m)).prod σ2) := by
        rw [← Measure.map_prod_map _ _ measurable_id measurable_swap,
          Measure.map_id, Measure.prod_swap]
      rw [← (measurePreserving_prodAssoc (πu.prod πr) (β (Fin.last m)) σ2).symm.map_eq, ← ha,
        Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          (measurable_id.prodMap measurable_swap)]
      rfl
    let stepFn : (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin (m + 1) → ℝ) →
        (((Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin m → ℝ)) × ℝ) ×
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      fun q ↦ (((Fin.init q.1, Fin.init q.2), q.2 (Fin.last m)), q.1 (Fin.last (m + 1)))
    have hcomb : (πu_next.prod πr_next).map stepFn =
        ((πu.prod πr).prod (β (Fin.last m))).prod σ2 := by
      rw [← hswap2, ← map_prod_rearrange πu σ2 πr (β (Fin.last m)), ← hprod1,
        Measure.map_map hswap2_m hrearr1_m,
        Measure.map_map (hswap2_m.comp hrearr1_m) (hmu.prodMap hmr)]
      rfl
    have hrec_map : (((πu.prod πr).prod (β (Fin.last m))).prod σ2).map
        (Prod.map (Prod.map (fun q ↦ sphereRecursionPoint q.1 q.2) id) id) =
        ((uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1))))).prod
          (betaMeasure ((2 * (m + 1) : ℕ) : ℝ) 1)).prod σ2 := by
      rw [← Measure.map_prod_map _ _ (measurable_sphereRecursionPoint.prodMap measurable_id)
          measurable_id,
        ← Measure.map_prod_map _ _ measurable_sphereRecursionPoint measurable_id,
        Measure.map_id, Measure.map_id, hβ_last]
      have hπr_eq : πr = Measure.pi (fun j : Fin m ↦ betaMeasure (2 * ((j : ℕ) + 1 : ℝ)) 1) := rfl
      rw [hπr_eq, ih]
    have hstep_m : Measurable stepFn :=
      (((Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        (Measurable.of_eval fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_snd)).prodMk
        ((measurable_pi_apply (Fin.last m)).comp measurable_snd)).prodMk
        ((measurable_pi_apply (Fin.last (m + 1))).comp measurable_fst)
    have hlift : (((uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1))))).prod
        (betaMeasure ((2 * (m + 1) : ℕ) : ℝ) 1)).prod σ2).map
        (fun q ↦ sphereLiftPoint q.1.1 q.1.2 q.2) =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (m + 1 + 1)))) :=
      map_sphereLiftPoint_prod (2 * (m + 1))
    rw [← hlift, ← hrec_map, ← hcomb,
      Measure.map_map measurable_sphereLiftPoint
        ((measurable_sphereRecursionPoint.prodMap measurable_id).prodMap measurable_id),
      Measure.map_map
        (measurable_sphereLiftPoint.comp
          ((measurable_sphereRecursionPoint.prodMap measurable_id).prodMap measurable_id))
        hstep_m]
    have hae_r : ∀ᵐ r ∂πr_next, ∀ j : Fin (m + 1), |r j| ≤ 1 := by
      rw [ae_all_iff]
      intro j
      have hj : ∀ᵐ x ∂β j, x ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_betaMeasure _ _
      rw [← (measurePreserving_eval β j).map_eq] at hj
      filter_upwards [ae_of_ae_map (measurable_pi_apply j).aemeasurable hj] with r hr
      exact abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_r] with q hqr
    have hcoe : (sphereRecursionPoint (Fin.init q.1) (Fin.init q.2) :
        EuclideanSpace ℝ (Fin (2 * (m + 1)))) =
        sphereRecursionVec (Fin.init q.1) (Fin.init q.2) := by
      rw [sphereRecursionPoint_def]
      exact coe_sphereDirection_of_norm_eq_one _
        (norm_sphereRecursionVec_eq_one (Fin.init q.1) fun j ↦ hqr j.castSucc)
    simp only [Function.comp_apply, Prod.map_apply, id_eq, stepFn]
    apply Subtype.ext
    rw [sphereRecursionPoint_def, sphereLiftPoint_def,
      coe_sphereDirection_of_norm_eq_one _ (norm_sphereRecursionVec_eq_one q.1 hqr),
      coe_sphereDirection_of_norm_eq_one _ (norm_sphereLiftVec_eq_one _ (hqr (Fin.last m)) _),
      sphereLiftVec_eq_appendVec, sphereRecursionVec_succ, hcoe]

/-! ### 3. Section 1.1–1.3 Low-Dimensional Samplers and Polar Disproof -/

/-- Each coordinate of a uniform point on `S^2 ⊂ ℝ^3` is uniformly distributed on `[-1, 1]`. -/
theorem map_eval_uniformSphereMeasure_three (i : Fin 3) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          (u : EuclideanSpace ℝ (Fin 3)) i) =
      uniformMeasure (-1) 1 := by
  rw [map_eval_uniformSphereMeasure i]
  have hcard : ((Fintype.card (Fin 3) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hcard, betaMeasure_one_one]
  have haff := map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1)
  have hfun : (fun x : ℝ ↦ (-1 : ℝ) + (1 - (-1 : ℝ)) * x) = fun x : ℝ ↦ -1 + 2 * x :=
    funext fun x ↦ by ring
  rw [hfun] at haff
  exact haff

/-- Sharp repair of the 3D polar method: with `z ~ Uniform(-1, 1)` and `φ ~ Uniform(0, 2π)`,
`(cos φ √(1 - z²), sin φ √(1 - z²), z)` is uniform on `S^2`. -/
theorem map_polarPoint_uniform :
    ((uniformMeasure (-1) 1).prod (uniformMeasure 0 (2 * Real.pi))).map
        (fun p ↦ polarPoint p.1 p.2) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  have _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have _ : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have _ : IsProbabilityMeasure (uniformMeasure 0 (2 * Real.pi)) :=
    isProbabilityMeasure_uniformMeasure (by positivity)
  have hball1 : (uniformMeasure (-1) 1).map finOneIso =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [← uniformBallMeasure_real_zero_one]; simpa using finOneIso.map_uniformBallMeasure (0 : ℝ) 1
  have hcirc : (uniformMeasure 0 (2 * Real.pi)).map
      (fun φ : ℝ ↦ TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * Real.pi))) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    have hcoe : (uniformMeasure 0 (2 * Real.pi)).map ((↑) : ℝ → AddCircle (2 * Real.pi)) =
        AddCircle.haarAddCircle := by simpa using map_coe_uniformMeasure (T := 2 * Real.pi) 0
    rw [← map_circleSphereHomeomorph_haarAddCircle, ← hcoe,
      Measure.map_map TauCeti.circleSphereHomeomorph.continuous.measurable AddCircle.measurable_mk']
    rfl
  have hcirc_m : Measurable
      (fun φ : ℝ ↦ TauCeti.circleSphereHomeomorph (φ : AddCircle (2 * Real.pi))) :=
    TauCeti.circleSphereHomeomorph.continuous.measurable.comp AddCircle.measurable_mk'
  have hlifted : ((uniformMeasure (-1) 1).prod (uniformMeasure 0 (2 * Real.pi))).map
      (fun p ↦ rot3Sphere
        (sphereBallLiftPoint (finOneIso p.1)
          (TauCeti.circleSphereHomeomorph (p.2 : AddCircle (2 * Real.pi))))) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
    rw [← map_rot3Sphere_uniformSphereMeasure, ← map_sphereBallLiftPoint_prod 1, ← hball1,
      ← hcirc, Measure.map_prod_map _ _ finOneIso.continuous.measurable hcirc_m,
      Measure.map_map measurable_rot3Sphere measurable_sphereBallLiftPoint,
      Measure.map_map (measurable_rot3Sphere.comp measurable_sphereBallLiftPoint)
        (finOneIso.continuous.measurable.prodMap hcirc_m)]
    rfl
  rw [← hlifted]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_mem_Ioc_uniformMeasure (a := -1) (b := 1))] with p hp
  have hnorm1 : ‖finOneIso p.1‖ ≤ 1 := by
    rw [finOneIso.norm_map, Real.norm_eq_abs]; exact abs_le.mpr ⟨hp.1.le, hp.2⟩
  apply Subtype.ext
  rw [polarPoint_def, coe_rot3Sphere, sphereBallLiftPoint_def,
    coe_sphereDirection_of_norm_eq_one _ (norm_polarVec_eq_one (by nlinarith [hp.1, hp.2]) p.2),
    coe_sphereDirection_of_norm_eq_one _ (norm_sphereBallLiftVec_eq_one hnorm1 _)]
  ext i
  fin_cases i
  · change polarVec p.1 p.2 0 = rot3 (sphereBallLiftVec (finOneIso p.1)
      (TauCeti.circleSphereHomeomorph (p.2 : AddCircle (2 * Real.pi)))) 0
    rw [rot3_apply_0, sphereBallLiftVec_def, show (1 : Fin 3) = Fin.natAdd 1 (0 : Fin 2) from rfl,
      appendVec_apply_natAdd]
    simp [finOneIso.norm_map, TauCeti.circleSphereHomeomorph_coe, mul_comm]
  · change polarVec p.1 p.2 1 = rot3 (sphereBallLiftVec (finOneIso p.1)
      (TauCeti.circleSphereHomeomorph (p.2 : AddCircle (2 * Real.pi)))) 1
    rw [rot3_apply_1, sphereBallLiftVec_def, show (2 : Fin 3) = Fin.natAdd 1 (1 : Fin 2) from rfl,
      appendVec_apply_natAdd]
    simp [finOneIso.norm_map, TauCeti.circleSphereHomeomorph_coe, mul_comm]
  · change polarVec p.1 p.2 2 = rot3 (sphereBallLiftVec (finOneIso p.1)
      (TauCeti.circleSphereHomeomorph (p.2 : AddCircle (2 * Real.pi)))) 2
    rw [rot3_apply_2, sphereBallLiftVec_def, show (0 : Fin 3) = Fin.castAdd 2 (0 : Fin 1) from rfl,
      appendVec_apply_castAdd, polarVec_apply_2]
    rfl

/-- Sharp repair of the `2π`-scaled 3D polar method: with `z ~ Uniform(-1, 1)` and
`φ ~ Uniform(0, 1)`, `(cos(2πφ) √(1-z²), sin(2πφ) √(1-z²), z)` is uniform on `S^2`. -/
theorem map_polarPointUnit_uniform :
    ((uniformMeasure (-1) 1).prod (uniformMeasure 0 1)).map (fun p ↦ polarPointUnit p.1 p.2) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  have hscale : (uniformMeasure 0 1).map (fun x : ℝ ↦ 2 * Real.pi * x) =
      uniformMeasure 0 (2 * Real.pi) := by
    simpa using map_uniformMeasure_affine (by positivity : (0 : ℝ) < 2 * Real.pi)
  have hm : Measurable (fun x : ℝ ↦ 2 * Real.pi * x) := measurable_const.mul measurable_id
  have hprod : ((uniformMeasure (-1) 1).prod (uniformMeasure 0 1)).map
      (Prod.map id (fun x : ℝ ↦ 2 * Real.pi * x)) =
      (uniformMeasure (-1) 1).prod (uniformMeasure 0 (2 * Real.pi)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, hscale]
  rw [← map_polarPoint_uniform, ← hprod,
    Measure.map_map measurable_polarPoint (measurable_id.prodMap hm)]
  exact congrArg (fun f ↦ Measure.map f _) (funext fun p ↦ polarPointUnit_eq_polarPoint p.1 p.2)

/-- Disproof of the literal `2π`-scaled 3D polar map on `φ ~ Uniform(0, 2π)`: the resulting
distribution is not uniform on `S^2`, because the mean of its first coordinate is strictly
positive rather than zero. -/
theorem polarPointUnit_uniform_two_pi_ne_uniformSphereMeasure :
    ((uniformMeasure (-1) 1).prod (uniformMeasure 0 (2 * Real.pi))).map
        (fun p ↦ polarPointUnit p.1 p.2) ≠
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  intro heq
  let μ := ((uniformMeasure (-1) 1).prod (uniformMeasure 0 (2 * Real.pi))).map
    (fun p ↦ polarPointUnit p.1 p.2)
  have hzero : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (u : EuclideanSpace ℝ (Fin 3)) 0 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 := by
    have hint : Integrable
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (u : EuclideanSpace ℝ (Fin 3)))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) :=
      Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun u ↦ by simp)
    simpa [EuclideanSpace.coe_proj, integral_coe_uniformSphereMeasure] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm hint
  have hcont0 : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (u : EuclideanSpace ℝ (Fin 3)) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val
  have hlhs : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (u : EuclideanSpace ℝ (Fin 3)) 0 ∂μ =
      (∫ z, √(1 - z ^ 2) ∂uniformMeasure (-1) 1) *
        (∫ φ, Real.cos (2 * Real.pi * φ) ∂uniformMeasure 0 (2 * Real.pi)) := by
    rw [integral_map measurable_polarPointUnit.aemeasurable hcont0.aestronglyMeasurable]
    have hcongr : (fun p : ℝ × ℝ ↦ (polarPointUnit p.1 p.2 : EuclideanSpace ℝ (Fin 3)) 0)
        =ᵐ[(uniformMeasure (-1) 1).prod (uniformMeasure 0 (2 * Real.pi))]
        (fun p ↦ √(1 - p.1 ^ 2) * Real.cos (2 * Real.pi * p.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_mem_Ioc_uniformMeasure (a := -1) (b := 1))] with p hp
      have hnorm : ‖polarVecUnit p.1 p.2‖ = 1 := by
        rw [polarVecUnit_def]; exact norm_polarVec_eq_one (by nlinarith [hp.1, hp.2]) _
      rw [polarPointUnit_def, coe_sphereDirection_of_norm_eq_one _ hnorm, polarVecUnit_def,
        polarVec_apply_0, mul_comm]
    rw [integral_congr_ae hcongr]
    exact integral_prod_mul (fun z : ℝ ↦ √(1 - z ^ 2)) (fun φ : ℝ ↦ Real.cos (2 * Real.pi * φ))
  have hf1 : 0 < ∫ z, √(1 - z ^ 2) ∂uniformMeasure (-1) 1 := by
    rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1)]
    have hpos : 0 < ∫ z in (-1 : ℝ)..1, √(1 - z ^ 2) :=
      intervalIntegral.integral_pos (by norm_num)
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
        (fun _ _ ↦ Real.sqrt_nonneg _) ⟨0, by simp, by norm_num⟩
    simpa [smul_eq_mul] using mul_pos (by norm_num : (0 : ℝ) < (1 - (-1 : ℝ))⁻¹) hpos
  have hf2 : 0 < ∫ φ, Real.cos (2 * Real.pi * φ) ∂uniformMeasure 0 (2 * Real.pi) := by
    rw [integral_uniformMeasure (by positivity : (0 : ℝ) ≤ 2 * Real.pi), smul_eq_mul,
      intervalIntegral.integral_comp_mul_left (f := Real.cos) (by positivity), smul_eq_mul,
      integral_cos]
    have hsin_eq : Real.sin (2 * Real.pi * (2 * Real.pi)) - Real.sin (2 * Real.pi * 0) =
        Real.sin (4 * Real.pi ^ 2 - (6 : ℤ) * (2 * Real.pi)) := by
      rw [mul_zero, Real.sin_zero, sub_zero, Real.sin_sub_int_mul_two_pi]; ring_nf
    rw [hsin_eq, sub_zero]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi315 : Real.pi < 3.15 := Real.pi_lt_d2
    have hsin_pos : 0 < Real.sin (4 * Real.pi ^ 2 - (6 : ℤ) * (2 * Real.pi)) :=
      Real.sin_pos_of_pos_of_lt_pi (by push_cast; nlinarith) (by push_cast; nlinarith)
    exact mul_pos (by positivity) (mul_pos (by positivity) hsin_pos)
  have hpos : 0 < ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (u : EuclideanSpace ℝ (Fin 3)) 0 ∂μ := by rw [hlhs]; exact mul_pos hf1 hf2
  change μ = uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) at heq
  rw [heq, hzero] at hpos
  exact lt_irrefl 0 hpos

/-- Marsaglia's method for `n = 3`: mapping a uniform point in the unit disk `B_2` via
`marsaglia3Point` yields the uniform distribution on `S^2`. -/
theorem map_marsaglia3Point_uniformBallMeasure :
    (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map marsaglia3Point =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  have _ : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hball1 : (uniformMeasure (-1) 1).map finOneIso =
      uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [← uniformBallMeasure_real_zero_one]; simpa using finOneIso.map_uniformBallMeasure (0 : ℝ) 1
  have hstep1 : (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
      (fun p ↦ (finOneIso (1 - 2 * ‖p‖ ^ 2), TauCeti.sphereDirection (defaultSpherePoint 2) p)) =
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
    have haff : Measurable (fun s : ℝ ↦ 1 - 2 * s) :=
      measurable_const.sub (measurable_const.mul measurable_id)
    have hm1 : Measurable (fun s : ℝ ↦ finOneIso (1 - 2 * s)) :=
      finOneIso.continuous.measurable.comp haff
    have hlaw_s : (uniformMeasure 0 1).map (fun s : ℝ ↦ finOneIso (1 - 2 * s)) =
        uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [← hball1, ← map_one_sub_two_mul_uniformMeasure_zero_one,
        Measure.map_map finOneIso.continuous.measurable haff]
      rfl
    have hsq_m : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2) :=
      (continuous_norm.pow 2).measurable
    have hswap := congrArg (Measure.map Prod.swap)
      map_sphereDirection_prod_sq_norm_uniformBallMeasure_two
    rw [Measure.prod_swap,
      Measure.map_map measurable_swap
        ((TauCeti.measurable_sphereDirection _).prodMk hsq_m)] at hswap
    have hfin := congrArg (Measure.map (Prod.map (fun s : ℝ ↦ finOneIso (1 - 2 * s)) id)) hswap
    rw [Measure.map_map (hm1.prodMap measurable_id)
        (measurable_swap.comp ((TauCeti.measurable_sphereDirection _).prodMk hsq_m)),
      ← Measure.map_prod_map _ _ hm1 measurable_id, Measure.map_id, hlaw_s] at hfin
    exact hfin
  have hlifted : (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
      (fun p ↦ rot3Sphere
        (sphereBallLiftPoint (finOneIso (1 - 2 * ‖p‖ ^ 2))
          (TauCeti.sphereDirection (defaultSpherePoint 2) p))) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
    have hm_pair : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (finOneIso (1 - 2 * ‖p‖ ^ 2), TauCeti.sphereDirection (defaultSpherePoint 2) p)) :=
      (finOneIso.continuous.measurable.comp
        (measurable_const.sub (measurable_const.mul (continuous_norm.pow 2).measurable))).prodMk
        (TauCeti.measurable_sphereDirection _)
    rw [← map_rot3Sphere_uniformSphereMeasure, ← map_sphereBallLiftPoint_prod 1, ← hstep1,
      Measure.map_map measurable_rot3Sphere measurable_sphereBallLiftPoint,
      Measure.map_map (measurable_rot3Sphere.comp measurable_sphereBallLiftPoint) hm_pair]
    rfl
  rw [← hlifted]
  refine Measure.map_congr ?_
  filter_upwards [ae_ne_zero_uniformBallMeasure 2,
    ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1] with p hp0 hpcl
  have hp1 : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hpcl
  have hnorm_z : ‖finOneIso (1 - 2 * ‖p‖ ^ 2)‖ ≤ 1 := by
    rw [finOneIso.norm_map, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [norm_nonneg p], by nlinarith [sq_nonneg ‖p‖]⟩
  have hsqrt_eq : √(1 - (1 - 2 * ‖p‖ ^ 2) ^ 2) = 2 * ‖p‖ * √(1 - ‖p‖ ^ 2) := by
    rw [show 1 - (1 - 2 * ‖p‖ ^ 2) ^ 2 = (2 * ‖p‖) ^ 2 * (1 - ‖p‖ ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [norm_nonneg p])]
  have hdir0 : ‖p‖ * (TauCeti.sphereDirection (defaultSpherePoint 2) p :
      EuclideanSpace ℝ (Fin 2)) 0 = p 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (TauCeti.norm_smul_sphereDirection (e := defaultSpherePoint 2) p)
  have hdir1 : ‖p‖ * (TauCeti.sphereDirection (defaultSpherePoint 2) p :
      EuclideanSpace ℝ (Fin 2)) 1 = p 1 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
      (TauCeti.norm_smul_sphereDirection (e := defaultSpherePoint 2) p)
  apply Subtype.ext
  rw [marsaglia3Point_def, coe_rot3Sphere, sphereBallLiftPoint_def,
    coe_sphereDirection_of_norm_eq_one _ (norm_marsaglia3Vec_eq_one hp0 hp1),
    coe_sphereDirection_of_norm_eq_one _ (norm_sphereBallLiftVec_eq_one hnorm_z _),
    marsaglia3Vec_eq_simplified hp0]
  ext i
  fin_cases i
  · change (WithLp.toLp 2 ![2 * p 0 * √(1 - ‖p‖ ^ 2), 2 * p 1 * √(1 - ‖p‖ ^ 2),
        1 - 2 * ‖p‖ ^ 2] : EuclideanSpace ℝ (Fin 3)) 0 =
      rot3 (sphereBallLiftVec (finOneIso (1 - 2 * ‖p‖ ^ 2))
        (TauCeti.sphereDirection (defaultSpherePoint 2) p)) 0
    rw [rot3_apply_0, sphereBallLiftVec_def, show (1 : Fin 3) = Fin.natAdd 1 (0 : Fin 2) from rfl,
      appendVec_apply_natAdd]
    simp only [PiLp.smul_apply, smul_eq_mul, finOneIso.norm_map, Real.norm_eq_abs, sq_abs,
      hsqrt_eq, Matrix.cons_val_zero]
    rw [← hdir0]; ring
  · change (WithLp.toLp 2 ![2 * p 0 * √(1 - ‖p‖ ^ 2), 2 * p 1 * √(1 - ‖p‖ ^ 2),
        1 - 2 * ‖p‖ ^ 2] : EuclideanSpace ℝ (Fin 3)) 1 =
      rot3 (sphereBallLiftVec (finOneIso (1 - 2 * ‖p‖ ^ 2))
        (TauCeti.sphereDirection (defaultSpherePoint 2) p)) 1
    rw [rot3_apply_1, sphereBallLiftVec_def, show (2 : Fin 3) = Fin.natAdd 1 (1 : Fin 2) from rfl,
      appendVec_apply_natAdd]
    simp only [PiLp.smul_apply, smul_eq_mul, finOneIso.norm_map, Real.norm_eq_abs, sq_abs,
      hsqrt_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← hdir1]; ring
  · change (WithLp.toLp 2 ![2 * p 0 * √(1 - ‖p‖ ^ 2), 2 * p 1 * √(1 - ‖p‖ ^ 2),
        1 - 2 * ‖p‖ ^ 2] : EuclideanSpace ℝ (Fin 3)) 2 =
      rot3 (sphereBallLiftVec (finOneIso (1 - 2 * ‖p‖ ^ 2))
        (TauCeti.sphereDirection (defaultSpherePoint 2) p)) 2
    rw [rot3_apply_2, sphereBallLiftVec_def, show (0 : Fin 3) = Fin.castAdd 2 (0 : Fin 1) from rfl,
      appendVec_apply_castAdd]
    rfl

/-- Marsaglia's method for `n = 4`: mapping two independent uniform points in the unit disk `B_2`
via `marsaglia4Point` yields the uniform distribution on `S^3`. -/
theorem map_marsaglia4Point_uniformBallMeasure :
    ((uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
        (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1)).map
        (fun q ↦ marsaglia4Point q.1 q.2) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hdir2 : (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).map
      (TauCeti.sphereDirection (defaultSpherePoint 2)) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    simpa using map_sphereDirection_uniformBallMeasure (defaultSpherePoint 2)
      (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  have hprod : ((uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1)).map
      (Prod.map id (TauCeti.sphereDirection (defaultSpherePoint 2))) =
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
    rw [← Measure.map_prod_map _ _ measurable_id (TauCeti.measurable_sphereDirection _),
      Measure.map_id, hdir2]
  have hlifted : ((uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1)).map
      (fun q ↦ sphereBallLiftPoint q.1 (TauCeti.sphereDirection (defaultSpherePoint 2) q.2)) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) := by
    rw [← map_sphereBallLiftPoint_prod 2, ← hprod,
      Measure.map_map measurable_sphereBallLiftPoint
        (measurable_id.prodMap (TauCeti.measurable_sphereDirection _))]
    rfl
  rw [← hlifted]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) 1),
    Measure.quasiMeasurePreserving_snd.ae (ae_ne_zero_uniformBallMeasure 2)] with q hq1 hq2
  have h1 : ‖q.1‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq1
  have h2 : 0 < ‖q.2‖ := norm_pos_iff.mpr hq2
  have hS1 : 0 ≤ 1 - ‖q.1‖ ^ 2 := by nlinarith [norm_nonneg q.1]
  have hvec : marsaglia4Vec q.1 q.2 =
      sphereBallLiftVec q.1 (TauCeti.sphereDirection (defaultSpherePoint 2) q.2) := by
    rw [marsaglia4Vec_def, sphereBallLiftVec_def]
    congr 1
    rw [Real.sqrt_div hS1, Real.sqrt_sq h2.le]
    have hsm := TauCeti.norm_smul_sphereDirection (e := defaultSpherePoint 2) q.2
    calc
      (√(1 - ‖q.1‖ ^ 2) / ‖q.2‖) • q.2
          = (√(1 - ‖q.1‖ ^ 2) / ‖q.2‖) •
              (‖q.2‖ • (TauCeti.sphereDirection (defaultSpherePoint 2) q.2 :
                EuclideanSpace ℝ (Fin 2))) := by rw [hsm]
      _ = ((√(1 - ‖q.1‖ ^ 2) / ‖q.2‖) * ‖q.2‖) •
            (TauCeti.sphereDirection (defaultSpherePoint 2) q.2 : EuclideanSpace ℝ (Fin 2)) := by
          rw [smul_smul]
      _ = √(1 - ‖q.1‖ ^ 2) •
            (TauCeti.sphereDirection (defaultSpherePoint 2) q.2 : EuclideanSpace ℝ (Fin 2)) := by
          rw [div_mul_cancel₀ _ h2.ne']
  rw [marsaglia4Point_def, sphereBallLiftPoint_def, hvec]

end

end Papers.arxiv_2204_14004
