module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, "Optimizing quantum circuit
   parameters via SDP", arXiv:2209.00789, https://arxiv.org/abs/2209.00789. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.GoemansWilliamson
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2209_00789.LasserreSDP
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Probability.Distributions.Uniform.AddCircle
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Goemans–Williamson Spherical Hyperplane Rounding and Lemma 5

This module formalizes Stage 1 of Algorithm 1 and Lemma 5 (`lem:pr_cut`) of Eunou Lee,
*"Optimizing quantum circuit parameters via SDP"* (`arXiv:2209.00789`,
`main.tex:390-392, 431-449`, Appendix A.2 `main.tex:627-647`):

* Exact spherical hyperplane cut probability: for any `N ≥ 1` and unit vectors `u, v ∈ ℝ^N`,
  a uniformly random direction `r ∈ S^{N-1}` (under `TauCeti.Probability.uniformSphereMeasure`)
  assigns opposite signs to `⟨u, r⟩` and `⟨v, r⟩` with probability `arccos ⟨u, v⟩ / π`.
* Stage 1 of Algorithm 1: sample `a ∈ Fin 3` uniformly and `r ∈ S^{N-1}` uniformly, and define
  the bit string `z_i = decide (0 ≤ ⟨v_{i,a}, r⟩)`.
* The normalized inner product `γ_{ij} = -(v₀ + v_{ij}) · v₀ / (‖v₀ + v_{ij}‖ ‖v₀‖)` and its
  identities `γ_{ij} = -(1 + v_{ij} · v₀) / 2` and `(v₀ - v_{ij}) · v₀ = 2 (1 + γ_{ij})`.
* Lemma 5 (`cut_prob_ge`): `Pr[z_i ≠ z_j] ≥ (α_GW / 3) * (2 + γ_{ij})`, reusing
  `Real.goemansWilliamsonConstant` from
  `CslibFrontier.Foundations.Analysis.SpecialFunctions.GoemansWilliamson`.

## Main definitions

* `Papers.arxiv_2209_00789.roundingMeasure`: product probability measure on `Fin 3 × S^{N-1}`.
* `Papers.arxiv_2209_00789.gwCutBit`: random bit string `z_i` from hyperplane rounding.
* `Papers.arxiv_2209_00789.sdpGamma`: normalized inner product `γ_{ij}`.

## Main results

* `Papers.arxiv_2209_00789.uniformSphereMeasure_cut_prob`: exact Goemans–Williamson hyperplane
  cut probability `arccos ⟨u, v⟩ / π` on `S^{N-1}`.
* `Papers.arxiv_2209_00789.cut_prob_ge`: Lemma 5 (`lem:pr_cut`).
-/

public section

namespace Papers.arxiv_2209_00789

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped InnerProductSpace ENNReal

/-! ### Exact Goemans–Williamson Hyperplane Rounding Probability on `S^{N-1}` -/

section SphericalCut

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The pushforward of the standard Gaussian on `E` along `g ↦ ⟪u, g⟫` (for a unit vector `u`)
is the 1D standard Gaussian `gaussianReal 0 1`. -/
private theorem stdGaussian_map_inner_eq_gaussianReal {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin N))).map (innerSL ℝ u) = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_eq_charFunDual_smul, charFunDual_stdGaussian, charFun_gaussianReal]
  have hnorm : ‖t • innerSL ℝ u‖ = |t| := by
    rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, hu, mul_one]
  rw [hnorm, ← Complex.ofReal_pow, sq_abs]
  simp [neg_div]

/-- Measurability of the spherical hyperplane cut event for any two vectors `a, b ∈ ℝ^M`. -/
private theorem measurableSet_sphere_cut {M : ℕ} (a b : EuclideanSpace ℝ (Fin M)) :
    MeasurableSet {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 |
      decide (0 ≤ ⟪a, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ) ≠
      decide (0 ≤ ⟪b, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ)} := by
  have hA : MeasurableSet {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 |
      0 ≤ ⟪a, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ} :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hB : MeasurableSet {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 |
      0 ≤ ⟪b, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ} :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hEq :
      {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 |
        decide (0 ≤ ⟪a, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ) ≠
        decide (0 ≤ ⟪b, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ)} =
      ({r : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 |
          0 ≤ ⟪a, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ} \
        {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 |
          0 ≤ ⟪b, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ}) ∪
      ({r : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 |
          0 ≤ ⟪b, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ} \
        {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 |
          0 ≤ ⟪a, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ}) := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
    by_cases ha : 0 ≤ ⟪a, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ <;>
      by_cases hb : 0 ≤ ⟪b, (r : EuclideanSpace ℝ (Fin M))⟫_ℝ <;>
      simp [ha, hb]
  rw [hEq]
  exact (hA.diff hB).union (hB.diff hA)

/-- A hyperplane `{g | ⟪u, g⟫ = 0}` has measure zero under `stdGaussian` for any unit vector `u`. -/
private theorem stdGaussian_hyperplane_eq_zero {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    stdGaussian (EuclideanSpace ℝ (Fin N)) {g | ⟪u, g⟫_ℝ = 0} = 0 := by
  have hmeas : Measurable (innerSL ℝ u) := (innerSL ℝ u).continuous.measurable
  have hpre : {g : EuclideanSpace ℝ (Fin N) | ⟪u, g⟫_ℝ = 0} = (innerSL ℝ u) ⁻¹' {0} := rfl
  rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton 0),
      stdGaussian_map_inner_eq_gaussianReal hu, gaussianReal_apply 0 one_ne_zero]
  simp

/-- The equator `{r ∈ S^{N-1} | ⟪u, r⟫ = 0}` has measure zero under `uniformSphereMeasure`. -/
theorem uniformSphereMeasure_hyperplane_eq_zero {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
      {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
        ⟪u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ = 0} = 0 := by
  let eu : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    ⟨u, by simp [hu]⟩
  have hmeas_set :
      MeasurableSet {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
        ⟪u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const |>.measurableSet
  rw [← stdGaussian_map_sphereDirection eu,
      Measure.map_apply (measurable_sphereDirection eu) hmeas_set]
  refine measure_mono_null ?_ (stdGaussian_hyperplane_eq_zero hu)
  intro g hg
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hg ⊢
  by_cases hg0 : g = 0
  · subst hg0
    simp only [sphereDirection_zero, eu, real_inner_self_eq_norm_sq, hu, one_pow] at hg
    norm_num at hg
  · have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hmul : ‖g‖ * ⟪u, (sphereDirection eu g : EuclideanSpace ℝ (Fin N))⟫_ℝ = ⟪u, g⟫_ℝ := by
      rw [← real_inner_smul_right, norm_smul_sphereDirection]
    rw [hg, mul_zero] at hmul
    exact hmul.symm

/-- Projection of `stdGaussian` onto an orthonormal pair `(u, u')` is the 2D standard Gaussian. -/
private theorem stdGaussian_map_proj2 {N : ℕ}
    {u u' : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hortho : ⟪u, u'⟫_ℝ = 0) :
    let π₂ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k : Fin 2 ↦
          if k = 0 then innerSL ℝ u else innerSL ℝ u')
    (stdGaussian (EuclideanSpace ℝ (Fin N))).map π₂ =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  intro π₂
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian]
  have hnorm_eq : ‖L.comp π₂‖ = ‖L‖ := by
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let a0 : ℝ := L e0
    let a1 : ℝ := L e1
    let w : EuclideanSpace ℝ (Fin N) := a0 • u + a1 • u'
    let w2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a0, a1]
    have hL : L = innerSL ℝ w2 := by
      ext x
      have hx : x = x.ofLp 0 • e0 + x.ofLp 1 • e1 := by
        ext k
        fin_cases k <;> simp [e0, e1]
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, smul_eq_mul, a0, a1, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial, w2,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcomp : L.comp π₂ = innerSL ℝ w := by
      ext g
      rw [ContinuousLinearMap.comp_apply, hL]
      simp only [innerSL_apply_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, w2, π₂, w, inner_add_left, inner_smul_left]
      ring
    rw [hcomp, hL, innerSL_apply_norm, innerSL_apply_norm]
    have hsq1 : ‖w‖ ^ 2 = a0 ^ 2 + a1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [w]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          hu, hu', real_inner_comm u u', hortho]
      simp only [conj_trivial]
      ring
    have hsq2 : ‖w2‖ ^ 2 = a0 ^ 2 + a1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, w2]
    have hnn1 : 0 ≤ ‖w‖ := norm_nonneg w
    have hnn2 : 0 ≤ ‖w2‖ := norm_nonneg w2
    nlinarith
  rw [hnorm_eq]

/-- 2D spherical hyperplane rounding: for `θ ∈ [0, π]`, the probability on `S¹ ⊆ ℝ²` that
`⟨(1, 0), r⟩` and `⟨(cos θ, sin θ), r⟩` have opposite signs is `θ / π`. -/
private theorem uniformSphereMeasure_cut_2d {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
      {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        decide (0 ≤ ⟪WithLp.toLp 2 ![1, 0], (r : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ≠
        decide (0 ≤ ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ],
          (r : EuclideanSpace ℝ (Fin 2))⟫_ℝ)} =
      θ / Real.pi := by
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {r | decide (0 ≤ ⟪WithLp.toLp 2 ![1, 0], (r : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ≠
      decide (0 ≤ ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ],
        (r : EuclideanSpace ℝ (Fin 2))⟫_ℝ)}
  have hS_meas : MeasurableSet S :=
    measurableSet_sphere_cut (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])
  let φ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun t ↦ circleSphereHomeomorph (t : AddCircle (2 * Real.pi))
  have hφ_meas : Measurable φ :=
    circleSphereHomeomorph.measurable.comp AddCircle.measurable_mk'
  have hpush : (uniformMeasure (-(Real.pi / 2)) (-(Real.pi / 2) + 2 * Real.pi)).map φ =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    rw [← map_circleSphereHomeomorph_haarAddCircle,
        ← map_coe_uniformMeasure (T := 2 * Real.pi) (-(Real.pi / 2)),
        Measure.map_map circleSphereHomeomorph.measurable AddCircle.measurable_mk']
    rfl
  rw [Measure.real, ← hpush, Measure.map_apply hφ_meas hS_meas, uniformMeasure_apply]
  have hpre : φ ⁻¹' S = {t : ℝ | decide (0 ≤ Real.cos t) ≠ decide (0 ≤ Real.cos (t - θ))} := by
    ext t
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, φ, circleSphereHomeomorph_coe]
    have h1 : ⟪WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![Real.cos t, Real.sin t]⟫_ℝ = Real.cos t := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_two]
    have h2 : ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ],
        WithLp.toLp 2 ![Real.cos t, Real.sin t]⟫_ℝ = Real.cos (t - θ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Real.cos_sub]
      simp [dotProduct, Fin.sum_univ_two]
    rw [h1, h2]
  rw [hpre]
  have hend : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
  rw [show (-(Real.pi / 2) + 2 * Real.pi) - -(Real.pi / 2) = 2 * Real.pi by ring, hend]
  set A : Set ℝ := {t : ℝ | decide (0 ≤ Real.cos t) ≠ decide (0 ≤ Real.cos (t - θ))}
  have hsub_lo :
      Ioo (-(Real.pi / 2)) (θ - Real.pi / 2) ∪ Ioo (Real.pi / 2) (θ + Real.pi / 2) ⊆
        A ∩ Ioc (-(Real.pi / 2)) (3 * Real.pi / 2) := by
    intro t ht
    rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · refine ⟨?_, ht1, by linarith⟩
      have hc1 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨ht1, by linarith⟩
      have hc2 : Real.cos (t - θ) < 0 := by
        have hneg : 0 < Real.cos (t - θ + Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_add_pi] at hneg
        linarith
      simp only [A, Set.mem_ofPred_eq, decide_eq_true_eq.mpr hc1.le,
        decide_eq_false_iff_not.mpr (not_le.mpr hc2)]
      decide
    · refine ⟨?_, by linarith, by linarith⟩
      have hc1 : Real.cos t < 0 := by
        have hneg : 0 < Real.cos (t - Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_sub_pi] at hneg
        linarith
      have hc2 : 0 < Real.cos (t - θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      simp only [A, Set.mem_ofPred_eq, decide_eq_false_iff_not.mpr (not_le.mpr hc1),
        decide_eq_true_eq.mpr hc2.le]
      decide
  have hsub_hi :
      A ∩ Ioc (-(Real.pi / 2)) (3 * Real.pi / 2) ⊆
        (Icc (-(Real.pi / 2)) (θ - Real.pi / 2) ∪ Icc (Real.pi / 2) (θ + Real.pi / 2)) ∪
          {3 * Real.pi / 2} := by
    intro t ⟨htA, htlo, hthi⟩
    by_cases htop : t = 3 * Real.pi / 2
    · exact Or.inr htop
    · refine Or.inl ?_
      have hthi' : t < 3 * Real.pi / 2 := lt_of_le_of_ne hthi htop
      by_contra hnot
      simp only [Set.mem_union, Set.mem_Icc, not_or, not_and, not_le] at hnot
      rcases le_or_gt t (Real.pi / 2) with ht_mid | ht_mid
      · have hgt : θ - Real.pi / 2 < t := hnot.1 htlo.le
        have hc1 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨htlo.le, ht_mid⟩
        have hc2 : 0 ≤ Real.cos (t - θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        simp only [A, Set.mem_ofPred_eq, decide_eq_true_eq.mpr hc1,
          decide_eq_true_eq.mpr hc2] at htA
        exact htA rfl
      · have hgt : θ + Real.pi / 2 < t := hnot.2 ht_mid.le
        have hc1 : Real.cos t < 0 := by
          have hneg : 0 < Real.cos (t - Real.pi) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          rw [Real.cos_sub_pi] at hneg
          linarith
        have hc2 : Real.cos (t - θ) < 0 := by
          have hneg : 0 < Real.cos (t - θ - Real.pi) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          rw [Real.cos_sub_pi] at hneg
          linarith
        simp only [A, Set.mem_ofPred_eq, decide_eq_false_iff_not.mpr (not_le.mpr hc1),
          decide_eq_false_iff_not.mpr (not_le.mpr hc2)] at htA
        exact htA rfl
  have hdisj : Disjoint (Ioo (-(Real.pi / 2)) (θ - Real.pi / 2))
      (Ioo (Real.pi / 2) (θ + Real.pi / 2)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [ht1.2, ht2.1]
  have hvol_lo :
      ENNReal.ofReal (2 * θ) ≤ volume (A ∩ Ioc (-(Real.pi / 2)) (3 * Real.pi / 2)) := by
    calc ENNReal.ofReal (2 * θ)
        = ENNReal.ofReal θ + ENNReal.ofReal θ := by
          rw [← ENNReal.ofReal_add h0 h0]; ring_nf
      _ = volume (Ioo (-(Real.pi / 2)) (θ - Real.pi / 2)) +
            volume (Ioo (Real.pi / 2) (θ + Real.pi / 2)) := by
          rw [Real.volume_Ioo, Real.volume_Ioo]
          congr 2 <;> ring
      _ = volume (Ioo (-(Real.pi / 2)) (θ - Real.pi / 2) ∪
            Ioo (Real.pi / 2) (θ + Real.pi / 2)) := by
          rw [measure_union hdisj measurableSet_Ioo]
      _ ≤ volume (A ∩ Ioc (-(Real.pi / 2)) (3 * Real.pi / 2)) := measure_mono hsub_lo
  have hvol_hi :
      volume (A ∩ Ioc (-(Real.pi / 2)) (3 * Real.pi / 2)) ≤ ENNReal.ofReal (2 * θ) := by
    calc volume (A ∩ Ioc (-(Real.pi / 2)) (3 * Real.pi / 2))
        ≤ volume ((Icc (-(Real.pi / 2)) (θ - Real.pi / 2) ∪
            Icc (Real.pi / 2) (θ + Real.pi / 2)) ∪ {3 * Real.pi / 2}) := measure_mono hsub_hi
      _ ≤ volume (Icc (-(Real.pi / 2)) (θ - Real.pi / 2) ∪
            Icc (Real.pi / 2) (θ + Real.pi / 2)) + volume ({3 * Real.pi / 2} : Set ℝ) :=
          measure_union_le _ _
      _ = volume (Icc (-(Real.pi / 2)) (θ - Real.pi / 2) ∪
            Icc (Real.pi / 2) (θ + Real.pi / 2)) := by simp
      _ ≤ volume (Icc (-(Real.pi / 2)) (θ - Real.pi / 2)) +
            volume (Icc (Real.pi / 2) (θ + Real.pi / 2)) := measure_union_le _ _
      _ = ENNReal.ofReal θ + ENNReal.ofReal θ := by
          rw [Real.volume_Icc, Real.volume_Icc]
          congr 2 <;> ring
      _ = ENNReal.ofReal (2 * θ) := by
          rw [← ENNReal.ofReal_add h0 h0]; ring_nf
  have hvol : volume (A ∩ Ioc (-(Real.pi / 2)) (3 * Real.pi / 2)) = ENNReal.ofReal (2 * θ) :=
    le_antisymm hvol_hi hvol_lo
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
      ENNReal.toReal_ofReal (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **Goemans–Williamson hyperplane rounding probability**: for any `N ≥ 1` and unit vectors
`u, v ∈ ℝ^N`, a uniformly random direction `r ∈ S^{N-1}` separates `u` and `v` with probability
`arccos ⟨u, v⟩ / π` (`main.tex:634`). -/
theorem uniformSphereMeasure_cut_prob {N : ℕ} [NeZero N]
    {u v : EuclideanSpace ℝ (Fin N)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).real
      {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
        decide (0 ≤ ⟪u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ) ≠
        decide (0 ≤ ⟪v, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ)} =
      Real.arccos ⟪u, v⟫_ℝ / Real.pi := by
  set c : ℝ := ⟪u, v⟫_ℝ
  have hc_abs : |c| ≤ 1 := by
    have hcs := abs_real_inner_le_norm u v
    rwa [hu, hv, mul_one] at hcs
  have hc_lo : -1 ≤ c := (abs_le.mp hc_abs).1
  have hc_hi : c ≤ 1 := (abs_le.mp hc_abs).2
  by_cases h1 : c = 1
  · have huv : u = v := by
      have hsq : ‖u - v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v,
            hu, hv]
        change 1 ^ 2 - c - (c - 1 ^ 2) = 0
        rw [h1]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    subst huv
    simp [h1]
  · by_cases hm1 : c = -1
    · have huv : v = -u := by
        have hsq : ‖v + u‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v,
              hu, hv]
          change 1 ^ 2 + c + (c + 1 ^ 2) = 0
          rw [hm1]; ring
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      subst huv
      have hsub :
          {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
            ⟪u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ = 0}ᶜ ⊆
          {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
            decide (0 ≤ ⟪u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ) ≠
            decide (0 ≤ ⟪-u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ)} := by
        intro r hr
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, inner_neg_left] at hr ⊢
        rcases lt_or_gt_of_ne hr with hlt | hgt
        · simp [not_le.mpr hlt, (neg_pos.mpr hlt).le]
        · simp [hgt.le, not_le.mpr (neg_lt_zero.mpr hgt)]
      have hcompl_one :
          uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
            {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
              ⟪u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ = 0}ᶜ = 1 := by
        have hmeas : MeasurableSet
            {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
              ⟪u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ = 0} :=
          isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const
            |>.measurableSet
        rw [prob_compl_eq_one_sub hmeas, uniformSphereMeasure_hyperplane_eq_zero hu, tsub_zero]
      have hmeas_one :
          uniformSphereMeasure (EuclideanSpace ℝ (Fin N))
            {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
              decide (0 ≤ ⟪u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ) ≠
              decide (0 ≤ ⟪-u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ)} = 1 :=
        le_antisymm (prob_le_one) (hcompl_one ▸ measure_mono hsub)
      rw [Measure.real, hmeas_one, ENNReal.toReal_one]
      have hcc : c = -1 := by
        change ⟪u, -u⟫_ℝ = -1
        rw [inner_neg_right, real_inner_self_eq_norm_sq, hu]
        norm_num
      rw [hcc, Real.arccos_neg_one, div_self Real.pi_ne_zero]
    · -- Generic case: `-1 < c < 1`, so `u` and `v` span a 2D plane.
      have hc_lt1 : c < 1 := lt_of_le_of_ne hc_hi h1
      have hc_gt_neg1 : -1 < c := lt_of_le_of_ne hc_lo (Ne.symm hm1)
      set θ : ℝ := Real.arccos c
      have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
      have hθπ : θ ≤ Real.pi := Real.arccos_le_pi c
      have hcos : Real.cos θ = c := Real.cos_arccos hc_lo hc_hi
      have hsin_sq : Real.sin θ ^ 2 = 1 - c ^ 2 := by
        rw [Real.sin_sq, hcos]
      have hsin_pos : 0 < Real.sin θ := by
        have hsq_pos : 0 < 1 - c ^ 2 := by nlinarith
        have hnn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
        nlinarith
      let u' : EuclideanSpace ℝ (Fin N) := (Real.sin θ)⁻¹ • (v - c • u)
      have hortho : ⟪u, u'⟫_ℝ = 0 := by
        dsimp [u']
        rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
        change (Real.sin θ)⁻¹ * (c - c * 1 ^ 2) = 0
        ring
      have hu' : ‖u'‖ = 1 := by
        have hsq : ‖u'‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          dsimp [u']
          rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u v, hu, hv]
          simp only [conj_trivial]
          change (Real.sin θ)⁻¹ * ((Real.sin θ)⁻¹ * (1 ^ 2 - c * c - (c * c - c * (c * 1 ^ 2)))) = 1
          have hne : Real.sin θ ≠ 0 := hsin_pos.ne'
          field_simp
          nlinarith [hsin_sq]
        have hnn : 0 ≤ ‖u'‖ := norm_nonneg u'
        nlinarith
      have hv_decomp : v = Real.cos θ • u + Real.sin θ • u' := by
        dsimp [u']
        rw [smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul, hcos]
        abel
      let π₂ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k : Fin 2 ↦
            if k = 0 then innerSL ℝ u else innerSL ℝ u')
      let S_N : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
        {r | decide (0 ≤ ⟪u, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ) ≠
          decide (0 ≤ ⟪v, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ)}
      let S_2 : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        {r | decide (0 ≤ ⟪WithLp.toLp 2 ![1, 0], (r : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ≠
          decide (0 ≤ ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ],
            (r : EuclideanSpace ℝ (Fin 2))⟫_ℝ)}
      let eN : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
        ⟨u, by simp [hu]⟩
      let e2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ⟨WithLp.toLp 2 ![1, 0], by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩
      have hμ_eq :
          uniformSphereMeasure (EuclideanSpace ℝ (Fin N)) S_N =
            uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) S_2 := by
        rw [← stdGaussian_map_sphereDirection eN,
            ← stdGaussian_map_sphereDirection e2,
            ← stdGaussian_map_proj2 hu hu' hortho,
            Measure.map_apply (measurable_sphereDirection eN) (measurableSet_sphere_cut u v),
            Measure.map_map (measurable_sphereDirection e2) π₂.continuous.measurable,
            Measure.map_apply ((measurable_sphereDirection e2).comp π₂.continuous.measurable)
              (measurableSet_sphere_cut (WithLp.toLp 2 ![1, 0])
                (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]))]
        refine measure_congr ?_
        have hnull : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ (Fin N)), ⟪u, g⟫_ℝ ≠ 0 := by
          rw [ae_iff]
          simpa using stdGaussian_hyperplane_eq_zero hu
        filter_upwards [hnull] with g hg
        have hg0 : g ≠ 0 := fun h ↦ hg (by simp [h])
        have hπ0 : π₂ g ≠ 0 := fun h ↦ by
          have h0 : (π₂ g).ofLp 0 = 0 := by rw [h]; rfl
          exact hg (by simpa [π₂] using h0)
        have h1 : ⟪WithLp.toLp 2 ![1, 0], π₂ g⟫_ℝ = ⟪u, g⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two, π₂]
        have h2 : ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ], π₂ g⟫_ℝ = ⟪v, g⟫_ℝ := by
          rw [hv_decomp, inner_add_left, inner_smul_left, inner_smul_left,
              EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, Fin.sum_univ_two, π₂]
          ring
        have hsign_N {a : EuclideanSpace ℝ (Fin N)} :
            (0 ≤ ⟪a, (sphereDirection eN g : EuclideanSpace ℝ (Fin N))⟫_ℝ) ↔ (0 ≤ ⟪a, g⟫_ℝ) := by
          have hpos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
          have hmul :
              ‖g‖ * ⟪a, (sphereDirection eN g : EuclideanSpace ℝ (Fin N))⟫_ℝ = ⟪a, g⟫_ℝ := by
            rw [← real_inner_smul_right, norm_smul_sphereDirection]
          rw [← hmul]
          exact (mul_nonneg_iff_of_pos_left hpos).symm
        have hsign_2 {a : EuclideanSpace ℝ (Fin 2)} :
            (0 ≤ ⟪a, (sphereDirection e2 (π₂ g) : EuclideanSpace ℝ (Fin 2))⟫_ℝ) ↔
              (0 ≤ ⟪a, π₂ g⟫_ℝ) := by
          have hpos : 0 < ‖π₂ g‖ := norm_pos_iff.mpr hπ0
          have hmul :
              ‖π₂ g‖ * ⟪a, (sphereDirection e2 (π₂ g) : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
                ⟪a, π₂ g⟫_ℝ := by
            rw [← real_inner_smul_right, norm_smul_sphereDirection]
          rw [← hmul]
          exact (mul_nonneg_iff_of_pos_left hpos).symm
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq]
        have hu_iff :
            (0 ≤ ⟪u, (sphereDirection eN g : EuclideanSpace ℝ (Fin N))⟫_ℝ) ↔
            (0 ≤ ⟪WithLp.toLp 2 ![1, 0],
              (sphereDirection e2 (π₂ g) : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
          rw [hsign_N, hsign_2, h1]
        have hv_iff :
            (0 ≤ ⟪v, (sphereDirection eN g : EuclideanSpace ℝ (Fin N))⟫_ℝ) ↔
            (0 ≤ ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ],
              (sphereDirection e2 (π₂ g) : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
          rw [hsign_N, hsign_2, h2]
        simp only [hu_iff, hv_iff]
      change (uniformSphereMeasure (EuclideanSpace ℝ (Fin N))).real S_N = θ / Real.pi
      rw [Measure.real, hμ_eq, ← Measure.real]
      exact uniformSphereMeasure_cut_2d hθ0 hθπ

end SphericalCut

/-! ### Algorithm 1 Stage 1 and Lemma 5 (`lem:pr_cut`) -/

section Stage1

variable {V : Type*} {N : ℕ}

/-- Product probability measure for Stage 1 of Algorithm 1 (`main.tex:391`):
pick `a ∈ Fin 3` uniformly and `r ∈ S^{N-1}` uniformly. -/
noncomputable def roundingMeasure (N : ℕ) :
    Measure (Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))).prod
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N)))

local instance instIsProbabilityMeasure_uniformOn_fin3 :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

instance instIsProbabilityMeasure_roundingMeasure [NeZero N] :
    IsProbabilityMeasure (roundingMeasure N) := by
  unfold roundingMeasure
  infer_instance

/-- Random bit string `z_i = (sgn(v_{i,a} · r) + 1) / 2` produced in Stage 1 of Algorithm 1
(`main.tex:392`), encoded as `Bool` (`true` for `1`, `false` for `0`). -/
noncomputable def gwCutBit (sol : SdpSolution V N) (a : Fin 3)
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) (i : V) : Bool :=
  decide (0 ≤ ⟪sol.vVert i a, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ)

/-- Measurability of the Stage 1 rounding map `(a, r) ↦ gwCutBit sol a r`. -/
theorem measurable_gwCutBit (sol : SdpSolution V N) :
    Measurable (fun p : Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
      gwCutBit sol p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  intro s _
  have hpre :
      (fun p : Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 ↦
        gwCutBit sol p.1 p.2 i) ⁻¹' s =
      ⋃ a : Fin 3, ({a} : Set (Fin 3)) ×ˢ
        {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
          gwCutBit sol a r i ∈ s} := by
    ext ⟨a, r⟩; simp
  rw [hpre]
  refine MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod ?_
  have hA : MeasurableSet {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
      0 ≤ ⟪sol.vVert i a, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ} :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · convert MeasurableSet.univ using 1
    ext r; simp only [gwCutBit, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h : 0 ≤ ⟪sol.vVert i a, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ <;> simp [h, ht, hf]
  · convert hA using 1
    ext r; simp only [gwCutBit, Set.mem_ofPred_eq]
    by_cases h : 0 ≤ ⟪sol.vVert i a, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ <;> simp [h, ht, hf]
  · convert hA.compl using 1
    ext r; simp only [gwCutBit, Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases h : 0 ≤ ⟪sol.vVert i a, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ <;> simp [h, ht, hf]
  · convert MeasurableSet.empty using 1
    ext r; simp only [gwCutBit, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    by_cases h : 0 ≤ ⟪sol.vVert i a, (r : EuclideanSpace ℝ (Fin N))⟫_ℝ <;> simp [h, ht, hf]

/-- Measurability of the event `{p | z_i(p) ≠ z_j(p)}` under `roundingMeasure N`. -/
theorem measurableSet_cutEvent (sol : SdpSolution V N) (i j : V) :
    MeasurableSet {p : Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
      gwCutBit sol p.1 p.2 i ≠ gwCutBit sol p.1 p.2 j} := by
  have hEq :
      {p : Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
        gwCutBit sol p.1 p.2 i ≠ gwCutBit sol p.1 p.2 j} =
      ⋃ a : Fin 3, ({a} : Set (Fin 3)) ×ˢ
        {r : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1 |
          gwCutBit sol a r i ≠ gwCutBit sol a r j} := by
    ext ⟨a, r⟩
    simp
  rw [hEq]
  exact MeasurableSet.iUnion fun a ↦
    (measurableSet_singleton a).prod (measurableSet_sphere_cut (sol.vVert i a) (sol.vVert j a))

/-- Normalized inner product `γ_{ij} := -(v₀ + v_{ij}) · v₀ / (‖v₀ + v_{ij}‖ ‖v₀‖)`
(Algorithm 1 & Lemma 5, `main.tex:396, 434`). -/
noncomputable def sdpGamma (sol : SdpSolution V N) (e : Sym2 V) : ℝ :=
  -⟪sol.v0 + sdpEdgeVec sol e, sol.v0⟫_ℝ / (‖sol.v0 + sdpEdgeVec sol e‖ * ‖sol.v0‖)

/-- Equation `eq:main_gamma` (`main.tex:516`):
`γ_{ij} = -(1 + v_{ij} · v₀) / 2` for any feasible SDP solution and `i ≠ j`. -/
theorem sdpGamma_eq_neg_one_add_div_two {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    {i j : V} (hij : i ≠ j) :
    sdpGamma sol s(i, j) = -(1 + ⟪sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ) / 2 := by
  unfold sdpGamma
  rw [v0_add_sdpEdgeVec_norm hsol hij, hsol.norm_v0, mul_one, inner_add_left,
      real_inner_self_eq_norm_sq, hsol.norm_v0, one_pow]

/-- Bounds `-1 ≤ γ_{ij} ≤ 1` for any feasible SDP solution and `i ≠ j`. -/
theorem sdpGamma_bounds {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    {i j : V} (hij : i ≠ j) :
    -1 ≤ sdpGamma sol s(i, j) ∧ sdpGamma sol s(i, j) ≤ 1 := by
  rw [sdpGamma_eq_neg_one_add_div_two hsol hij]
  obtain ⟨hlo, hhi⟩ := inner_sdpEdgeVec_v0_bounds hsol hij
  constructor <;> linarith

/-- Equation `main.tex:519`: `(v₀ - v_{ij}) · v₀ = 2 (1 + γ_{ij})`. -/
theorem inner_v0_sub_sdpEdgeVec_eq {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    {i j : V} (hij : i ≠ j) :
    ⟪sol.v0 - sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ = 2 * (1 + sdpGamma sol s(i, j)) := by
  rw [sdpGamma_eq_neg_one_add_div_two hsol hij, inner_sub_left,
      real_inner_self_eq_norm_sq, hsol.norm_v0, one_pow]
  ring

/-- Exact cut probability formula in Stage 1 (`eq:cut_lem_line_3`, `main.tex:634`):
`Pr[z_i ≠ z_j] = (1 / 3) * ∑_{a ∈ Fin 3} arccos (v_{i,a} · v_{j,a}) / π`. -/
theorem cut_prob_eq_avg_arccos {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    (i j : V) :
    (roundingMeasure N).real
      {p | gwCutBit sol p.1 p.2 i ≠ gwCutBit sol p.1 p.2 j} =
      (1 / 3 : ℝ) * ∑ a : Fin 3, Real.arccos ⟪sol.vVert i a, sol.vVert j a⟫_ℝ / Real.pi := by
  have : NeZero N := hsol.neZero_dim
  let E : Set (Fin 3 × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    {p | gwCutBit sol p.1 p.2 i ≠ gwCutBit sol p.1 p.2 j}
  let E_a (a : Fin 3) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    {r | gwCutBit sol a r i ≠ gwCutBit sol a r j}
  have hdisj : Pairwise (Function.onFun Disjoint fun a : Fin 3 ↦ ({a} : Set (Fin 3)) ×ˢ E_a a) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨c, r⟩ ⟨hc1, -⟩ ⟨hc2, -⟩
    simp only [Set.mem_singleton_iff] at hc1 hc2
    exact hab (hc1.symm.trans hc2)
  have hmeas_a (a : Fin 3) : MeasurableSet (({a} : Set (Fin 3)) ×ˢ E_a a) :=
    (measurableSet_singleton a).prod (measurableSet_sphere_cut (sol.vVert i a) (sol.vVert j a))
  have hE_eq : E = ⋃ a : Fin 3, ({a} : Set (Fin 3)) ×ˢ E_a a := by
    ext ⟨a, r⟩
    simp [E, E_a]
  have hunif_sing (a : Fin 3) :
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)) {a} = (3 : ℝ≥0∞)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ]
    simp [div_eq_mul_inv]
  change (roundingMeasure N).real E = _
  rw [Measure.real, hE_eq, measure_iUnion hdisj hmeas_a, tsum_fintype]
  simp only [roundingMeasure, Measure.prod_prod, hunif_sing]
  rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [← Finset.mul_sum]
  congr 1
  · norm_num
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact uniformSphereMeasure_cut_prob (hsol.norm_vVert i a) (hsol.norm_vVert j a)

/-- **Lemma 5** (`lem:pr_cut`, `main.tex:431-444`):
For a feasible SDP solution and distinct vertices `i, j ∈ V`, the probability that Stage 1 of
Algorithm 1 cuts `(i, j)` satisfies
`Pr[z_i ≠ z_j] ≥ (α_GW / 3) * (2 + γ_{ij})`. -/
theorem cut_prob_ge {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    {i j : V} (hij : i ≠ j) :
    Real.goemansWilliamsonConstant / 3 * (2 + sdpGamma sol s(i, j)) ≤
      (roundingMeasure N).real
        {p | gwCutBit sol p.1 p.2 i ≠ gwCutBit sol p.1 p.2 j} := by
  rw [cut_prob_eq_avg_arccos hsol i j]
  have hgw (a : Fin 3) :
      Real.goemansWilliamsonConstant * ((1 - ⟪sol.vVert i a, sol.vVert j a⟫_ℝ) / 2) ≤
        Real.arccos ⟪sol.vVert i a, sol.vVert j a⟫_ℝ / Real.pi := by
    have hcs := abs_real_inner_le_norm (sol.vVert i a) (sol.vVert j a)
    rw [hsol.norm_vVert i a, hsol.norm_vVert j a, mul_one, abs_le] at hcs
    exact Real.goemansWilliamsonConstant_mul_le_arccos hcs.1 hcs.2
  have hsum :
      ∑ a : Fin 3, Real.goemansWilliamsonConstant * ((1 - ⟪sol.vVert i a, sol.vVert j a⟫_ℝ) / 2) =
        Real.goemansWilliamsonConstant * (2 + sdpGamma sol s(i, j)) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [Fin.sum_univ_three, hsol.inner_vVert_eq hij]
    rw [sdpGamma_eq_neg_one_add_div_two hsol hij, inner_sdpEdgeVec_left]
    ring
  calc Real.goemansWilliamsonConstant / 3 * (2 + sdpGamma sol s(i, j))
      = (1 / 3 : ℝ) * (Real.goemansWilliamsonConstant * (2 + sdpGamma sol s(i, j))) := by ring
    _ = (1 / 3 : ℝ) * ∑ a : Fin 3,
          Real.goemansWilliamsonConstant * ((1 - ⟪sol.vVert i a, sol.vVert j a⟫_ℝ) / 2) := by
          rw [hsum]
    _ ≤ (1 / 3 : ℝ) * ∑ a : Fin 3, Real.arccos ⟪sol.vVert i a, sol.vVert j a⟫_ℝ / Real.pi := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hgw a) (by norm_num)

end Stage1

end Papers.arxiv_2209_00789
