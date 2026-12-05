module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A smooth variational principle on Wasserstein space", arXiv:2209.15028,
   https://arxiv.org/abs/2209.15028, DOI: https://doi.org/10.1090/proc/16466. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15028.Defs

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution

/-!
# Metric Completeness and Topological Equivalence for Regularized Sliced Wasserstein Space

This module proves that for any $\sigma \ge 0$, the Gaussian-regularized sliced 2-Wasserstein
distance $SW_2^\sigma$ is a complete metric on $\mathcal{P}_2(\mathbb{R}^k)$ inducing the same
topology as the quadratic Wasserstein distance $W_2$, and constructs the complete $L^2$-product
space $[0, T] \times (\mathcal{P}_2(\mathbb{R}^k), SW_2^\sigma)$ associated with the parabolic
gauge function $\rho_\sigma$.

## Main declarations

- `Papers.arxiv_2209_15028.slicedWassersteinSq_eq_toReal_sphericalSlicedWassersteinEDist`,
  `Papers.arxiv_2209_15028.slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist`:
  bridge between the paper's $\frac{1}{2}$-normalized sliced Wasserstein distance and
  `MeasureTheory.sphericalSlicedWassersteinEDist 2`.
- `Papers.arxiv_2209_15028.regSlicedWassersteinDist_le_slicedWassersteinDist`,
  `Papers.arxiv_2209_15028.slicedWassersteinDist_le_dist`,
  `Papers.arxiv_2209_15028.regSlicedWassersteinDist_le_dist`: contraction inequalities
  $SW_2^\sigma(\mu, \nu) \le SW_2(\mu, \nu) \le \frac{1}{\sqrt{2}} d_{W_2}(\mu, \nu)$.
- `Papers.arxiv_2209_15028.regSlicedWassersteinDist_eq_zero_iff`: separation of points for
  $SW_2^\sigma$ via Cramér–Wold and characteristic-function cancellation.
- `Papers.arxiv_2209_15028.RegSlicedWassersteinSpace`: $\mathcal{P}_2(\mathbb{R}^k)$ equipped
  with the metric $SW_2^\sigma$, its `CompleteSpace` instance, and the homeomorphism
  `Papers.arxiv_2209_15028.RegSlicedWassersteinSpace.homeomorphP2` onto
  $\mathcal{P}_2(\mathbb{R}^k)$.
- `Papers.arxiv_2209_15028.TimeWassersteinSpace`: complete $L^2$-product metric space
  $[0, T] \times (\mathcal{P}_2(\mathbb{R}^k), SW_2^\sigma)$ realizing the parabolic gauge
  $\rho_\sigma$, and `Papers.arxiv_2209_15028.TimeWassersteinSpace.homeomorphProd` identifying
  its topology with $[0, T] \times \mathcal{P}_2(\mathbb{R}^k)$.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 2):
  - : `RegSlicedWassersteinSpace`,
    `RegSlicedWassersteinSpace.instMetricSpace`, `RegSlicedWassersteinSpace.instCompleteSpace`,
    `RegSlicedWassersteinSpace.homeomorphP2`.
  - Section 2 parabolic product space: `TimeWassersteinSpace`,
    `TimeWassersteinSpace.instMetricSpace`, `TimeWassersteinSpace.instCompleteSpace`,
    `TimeWassersteinSpace.dist_sq_eq_gaugeFunc`, `TimeWassersteinSpace.homeomorphProd`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15028

private lemma subsingleton_P2_zero : Subsingleton (P2 0) where
  allEq μ ν := by
    ext1
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have huniv : s = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
      rw [huniv, measure_univ, measure_univ]

/-! ### Comparison with spherical sliced Wasserstein and ambient Wasserstein distances -/

/-- Directional projection along a unit vector $\theta \in \mathcal{S}^{k-1}$ contracts the
2-Wasserstein distance: $d_{W_2}(\mu_\theta, \nu_\theta) \le d_{W_2}(\mu, \nu)$. -/
theorem dist_projMeasure_le_dist {k : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) :
    dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
      (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ≤ dist μ ν := by
  have hθ : ‖(θ : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := by simp
  have hW := TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist
    (measurable_projMap (θ : EuclideanSpace ℝ (Fin k))) (lipschitzWith_projMap hθ)
    (toMeasure μ) (toMeasure ν)
  rw [ENNReal.coe_one, one_mul, ← toMeasure_projMeasure, ← toMeasure_projMeasure] at hW
  rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def]
  exact ENNReal.toReal_mono
    (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν) hW

private lemma measurable_projectedWassersteinEDist_sphere {k : ℕ} (μ ν : P2 k) :
    Measurable fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      MeasureTheory.projectedWassersteinEDist 2
        (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫) (toMeasure μ) (toMeasure ν) := by
  have hm : Measurable (Function.uncurry
      fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
        (x : EuclideanSpace ℝ (Fin k)) ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫) :=
    (continuous_inner.comp (continuous_subtype_val.prodMap continuous_id)).measurable
  exact MeasureTheory.measurable_projectedWassersteinEDist hm 2 (toMeasure μ) (toMeasure ν)

private lemma projectedWassersteinEDist_inner_eq_dist {k : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) :
    (MeasureTheory.projectedWassersteinEDist 2
      (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫)
      (toMeasure μ) (toMeasure ν)).toReal =
    dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
      (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) := by
  have hfn : (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫) =
      projMap (θ : EuclideanSpace ℝ (Fin k)) := by
    ext x
    rw [projMap_def, real_inner_comm]
  rw [MeasureTheory.projectedWassersteinEDist_def, hfn, ← toMeasure_projMeasure,
    ← toMeasure_projMeasure, ← TauCeti.WassersteinSpace.dist_def]

private lemma integrable_sq_dist_projMeasure {k : ℕ} (μ ν : P2 k) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
        (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ^ 2) (sphereMeasure k) := by
  have hfun : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
        (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ^ 2) =
      fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        (MeasureTheory.projectedWassersteinEDist 2
          (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫)
          (toMeasure μ) (toMeasure ν)).toReal ^ 2 := by
    funext θ
    rw [projectedWassersteinEDist_inner_eq_dist]
  rw [hfun]
  refine Integrable.of_bound
    ((measurable_projectedWassersteinEDist_sphere μ ν).ennreal_toReal.pow_const
      2).aestronglyMeasurable
    (dist μ ν ^ 2) (.of_forall fun θ ↦ ?_)
  rw [projectedWassersteinEDist_inner_eq_dist, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (dist_projMeasure_le_dist θ μ ν) 2

/-- Exact identity relating `slicedWassersteinSq` to
`MeasureTheory.sphericalSlicedWassersteinEDist 2`. -/
theorem slicedWassersteinSq_eq_toReal_sphericalSlicedWassersteinEDist {k : ℕ} (μ ν : P2 k) :
    slicedWassersteinSq μ ν =
      (1 / 2 : ℝ) *
        (MeasureTheory.sphericalSlicedWassersteinEDist 2
          (toMeasure μ) (toMeasure ν)).toReal ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsp : sphereMeasure 0 = 0 := Subsingleton.elim _ _
    rw [slicedWassersteinSq_def, hsp, integral_zero_measure,
      MeasureTheory.sphericalSlicedWassersteinEDist_def, ← sphereMeasure_def 0, hsp,
      MeasureTheory.slicedWassersteinEDist_measure_zero]
    simp
  · have : NeZero k := ⟨hk.ne'⟩
    have hproj_eq : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        ENNReal.ofReal (dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
          (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ^ 2) =
          (MeasureTheory.projectedWassersteinEDist 2
            (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫)
            (toMeasure μ) (toMeasure ν)) ^ (2 : ℝ) := by
      intro θ
      have hfn : (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫) =
          projMap (θ : EuclideanSpace ℝ (Fin k)) := by
        ext x
        rw [projMap_def, real_inner_comm]
      rw [MeasureTheory.projectedWassersteinEDist_def, hfn, ← toMeasure_projMeasure,
        ← toMeasure_projMeasure, ← TauCeti.WassersteinSpace.edist_def, edist_dist,
        ENNReal.ofReal_pow dist_nonneg, ENNReal.rpow_two]
    have h_ofReal : ENNReal.ofReal (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
          (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ^ 2 ∂sphereMeasure k) =
        MeasureTheory.sphericalSlicedWassersteinEDist 2 (toMeasure μ) (toMeasure ν) ^ (2 : ℝ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_sq_dist_projMeasure μ ν)
        (.of_forall fun _ ↦ sq_nonneg _)]
      simp_rw [hproj_eq]
      rw [MeasureTheory.sphericalSlicedWassersteinEDist_eq_lintegral_rpow two_ne_zero
        ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, one_div,
        ENNReal.rpow_inv_rpow two_ne_zero, sphereMeasure_def k]
    have h_int := congrArg ENNReal.toReal h_ofReal
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ← ENNReal.toReal_rpow, Real.rpow_two] at h_int
    rw [slicedWassersteinSq_def, integral_const_mul, h_int]

/-- Exact identity relating `slicedWassersteinDist` to
`MeasureTheory.sphericalSlicedWassersteinEDist 2`. -/
theorem slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist {k : ℕ} (μ ν : P2 k) :
    slicedWassersteinDist μ ν =
      (1 / Real.sqrt 2) *
        (MeasureTheory.sphericalSlicedWassersteinEDist 2 (toMeasure μ) (toMeasure ν)).toReal := by
  rw [slicedWassersteinDist_def, slicedWassersteinSq_eq_toReal_sphericalSlicedWassersteinEDist,
    Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one,
    Real.sqrt_sq ENNReal.toReal_nonneg]

private lemma sphericalSlicedWassersteinEDist_two_ne_top {k : ℕ} (μ ν : P2 k) :
    MeasureTheory.sphericalSlicedWassersteinEDist 2 (toMeasure μ) (toMeasure ν) ≠ ∞ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsp : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 0)) = 0 :=
      Subsingleton.elim _ _
    rw [MeasureTheory.sphericalSlicedWassersteinEDist_def, hsp,
      MeasureTheory.slicedWassersteinEDist_measure_zero]
    exact ENNReal.zero_ne_top
  · have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
      have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
      infer_instance
    exact ne_top_of_le_ne_top
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)
      (MeasureTheory.sphericalSlicedWassersteinEDist_le_wassersteinEDist 2
        (toMeasure μ) (toMeasure ν))

/-- `slicedWassersteinDist` vanishes on the diagonal. -/
@[simp]
theorem slicedWassersteinDist_self {k : ℕ} (μ : P2 k) :
    slicedWassersteinDist μ μ = 0 := by
  simp [slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist]

/-- `slicedWassersteinDist` is symmetric. -/
theorem slicedWassersteinDist_comm {k : ℕ} (μ ν : P2 k) :
    slicedWassersteinDist μ ν = slicedWassersteinDist ν μ := by
  rw [slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist,
    slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist,
    MeasureTheory.sphericalSlicedWassersteinEDist_comm]

/-- Triangle inequality for `slicedWassersteinDist`. -/
theorem slicedWassersteinDist_triangle {k : ℕ} (μ ρ ν : P2 k) :
    slicedWassersteinDist μ ν ≤ slicedWassersteinDist μ ρ + slicedWassersteinDist ρ ν := by
  rw [slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist,
    slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist,
    slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htri := MeasureTheory.sphericalSlicedWassersteinEDist_triangle
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (toMeasure μ) (toMeasure ρ) (toMeasure ν)
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨sphericalSlicedWassersteinEDist_two_ne_top μ ρ,
     sphericalSlicedWassersteinEDist_two_ne_top ρ ν⟩) htri).trans_eq
    (ENNReal.toReal_add (sphericalSlicedWassersteinEDist_two_ne_top μ ρ)
      (sphericalSlicedWassersteinEDist_two_ne_top ρ ν))

/-- Upper bound $SW_2(\mu, \nu) \le \frac{1}{\sqrt{2}} d_{W_2}(\mu, \nu)$. -/
theorem slicedWassersteinDist_le_dist {k : ℕ} (μ ν : P2 k) :
    slicedWassersteinDist μ ν ≤ (1 / Real.sqrt 2) * dist μ ν := by
  rw [slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsp : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 0)) = 0 :=
      Subsingleton.elim _ _
    rw [MeasureTheory.sphericalSlicedWassersteinEDist_def, hsp,
      MeasureTheory.slicedWassersteinEDist_measure_zero]
    simp
  · have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
      have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
      infer_instance
    rw [TauCeti.WassersteinSpace.dist_def]
    exact ENNReal.toReal_mono
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν)
      (MeasureTheory.sphericalSlicedWassersteinEDist_le_wassersteinEDist 2
        (toMeasure μ) (toMeasure ν))

/-- Gaussian convolution does not increase squared sliced Wasserstein distance:
$SW_2^\sigma(\mu, \nu)^2 \le SW_2(\mu, \nu)^2$. -/
theorem regSlicedWassersteinSq_le_slicedWassersteinSq {k : ℕ} (σ : ℝ) (μ ν : P2 k) :
    regSlicedWassersteinSq σ μ ν ≤ slicedWassersteinSq μ ν := by
  rw [regSlicedWassersteinSq_def, slicedWassersteinSq_def, slicedWassersteinSq_def,
    integral_const_mul, integral_const_mul]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_sq_dist_projMeasure _ _) (integrable_sq_dist_projMeasure _ _)
      fun θ ↦ pow_le_pow_left₀ dist_nonneg ?_ 2) (by positivity)
  have hmap_conv (ρ : P2 k) :
      ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ ρ) :
        ProbabilityMeasure ℝ) : Measure ℝ) =
      ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) ρ : ProbabilityMeasure ℝ) : Measure ℝ) ∗
        ((toMeasure (gaussianLaw k σ)).map (projMap (θ : EuclideanSpace ℝ (Fin k)))) := by
    rw [toMeasure_projMeasure, toMeasure_projMeasure, toMeasure_gaussianConv,
      Measure.conv, Measure.conv, Measure.map_map (measurable_projMap _) measurable_add]
    have hprod_map : (((toMeasure ρ).prod (toMeasure (gaussianLaw k σ))).map
        (Prod.map (projMap (θ : EuclideanSpace ℝ (Fin k)))
          (projMap (θ : EuclideanSpace ℝ (Fin k))))) =
        ((toMeasure ρ).map (projMap (θ : EuclideanSpace ℝ (Fin k)))).prod
        ((toMeasure (gaussianLaw k σ)).map (projMap (θ : EuclideanSpace ℝ (Fin k)))) :=
      (Measure.map_prod_map _ _ (measurable_projMap _) (measurable_projMap _)).symm
    rw [← hprod_map, Measure.map_map measurable_add
      ((measurable_projMap _).prodMap (measurable_projMap _))]
    congr 1
    ext ⟨x, y⟩
    simp [projMap_def, inner_add_left]
  have hprob : IsProbabilityMeasure
      ((toMeasure (gaussianLaw k σ)).map (projMap (θ : EuclideanSpace ℝ (Fin k)))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_projMap _).aemeasurable).2 inferInstance
  rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def]
  refine ENNReal.toReal_mono
    (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist _ _) ?_
  rw [hmap_conv μ, hmap_conv ν]
  exact TauCeti.wassersteinEDist_conv_right_le measurable_edist _ _ _

/-- Regularized sliced Wasserstein distance is dominated by unregularized sliced Wasserstein
distance: $SW_2^\sigma(\mu, \nu) \le SW_2(\mu, \nu)$. -/
theorem regSlicedWassersteinDist_le_slicedWassersteinDist {k : ℕ} (σ : ℝ) (μ ν : P2 k) :
    regSlicedWassersteinDist σ μ ν ≤ slicedWassersteinDist μ ν := by
  rw [regSlicedWassersteinDist_def, slicedWassersteinDist_def, slicedWassersteinDist_def]
  exact Real.sqrt_le_sqrt (by simpa [regSlicedWassersteinSq_def] using
    regSlicedWassersteinSq_le_slicedWassersteinSq σ μ ν)

/-- Regularized sliced Wasserstein distance is dominated by ambient $W_2$ distance:
$SW_2^\sigma(\mu, \nu) \le d_{W_2}(\mu, \nu)$. -/
theorem regSlicedWassersteinDist_le_dist {k : ℕ} (σ : ℝ) (μ ν : P2 k) :
    regSlicedWassersteinDist σ μ ν ≤ dist μ ν := by
  calc regSlicedWassersteinDist σ μ ν
      ≤ slicedWassersteinDist μ ν := regSlicedWassersteinDist_le_slicedWassersteinDist σ μ ν
    _ ≤ (1 / Real.sqrt 2) * dist μ ν := slicedWassersteinDist_le_dist μ ν
    _ ≤ 1 * dist μ ν := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        rw [div_le_one (Real.sqrt_pos.mpr two_pos)]
        exact Real.one_le_sqrt.mpr (by norm_num)
    _ = dist μ ν := one_mul _

/-- `regSlicedWassersteinDist` vanishes on the diagonal. -/
@[simp]
theorem regSlicedWassersteinDist_self {k : ℕ} (σ : ℝ) (μ : P2 k) :
    regSlicedWassersteinDist σ μ μ = 0 := by
  rw [regSlicedWassersteinDist_def, slicedWassersteinDist_self]

/-- `regSlicedWassersteinDist` is symmetric. -/
theorem regSlicedWassersteinDist_comm {k : ℕ} (σ : ℝ) (μ ν : P2 k) :
    regSlicedWassersteinDist σ μ ν = regSlicedWassersteinDist σ ν μ := by
  rw [regSlicedWassersteinDist_def, regSlicedWassersteinDist_def, slicedWassersteinDist_comm]

/-- Triangle inequality for `regSlicedWassersteinDist`. -/
theorem regSlicedWassersteinDist_triangle {k : ℕ} (σ : ℝ) (μ ρ ν : P2 k) :
    regSlicedWassersteinDist σ μ ν ≤
      regSlicedWassersteinDist σ μ ρ + regSlicedWassersteinDist σ ρ ν := by
  rw [regSlicedWassersteinDist_def, regSlicedWassersteinDist_def, regSlicedWassersteinDist_def]
  exact slicedWassersteinDist_triangle _ _ _

/-! ### Separation of points via characteristic functions -/

/-- Gaussian convolution is injective on $\mathcal{P}_2(\mathbb{R}^k)$ for every
$\sigma \ge 0$. -/
theorem gaussianConv_injective {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    Function.Injective (gaussianConv (k := k) σ) := by
  intro μ ν h
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rwa [gaussianConv_zero μ, gaussianConv_zero ν] at h
  · have hm : toMeasure (gaussianConv σ μ) = toMeasure (gaussianConv σ ν) := by rw [h]
    rw [toMeasure_gaussianConv, toMeasure_gaussianConv, toMeasure_gaussianLaw_of_pos hσ_pos] at hm
    have hpsd : ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg σ)
    have hcf : charFun (toMeasure μ) = charFun (toMeasure ν) := by
      funext t
      have ht := congrFun (congrArg charFun hm) t
      rw [charFun_conv, charFun_conv, charFun_multivariateGaussian hpsd t] at ht
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) ht
    ext1
    exact ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun hcf)

/-- `slicedWassersteinDist` separates points on $\mathcal{P}_2(\mathbb{R}^k)$. -/
@[simp]
theorem slicedWassersteinDist_eq_zero_iff {k : ℕ} {μ ν : P2 k} :
    slicedWassersteinDist μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ slicedWassersteinDist_self μ⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact @Subsingleton.elim _ subsingleton_P2_zero μ ν
  · have : NeZero k := ⟨hk.ne'⟩
    rw [slicedWassersteinDist_eq_toReal_sphericalSlicedWassersteinEDist, mul_eq_zero] at h0
    have htoReal : (MeasureTheory.sphericalSlicedWassersteinEDist 2
        (toMeasure μ) (toMeasure ν)).toReal = 0 := h0.resolve_left (by positivity)
    have hed : MeasureTheory.sphericalSlicedWassersteinEDist 2
        (toMeasure μ) (toMeasure ν) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp htoReal |>.resolve_right
        (sphericalSlicedWassersteinEDist_two_ne_top μ ν)
    ext1
    exact ProbabilityMeasure.toMeasure_injective
      ((MeasureTheory.sphericalSlicedWassersteinEDist_eq_zero_iff two_ne_zero
        (toMeasure μ) (toMeasure ν)).mp hed)

/-- `slicedWassersteinSq` separates points on $\mathcal{P}_2(\mathbb{R}^k)$. -/
@[simp]
theorem slicedWassersteinSq_eq_zero_iff {k : ℕ} {μ ν : P2 k} :
    slicedWassersteinSq μ ν = 0 ↔ μ = ν := by
  rw [← slicedWassersteinDist_sq, sq_eq_zero_iff, slicedWassersteinDist_eq_zero_iff]

/-- Separation of points for $SW_2^\sigma$: for any $\sigma \ge 0$, $SW_2^\sigma(\mu, \nu) = 0$
if and only if $\mu = \nu$. -/
@[simp]
theorem regSlicedWassersteinDist_eq_zero_iff {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {μ ν : P2 k} :
    regSlicedWassersteinDist σ μ ν = 0 ↔ μ = ν := by
  rw [regSlicedWassersteinDist_def, slicedWassersteinDist_eq_zero_iff]
  exact (gaussianConv_injective hσ).eq_iff

/-- Separation of points for $(SW_2^\sigma)^2$. -/
@[simp]
theorem regSlicedWassersteinSq_eq_zero_iff {k : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) {μ ν : P2 k} :
    regSlicedWassersteinSq σ μ ν = 0 ↔ μ = ν := by
  rw [← regSlicedWassersteinDist_sq, sq_eq_zero_iff, regSlicedWassersteinDist_eq_zero_iff hσ]

/-! ### Metric space structure on $(\mathcal{P}_2(\mathbb{R}^k), SW_2^\sigma)$ -/

/-- The quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R}^k)$ equipped with the
Gaussian-regularized sliced 2-Wasserstein metric $SW_2^\sigma$. -/
@[ext]
structure RegSlicedWassersteinSpace (k : ℕ) (σ : ℝ) where
  /-- The underlying probability measure in $\mathcal{P}_2(\mathbb{R}^k)$. -/
  toP2 : P2 k

namespace RegSlicedWassersteinSpace

/-- Canonical bijection between $\mathcal{P}_2(\mathbb{R}^k)$ and
`RegSlicedWassersteinSpace k σ`. -/
def ofP2 (k : ℕ) (σ : ℝ) : P2 k ≃ RegSlicedWassersteinSpace k σ where
  toFun := mk
  invFun := toP2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Metric space structure on `RegSlicedWassersteinSpace k σ` given by $SW_2^\sigma$. -/
noncomputable instance instMetricSpace {k : ℕ} {σ : ℝ} [Fact (0 ≤ σ)] :
    MetricSpace (RegSlicedWassersteinSpace k σ) where
  dist x y := regSlicedWassersteinDist σ x.toP2 y.toP2
  dist_self x := regSlicedWassersteinDist_self σ x.toP2
  dist_comm x y := regSlicedWassersteinDist_comm σ x.toP2 y.toP2
  dist_triangle x y z := regSlicedWassersteinDist_triangle σ x.toP2 y.toP2 z.toP2
  eq_of_dist_eq_zero {x y} h := by
    ext1
    exact (regSlicedWassersteinDist_eq_zero_iff (Fact.out : 0 ≤ σ)).mp h

/-- Definitional distance formula on `RegSlicedWassersteinSpace k σ`. -/
@[simp]
theorem dist_def {k : ℕ} {σ : ℝ} [Fact (0 ≤ σ)]
    (x y : RegSlicedWassersteinSpace k σ) :
    dist x y = regSlicedWassersteinDist σ x.toP2 y.toP2 :=
  rfl

/-- The canonical identification `ofP2 k σ : P2 k → RegSlicedWassersteinSpace k σ` is
`1`-Lipschitz. -/
theorem lipschitzWith_ofP2 (k : ℕ) (σ : ℝ) [Fact (0 ≤ σ)] :
    LipschitzWith 1 (ofP2 k σ) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_def]
  exact regSlicedWassersteinDist_le_dist σ μ ν

end RegSlicedWassersteinSpace

/-! ### Completeness and topological equivalence (Lemma 2.1) -/

private lemma exists_strictMono_dist_le_half_pow {α : Type*} [PseudoMetricSpace α]
    {u : ℕ → α} (hu : CauchySeq u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, dist (u (φ m)) (u (φ (m + 1))) ≤ (1 / 2 : ℝ) ^ m := by
  choose N hN using fun m : ℕ ↦ Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ m) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun m prev ↦ max (prev + 1) (N (m + 1)))
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hge : ∀ m : ℕ, N m ≤ φ m := fun m ↦ by cases m <;> simp [φ]
  exact ⟨φ, hmono, fun m ↦
    (hN m (φ m) (hge m) (φ (m + 1)) ((hge m).trans (hmono (Nat.lt_succ_self m)).le)).le⟩

private lemma ae_summable_dist_projMeasure_of_fastCauchy {k : ℕ} [NeZero k]
    {ν : ℕ → P2 k}
    (hν : ∀ m : ℕ, slicedWassersteinDist (ν m) (ν (m + 1)) ≤ (1 / 2 : ℝ) ^ m) :
    ∀ᵐ θ ∂sphereMeasure k,
      Summable (fun m : ℕ ↦
        dist (projMeasure θ.1 (ν m)) (projMeasure θ.1 (ν (m + 1)))) := by
  let f : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → ℝ := fun m θ ↦
    dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) (ν m))
      (projMeasure (θ : EuclideanSpace ℝ (Fin k)) (ν (m + 1)))
  have hf_meas : ∀ m : ℕ, Measurable (f m) := by
    intro m
    have hfun : f m = fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        (MeasureTheory.projectedWassersteinEDist 2
          (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫)
          (toMeasure (ν m)) (toMeasure (ν (m + 1)))).toReal := by
      funext θ
      rw [projectedWassersteinEDist_inner_eq_dist]
    rw [hfun]
    exact (measurable_projectedWassersteinEDist_sphere (ν m) (ν (m + 1))).ennreal_toReal
  have hf_int : ∀ m : ℕ, Integrable (f m) (sphereMeasure k) := fun m ↦
    Integrable.of_bound (hf_meas m).aestronglyMeasurable (dist (ν m) (ν (m + 1)))
      (.of_forall fun θ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
        exact dist_projMeasure_le_dist θ (ν m) (ν (m + 1)))
  have hf_bound : ∀ m : ℕ, ∫ θ, f m θ ∂sphereMeasure k ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro m
    let r : ℝ := (1 / 2 : ℝ) ^ m
    have hr : 0 < r := by dsimp [r]; positivity
    have hpt : ∀ θ, f m θ ≤ (f m θ ^ 2 + r ^ 2) / (2 * r) := by
      intro θ
      have hsq : 0 ≤ (f m θ - r) ^ 2 := sq_nonneg _
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hsq2 : ∫ θ, f m θ ^ 2 ∂sphereMeasure k ≤ 2 * r ^ 2 := by
      have hsw := pow_le_pow_left₀ (slicedWassersteinDist_nonneg _ _) (hν m) 2
      rw [slicedWassersteinDist_sq, slicedWassersteinSq_def, integral_const_mul] at hsw
      dsimp [r]
      linarith
    calc ∫ θ, f m θ ∂sphereMeasure k
        ≤ ∫ θ, (f m θ ^ 2 + r ^ 2) / (2 * r) ∂sphereMeasure k :=
          integral_mono (hf_int m)
            (((integrable_sq_dist_projMeasure (ν m) (ν (m + 1))).add
              (integrable_const (r ^ 2))).div_const (2 * r)) hpt
      _ = ((∫ θ, f m θ ^ 2 ∂sphereMeasure k) + r ^ 2) / (2 * r) := by
          rw [integral_div, integral_add (integrable_sq_dist_projMeasure (ν m) (ν (m + 1)))
            (integrable_const (r ^ 2)), integral_const, probReal_univ, one_smul]
      _ ≤ (2 * r ^ 2 + r ^ 2) / (2 * r) := by gcongr
      _ = (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
          dsimp [r]
          field_simp
          norm_num
  have htsum_lt :
      ∫⁻ θ, (∑' m : ℕ, ENNReal.ofReal (f m θ)) ∂sphereMeasure k < ∞ := by
    calc ∫⁻ θ, (∑' m : ℕ, ENNReal.ofReal (f m θ)) ∂sphereMeasure k
        = ∑' m : ℕ, ∫⁻ θ, ENNReal.ofReal (f m θ) ∂sphereMeasure k :=
          lintegral_tsum fun m ↦ (hf_meas m).ennreal_ofReal.aemeasurable
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (3 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) ^ m := by
          refine tsum_le_tsum fun m ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hf_int m) (.of_forall fun _ ↦ dist_nonneg)]
          refine (ENNReal.ofReal_le_ofReal (hf_bound m)).trans_eq ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      _ = ENNReal.ofReal (3 / 2 : ℝ) * ∑' m : ℕ, ENNReal.ofReal (1 / 2 : ℝ) ^ m :=
          ENNReal.tsum_mul_left
      _ < ∞ := by
          rw [ENNReal.tsum_geometric]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
  filter_upwards [ae_lt_top (Measurable.tsum fun m ↦ (hf_meas m).ennreal_ofReal)
    htsum_lt.ne] with θ hθ
  simpa [f, ENNReal.toReal_ofReal dist_nonneg] using ENNReal.summable_toReal hθ.ne

private lemma exists_spanning_sphere_directions {k : ℕ} [NeZero k]
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)}
    (hS : ∀ᵐ θ ∂sphereMeasure k, θ ∈ S) :
    ∃ (θ : Fin k → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (C : ℝ),
      (∀ i : Fin k, θ i ∈ S) ∧ 0 < C ∧
      ∀ x : EuclideanSpace ℝ (Fin k),
        ‖x‖ ^ 2 ≤ C * ∑ i : Fin k, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 := by
  let e : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let gram : (Fin k → EuclideanSpace ℝ (Fin k)) → Matrix (Fin k) (Fin k) ℝ :=
    fun v i j ↦ ⟪e i, v j⟫
  have hgram_cont : Continuous gram :=
    continuous_matrix fun i j ↦ continuous_const.inner (continuous_apply j)
  have hgram_e : gram e = 1 := by
    ext i j
    simp [gram, e, EuclideanSpace.inner_single_left, Matrix.one_apply]
  have hopen : IsOpen {v : Fin k → EuclideanSpace ℝ (Fin k) | (gram v).det ≠ 0} :=
    isOpen_ne.preimage (Continuous.matrix_det hgram_cont)
  obtain ⟨I, W, hprop⟩ := isOpen_pi_iff.mp hopen e (by simp [hgram_e])
  have hW_open : ∀ a ∈ I, IsOpen (W a) := fun a ha ↦ (hprop.1 a ha).1
  have heW : ∀ a ∈ I, e a ∈ W a := fun a ha ↦ (hprop.1 a ha).2
  have hW_sub : ((↑I : Set (Fin k)).pi W) ⊆ {v | (gram v).det ≠ 0} := hprop.2
  have hpick : ∀ i : Fin k, ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      u ∈ S ∧ (i ∈ I → (u : EuclideanSpace ℝ (Fin k)) ∈ W i) := by
    intro i
    let ei : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := ⟨e i, by simp [e]⟩
    by_cases hi : i ∈ I
    · let V : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → EuclideanSpace ℝ (Fin k)) ⁻¹' W i
      have hV_ne : sphereMeasure k V ≠ 0 := by
        have hsupp : ei ∈ (sphereMeasure k).support := by
          rw [sphereMeasure_def, TauCeti.Probability.support_uniformSphereMeasure]
          exact mem_univ ei
        exact ((Measure.mem_support_iff_forall ei).mp hsupp V
          (((hW_open i hi).preimage continuous_subtype_val).mem_nhds (heW i hi))).ne'
      have hV_inter : (V ∩ S).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub : V ⊆ Sᶜ := by
          intro u hu hmem
          have : u ∈ V ∩ S := ⟨hu, hmem⟩
          rw [hempty] at this
          exact this
        exact hV_ne (measure_mono_null hsub hS)
      obtain ⟨u, huV, huS⟩ := hV_inter
      exact ⟨u, huS, fun _ ↦ huV⟩
    · have hS_ne : S.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have h0 : sphereMeasure k Sᶜ = 0 := hS
        rw [hempty, Set.compl_empty, measure_univ] at h0
        exact one_ne_zero h0
      obtain ⟨u, huS⟩ := hS_ne
      exact ⟨u, huS, fun h ↦ (hi h).elim⟩
  choose θ hθS hθW using hpick
  have hdet : (gram fun j ↦ (θ j : EuclideanSpace ℝ (Fin k))).det ≠ 0 :=
    hW_sub fun i hi ↦ hθW i hi
  let Φ : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun x ↦ ∑ i : Fin k, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2
  have hΦ_cont : Continuous Φ := by
    have hΦ_eq : Φ = fun x ↦ ∑ i : Fin k, ⟪x, (θ i : EuclideanSpace ℝ (Fin k))⟫ ^ 2 := by
      ext x
      simp [Φ, projMap_def]
    rw [hΦ_eq]
    fun_prop
  have hΦ_pos : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1, 0 < Φ x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩
    have hnot_all_zero : ¬ ∀ i : Fin k, projMap (θ i : EuclideanSpace ℝ (Fin k)) x = 0 := by
      intro hall
      let A : Matrix (Fin k) (Fin k) ℝ :=
        Matrix.transpose (gram fun j ↦ (θ j : EuclideanSpace ℝ (Fin k)))
      have hmul : A.mulVec x.ofLp = 0 := by
        ext i
        change ∑ j : Fin k, A i j * x.ofLp j = 0
        have hx_exp : x = ∑ j : Fin k, (x.ofLp j) • e j := by
          ext m
          simp [e, Pi.single_apply]
        have hzero_i := hall i
        rw [projMap_def, hx_exp, sum_inner] at hzero_i
        simp only [A, gram, real_inner_smul_left, mul_comm] at hzero_i ⊢
        exact hzero_i
      have hx0 : x.ofLp = 0 :=
        Matrix.mulVec_injective_of_isUnit
          ((Matrix.isUnit_iff_isUnit_det A).mpr
            (isUnit_iff_ne_zero.mpr (by simpa [A, Matrix.det_transpose] using hdet)))
          (by simpa using hmul)
      exact hx_ne (by ext j; exact congrFun hx0 j)
    push Not at hnot_all_zero
    obtain ⟨i₀, hi₀⟩ := hnot_all_zero
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum
        (f := fun i : Fin k ↦ projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hsp_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1).Nonempty :=
    ⟨e ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩, by simp [e]⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin k)) 1).exists_isMinOn hsp_ne hΦ_cont.continuousOn
  refine ⟨θ, (Φ u₀)⁻¹, hθS, inv_pos.mpr (hΦ_pos u₀ hu₀_mem), fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp [Φ, projMap_def]
  · let u : EuclideanSpace ℝ (Fin k) := ‖x‖⁻¹ • x
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hΦ_u : Φ u = (‖x‖⁻¹) ^ 2 * Φ x := by
      simp only [Φ, u, projMap_def, real_inner_smul_left, mul_pow, Finset.mul_sum]
    have hle : Φ u₀ ≤ (‖x‖⁻¹) ^ 2 * Φ x := hΦ_u ▸ hu₀_min hu_mem
    have hmul_le : Φ u₀ * ‖x‖ ^ 2 ≤ Φ x := by
      have h1 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hcancel : (‖x‖⁻¹) ^ 2 * Φ x * ‖x‖ ^ 2 = Φ x := by field_simp
      linarith
    have hinv_cancel : (Φ u₀)⁻¹ * Φ u₀ = 1 := inv_mul_cancel₀ (hΦ_pos u₀ hu₀_mem).ne'
    calc ‖x‖ ^ 2 = ((Φ u₀)⁻¹ * Φ u₀) * ‖x‖ ^ 2 := by rw [hinv_cancel, one_mul]
      _ = (Φ u₀)⁻¹ * (Φ u₀ * ‖x‖ ^ 2) := by ring
      _ ≤ (Φ u₀)⁻¹ * Φ x :=
          mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr (hΦ_pos u₀ hu₀_mem).le)

private lemma exists_tail_bound_of_dir_tail_bound {k : ℕ} [NeZero k]
    {ν : ℕ → P2 k} {θ : Fin k → Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1} {C : ℝ}
    (hC : 0 < C)
    (hspan : ∀ x : EuclideanSpace ℝ (Fin k),
      ‖x‖ ^ 2 ≤ C * ∑ i : Fin k, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2)
    (hdir : ∀ (i : Fin k) (ε : ℝ≥0∞), 0 < ε → ∃ R : ℝ≥0, ∀ m : ℕ,
      ∫⁻ y in {y : ℝ | R ≤ nndist 0 y}, edist 0 y ^ (2 : ℝ)
        ∂((projMeasure (θ i : EuclideanSpace ℝ (Fin k)) (ν m) : ProbabilityMeasure ℝ) :
          Measure ℝ) ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ m : ℕ,
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin k) | R ≤ nndist 0 x}, edist 0 x ^ (2 : ℝ)
        ∂(toMeasure (ν m)) ≤ ε := by
  intro ε hε
  obtain ⟨ε₁, hε₁_pos, hε₁_lt⟩ := exists_between hε
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne k))
  let ε₀ : ℝ := ε₁.toReal / (2 * C * (k : ℝ))
  have hε₀_pos : 0 < ε₀ := by
    have h1 : 0 < ε₁.toReal := ENNReal.toReal_pos hε₁_pos.ne' (lt_of_lt_of_le hε₁_lt le_top).ne
    dsimp [ε₀]; positivity
  choose R_dir hR_dir using fun i : Fin k ↦
    hdir i (ENNReal.ofReal ε₀) (ENNReal.ofReal_pos.mpr hε₀_pos)
  let R₀ : ℝ≥0 := Finset.univ.sup R_dir
  let R : ℝ≥0 := Real.toNNReal (Real.sqrt (2 * C * (k : ℝ)) * (R₀ : ℝ)) + 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp [R]; positivity
  have hR_sq : 2 * C * (k : ℝ) * (R₀ : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have h1 : Real.sqrt (2 * C * (k : ℝ)) * (R₀ : ℝ) ≤ (R : ℝ) := by
      dsimp [R]
      linarith [le_max_left (Real.sqrt (2 * C * (k : ℝ)) * (R₀ : ℝ)) 0]
    calc 2 * C * (k : ℝ) * (R₀ : ℝ) ^ 2
        = (Real.sqrt (2 * C * (k : ℝ)) * (R₀ : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  refine ⟨R, fun m ↦ ?_⟩
  let ρ := toMeasure (ν m)
  let A : Set (EuclideanSpace ℝ (Fin k)) := {x | (R : ℝ) ≤ ‖x‖}
  have hA_eq : {x : EuclideanSpace ℝ (Fin k) | R ≤ nndist 0 x} = A := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nndist, dist_zero_left]
  rw [hA_eq]
  have hint_norm : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) ρ :=
    integrable_norm_sq_toMeasure (ν m)
  have hint_dir : ∀ i : Fin k,
      Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
        projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2) ρ := fun i ↦
    hint_norm.mono' ((measurable_projMap _).pow_const 2).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), projMap_def]
        have hθi : ‖(θ i : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
        have habs : |⟪x, (θ i : EuclideanSpace ℝ (Fin k))⟫| ≤ ‖x‖ := by
          simpa [hθi] using abs_real_inner_le_norm x (θ i : EuclideanSpace ℝ (Fin k))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2)
  have h_ofReal : ∫⁻ x in A, edist 0 x ^ (2 : ℝ) ∂ρ =
      ENNReal.ofReal (∫ x in A, ‖x‖ ^ 2 ∂ρ) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin k) ↦ edist 0 x ^ (2 : ℝ)) =
        fun x ↦ ENNReal.ofReal (‖x‖ ^ 2) := by
      ext x
      rw [edist_dist, dist_zero_left, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hfun, ofReal_integral_eq_lintegral_ofReal hint_norm.integrableOn
      (.of_forall fun _ ↦ sq_nonneg _)]
  rw [h_ofReal]
  have hdir_real : ∀ i : Fin k,
      ∫ x in {x : EuclideanSpace ℝ (Fin k) | (R_dir i : ℝ) ≤
        |projMap (θ i : EuclideanSpace ℝ (Fin k)) x|},
        projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ ≤ ε₀ := by
    intro i
    have hmap := hR_dir i m
    simp only [toMeasure_projMeasure] at hmap
    let Bi : Set ℝ := {y : ℝ | R_dir i ≤ nndist 0 y}
    have hBi_meas : MeasurableSet Bi := measurableSet_le measurable_const
      (measurable_nndist.comp (measurable_const.prodMk measurable_id))
    have hpre : projMap (θ i : EuclideanSpace ℝ (Fin k)) ⁻¹' Bi =
        {x : EuclideanSpace ℝ (Fin k) | (R_dir i : ℝ) ≤
          |projMap (θ i : EuclideanSpace ℝ (Fin k)) x|} := by
      ext x
      rw [mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← NNReal.coe_le_coe,
        coe_nndist, dist_zero_left, Real.norm_eq_abs]
    have hg : Measurable (fun y : ℝ ↦ edist (0 : ℝ) y ^ (2 : ℝ)) := by fun_prop
    rw [setLIntegral_map hBi_meas hg (measurable_projMap _)] at hmap
    have hfun : (fun x : EuclideanSpace ℝ (Fin k) ↦
        edist (0 : ℝ) (projMap (θ i : EuclideanSpace ℝ (Fin k)) x) ^ (2 : ℝ)) =
        fun x ↦ ENNReal.ofReal (projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2) := by
      ext x
      rw [edist_dist, dist_zero_left, Real.norm_eq_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hpre, hfun, ← ofReal_integral_eq_lintegral_ofReal (hint_dir i).integrableOn
      (.of_forall fun _ ↦ sq_nonneg _)] at hmap
    exact (ENNReal.ofReal_le_ofReal_iff hε₀_pos.le).mp hmap
  set J : ℝ := ∫ x in A, ‖x‖ ^ 2 ∂ρ
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const measurable_norm
  have hmarkov : (R : ℝ) ^ 2 * ρ.real A ≤ J := by
    have h1 := setIntegral_mono_on (integrableOn_const (by finiteness)) hint_norm.integrableOn
      hA_meas fun x hx ↦ pow_le_pow_left₀ hR_pos.le hx 2
    simpa [Measure.real, smul_eq_mul, mul_comm] using h1
  have hJ_le : J ≤ C * (k : ℝ) * ε₀ + (1 / 2 : ℝ) * J := by
    have hsum : J ≤ C * ∑ i : Fin k, ∫ x in A,
        projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ := by
      calc J ≤ ∫ x in A, C * ∑ i : Fin k,
            projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ :=
          setIntegral_mono_on hint_norm.integrableOn
            ((integrable_finsetSum _ fun i _ ↦ hint_dir i).const_mul C).integrableOn
            hA_meas fun x _ ↦ hspan x
        _ = C * ∑ i : Fin k, ∫ x in A, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hint_dir i).integrableOn]
    have hcomp : ∀ i : Fin k,
        ∫ x in A, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ ≤
          ε₀ + (R₀ : ℝ) ^ 2 * ρ.real A := by
      intro i
      let Bi : Set (EuclideanSpace ℝ (Fin k)) :=
        {x | (R_dir i : ℝ) ≤ |projMap (θ i : EuclideanSpace ℝ (Fin k)) x|}
      have hBi_meas : MeasurableSet Bi :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_projMap _))
      have hsplit : ∫ x in A, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ =
          (∫ x in A ∩ Bi, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ) +
          (∫ x in A \ Bi, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ) := by
        rw [← integral_add_compl hBi_meas (hint_dir i).integrableOn,
          Measure.restrict_restrict hBi_meas, Measure.restrict_restrict hBi_meas.compl,
          Set.inter_comm Bi A, Set.inter_comm Biᶜ A, ← Set.sdiff_eq]
      rw [hsplit]
      have h1 : ∫ x in A ∩ Bi, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ ≤ ε₀ :=
        (setIntegral_mono_set (hint_dir i).integrableOn (.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ (h : _ ∈ A ∩ Bi) ↦ h.2)).trans (hdir_real i)
      have h2 : ∫ x in A \ Bi, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ ≤
          (R₀ : ℝ) ^ 2 * ρ.real A := by
        have hpt : ∀ x ∈ A \ Bi,
            projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ≤ (R₀ : ℝ) ^ 2 := by
          intro x hx
          have hlt : |projMap (θ i : EuclideanSpace ℝ (Fin k)) x| < (R_dir i : ℝ) := not_le.mp hx.2
          have hle_R₀ : (R_dir i : ℝ) ≤ (R₀ : ℝ) :=
            NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))
          calc projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2
              = |projMap (θ i : EuclideanSpace ℝ (Fin k)) x| ^ 2 := (sq_abs _).symm
            _ ≤ (R₀ : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hlt.le.trans hle_R₀) 2
        calc ∫ x in A \ Bi, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ
            ≤ ∫ _ in A \ Bi, (R₀ : ℝ) ^ 2 ∂ρ :=
              setIntegral_mono_on (hint_dir i).integrableOn
                (integrableOn_const (by finiteness)) (hA_meas.diff hBi_meas) hpt
          _ = (R₀ : ℝ) ^ 2 * ρ.real (A \ Bi) := by simp [Measure.real, smul_eq_mul, mul_comm]
          _ ≤ (R₀ : ℝ) ^ 2 * ρ.real A :=
              mul_le_mul_of_nonneg_left (measureReal_mono Set.sdiff_subset) (sq_nonneg _)
      linarith
    have hsum2 : ∑ i : Fin k, ∫ x in A, projMap (θ i : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂ρ ≤
        (k : ℝ) * (ε₀ + (R₀ : ℝ) ^ 2 * ρ.real A) := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      linarith
    have hhalf : C * (k : ℝ) * ((R₀ : ℝ) ^ 2 * ρ.real A) ≤ (1 / 2 : ℝ) * J := by
      calc C * (k : ℝ) * ((R₀ : ℝ) ^ 2 * ρ.real A)
          = (1 / 2 : ℝ) * ((2 * C * (k : ℝ) * (R₀ : ℝ) ^ 2) * ρ.real A) := by ring
        _ ≤ (1 / 2 : ℝ) * ((R : ℝ) ^ 2 * ρ.real A) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hR_sq measureReal_nonneg) (by positivity)
        _ ≤ (1 / 2 : ℝ) * J := mul_le_mul_of_nonneg_left hmarkov (by positivity)
    nlinarith
  have hJ_bound : J ≤ ε₁.toReal := by
    dsimp [ε₀] at hJ_le
    have hdiv : C * (k : ℝ) * (ε₁.toReal / (2 * C * (k : ℝ))) = (1 / 2 : ℝ) * ε₁.toReal := by
      field_simp
    linarith
  exact (ENNReal.ofReal_le_ofReal hJ_bound).trans_eq
    (ENNReal.ofReal_toReal (lt_of_lt_of_le hε₁_lt le_top).ne) |>.trans hε₁_lt.le

private lemma exists_tail_bound_of_gaussianConv_tail_bound {k : ℕ} (σ : ℝ)
    {μ : ℕ → P2 k}
    (hconv : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ m : ℕ,
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin k) | R ≤ nndist 0 x}, edist 0 x ^ (2 : ℝ)
        ∂(toMeasure (gaussianConv σ (μ m))) ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ m : ℕ,
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin k) | R ≤ nndist 0 x}, edist 0 x ^ (2 : ℝ)
        ∂(toMeasure (μ m)) ≤ ε := by
  intro ε hε
  obtain ⟨ε₁, hε₁_pos, hε₁_lt⟩ := exists_between hε
  let γ : Measure (EuclideanSpace ℝ (Fin k)) := toMeasure (gaussianLaw k σ)
  have hint_γ : Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦ ‖y‖ ^ 2) γ :=
    integrable_norm_sq_toMeasure (gaussianLaw k σ)
  let M₂ : ℝ := ∫ y : EuclideanSpace ℝ (Fin k), ‖y‖ ^ 2 ∂γ
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hε₁_real : 0 < ε₁.toReal :=
    ENNReal.toReal_pos hε₁_pos.ne' (lt_of_lt_of_le hε₁_lt le_top).ne
  obtain ⟨R₁, hR₁⟩ := hconv (ENNReal.ofReal (ε₁.toReal / 8))
    (ENNReal.ofReal_pos.mpr (by positivity))
  let R : ℝ≥0 := max (4 * R₁) (Real.toNNReal (Real.sqrt (4 * M₂)) + 1)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by
    have : 0 < (Real.toNNReal (Real.sqrt (4 * M₂)) + 1 : ℝ≥0) := by positivity
    exact lt_of_lt_of_le (NNReal.coe_pos.mpr this) (NNReal.coe_le_coe.mpr (le_max_right _ _))
  have hR_M₂ : 4 * M₂ ≤ (R : ℝ) ^ 2 := by
    have h1 : Real.sqrt (4 * M₂) ≤ (R : ℝ) := by
      have h2 : Real.sqrt (4 * M₂) ≤ (Real.toNNReal (Real.sqrt (4 * M₂)) + 1 : ℝ≥0) := by
        rw [NNReal.coe_add, NNReal.coe_one]
        linarith [Real.le_coe_toNNReal (Real.sqrt (4 * M₂))]
      exact h2.trans (NNReal.coe_le_coe.mpr (le_max_right _ _))
    calc 4 * M₂ = Real.sqrt (4 * M₂) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hR_R₁ : 4 * (R₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_max_left (4 * R₁) _
  refine ⟨R, fun m ↦ ?_⟩
  let ρ := toMeasure (μ m)
  let A : Set (EuclideanSpace ℝ (Fin k)) := {x | (R : ℝ) ≤ ‖x‖}
  have hA_eq : {x : EuclideanSpace ℝ (Fin k) | R ≤ nndist 0 x} = A := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nndist, dist_zero_left]
  rw [hA_eq]
  have hint_ρ : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) ρ :=
    integrable_norm_sq_toMeasure (μ m)
  have h_ofReal : ∫⁻ x in A, edist 0 x ^ (2 : ℝ) ∂ρ =
      ENNReal.ofReal (∫ x in A, ‖x‖ ^ 2 ∂ρ) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin k) ↦ edist 0 x ^ (2 : ℝ)) =
        fun x ↦ ENNReal.ofReal (‖x‖ ^ 2) := by
      ext x
      rw [edist_dist, dist_zero_left, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hfun, ofReal_integral_eq_lintegral_ofReal hint_ρ.integrableOn
      (.of_forall fun _ ↦ sq_nonneg _)]
  rw [h_ofReal]
  let P := ρ.prod γ
  have hint_1 : Integrable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ‖z.1‖ ^ 2) P := hint_ρ.comp_fst γ
  have hint_2 : Integrable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ‖z.2‖ ^ 2) P := hint_γ.comp_snd ρ
  have hint_sum : Integrable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ‖z.1 + z.2‖ ^ 2) P := by
    refine ((hint_1.const_mul 2).add (hint_2.const_mul 2)).mono'
      (by fun_prop) (.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri : ‖z.1 + z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_add_le z.1 z.2
    have hsq : ‖z.1 + z.2‖ ^ 2 ≤ (‖z.1‖ + ‖z.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
  let A_prod : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) := A ×ˢ Set.univ
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const measurable_norm
  set J : ℝ := ∫ x in A, ‖x‖ ^ 2 ∂ρ
  have hJ_prod : J = ∫ z in A_prod, ‖z.1‖ ^ 2 ∂P := by
    dsimp [J, P, A_prod]
    rw [setIntegral_prod _ hint_1.integrableOn]
    simp only [setIntegral_const, probReal_univ, one_smul]
  have hmarkov : (R : ℝ) ^ 2 * ρ.real A ≤ J := by
    have h1 := setIntegral_mono_on (integrableOn_const (by finiteness)) hint_ρ.integrableOn
      hA_meas fun x hx ↦ pow_le_pow_left₀ hR_pos.le hx 2
    simpa [Measure.real, smul_eq_mul, mul_comm] using h1
  let B : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
    {z | (R₁ : ℝ) ≤ ‖z.1 + z.2‖}
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const (measurable_norm.comp measurable_add)
  have hconv_tail : ∫ z in B, ‖z.1 + z.2‖ ^ 2 ∂P ≤ ε₁.toReal / 8 := by
    have hmap := hR₁ m
    rw [toMeasure_gaussianConv, Measure.conv] at hmap
    let B₁ : Set (EuclideanSpace ℝ (Fin k)) := {w | R₁ ≤ nndist 0 w}
    have hB₁_meas : MeasurableSet B₁ := measurableSet_le measurable_const
      (measurable_nndist.comp (measurable_const.prodMk measurable_id))
    have hpre : (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        z.1 + z.2) ⁻¹' B₁ = B := by
      ext z
      rw [mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← NNReal.coe_le_coe,
        coe_nndist, dist_zero_left]
    have hg : Measurable (fun w : EuclideanSpace ℝ (Fin k) ↦
        edist (0 : EuclideanSpace ℝ (Fin k)) w ^ (2 : ℝ)) := by fun_prop
    rw [setLIntegral_map hB₁_meas hg measurable_add, hpre] at hmap
    have hfun : (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        edist (0 : EuclideanSpace ℝ (Fin k)) (z.1 + z.2) ^ (2 : ℝ)) =
        fun z ↦ ENNReal.ofReal (‖z.1 + z.2‖ ^ 2) := by
      ext z
      rw [edist_dist, dist_zero_left, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hint_sum.integrableOn
      (.of_forall fun _ ↦ sq_nonneg _)] at hmap
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmap
  have hterm1 : ∫ z in A_prod, ‖z.1 + z.2‖ ^ 2 ∂P ≤ ε₁.toReal / 8 + (1 / 16 : ℝ) * J := by
    have hsplit : ∫ z in A_prod, ‖z.1 + z.2‖ ^ 2 ∂P =
        (∫ z in A_prod ∩ B, ‖z.1 + z.2‖ ^ 2 ∂P) +
        (∫ z in A_prod \ B, ‖z.1 + z.2‖ ^ 2 ∂P) := by
      rw [← integral_add_compl hB_meas hint_sum.integrableOn,
        Measure.restrict_restrict hB_meas, Measure.restrict_restrict hB_meas.compl,
        Set.inter_comm B A_prod, Set.inter_comm Bᶜ A_prod, ← Set.sdiff_eq]
    rw [hsplit]
    have h1 : ∫ z in A_prod ∩ B, ‖z.1 + z.2‖ ^ 2 ∂P ≤ ε₁.toReal / 8 :=
      (setIntegral_mono_set hint_sum.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ (h : _ ∈ A_prod ∩ B) ↦ h.2)).trans hconv_tail
    have h2 : ∫ z in A_prod \ B, ‖z.1 + z.2‖ ^ 2 ∂P ≤ (1 / 16 : ℝ) * J := by
      have hpt : ∀ z ∈ A_prod \ B, ‖z.1 + z.2‖ ^ 2 ≤ ((R : ℝ) / 4) ^ 2 := fun z hz ↦
        pow_le_pow_left₀ (norm_nonneg _) ((not_le.mp hz.2).le.trans (by linarith)) 2
      have hP_A : P.real (A_prod \ B) ≤ ρ.real A := by
        refine (measureReal_mono Set.sdiff_subset).trans_eq ?_
        simp [P, A_prod, Measure.real, Measure.prod_prod]
      calc ∫ z in A_prod \ B, ‖z.1 + z.2‖ ^ 2 ∂P
          ≤ ∫ _ in A_prod \ B, ((R : ℝ) / 4) ^ 2 ∂P :=
            setIntegral_mono_on hint_sum.integrableOn
              (integrableOn_const (by finiteness))
              ((hA_meas.prod MeasurableSet.univ).diff hB_meas) hpt
        _ = ((R : ℝ) / 4) ^ 2 * P.real (A_prod \ B) := by simp [Measure.real, smul_eq_mul, mul_comm]
        _ ≤ ((R : ℝ) / 4) ^ 2 * ρ.real A := mul_le_mul_of_nonneg_left hP_A (sq_nonneg _)
        _ = (1 / 16 : ℝ) * ((R : ℝ) ^ 2 * ρ.real A) := by ring
        _ ≤ (1 / 16 : ℝ) * J := mul_le_mul_of_nonneg_left hmarkov (by positivity)
    linarith
  have hterm2 : ∫ z in A_prod, ‖z.2‖ ^ 2 ∂P ≤ (1 / 4 : ℝ) * J := by
    have hprod_eq : ∫ z in A_prod, ‖z.2‖ ^ 2 ∂P = ρ.real A * M₂ := by
      dsimp [P, A_prod, M₂]
      rw [setIntegral_prod _ hint_2.integrableOn]
      simp only [setIntegral_univ, setIntegral_const, smul_eq_mul]
    rw [hprod_eq]
    calc ρ.real A * M₂
        = (1 / 4 : ℝ) * ((4 * M₂) * ρ.real A) := by ring
      _ ≤ (1 / 4 : ℝ) * ((R : ℝ) ^ 2 * ρ.real A) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hR_M₂ measureReal_nonneg) (by positivity)
      _ ≤ (1 / 4 : ℝ) * J := mul_le_mul_of_nonneg_left hmarkov (by positivity)
  have hJ_le : J ≤ ε₁.toReal / 4 + (5 / 8 : ℝ) * J := by
    have hpt : ∀ z ∈ A_prod, ‖z.1‖ ^ 2 ≤ 2 * ‖z.1 + z.2‖ ^ 2 + 2 * ‖z.2‖ ^ 2 := fun z _ ↦ by
      have hsub : ‖z.1‖ ≤ ‖z.1 + z.2‖ + ‖z.2‖ := by simpa using norm_sub_le (z.1 + z.2) z.2
      have hsq : ‖z.1‖ ^ 2 ≤ (‖z.1 + z.2‖ + ‖z.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsub 2
      nlinarith [sq_nonneg (‖z.1 + z.2‖ - ‖z.2‖)]
    calc J = ∫ z in A_prod, ‖z.1‖ ^ 2 ∂P := hJ_prod
      _ ≤ ∫ z in A_prod, (2 * ‖z.1 + z.2‖ ^ 2 + 2 * ‖z.2‖ ^ 2) ∂P :=
          setIntegral_mono_on hint_1.integrableOn
            ((hint_sum.const_mul 2).add (hint_2.const_mul 2)).integrableOn
            (hA_meas.prod MeasurableSet.univ) hpt
      _ = 2 * (∫ z in A_prod, ‖z.1 + z.2‖ ^ 2 ∂P) + 2 * (∫ z in A_prod, ‖z.2‖ ^ 2 ∂P) := by
          rw [integral_add (hint_sum.const_mul 2).integrableOn (hint_2.const_mul 2).integrableOn,
            integral_const_mul, integral_const_mul]
      _ ≤ ε₁.toReal / 4 + (5 / 8 : ℝ) * J := by linarith
  have hJ_bound : J ≤ ε₁.toReal := by linarith
  exact (ENNReal.ofReal_le_ofReal hJ_bound).trans_eq
    (ENNReal.ofReal_toReal (lt_of_lt_of_le hε₁_lt le_top).ne) |>.trans hε₁_lt.le

private lemma exists_strictMono_tendsto_P2_of_cauchySeq {k : ℕ} {σ : ℝ} [Fact (0 ≤ σ)]
    {u : ℕ → RegSlicedWassersteinSpace k σ} (hu : CauchySeq u) :
    ∃ (ν : P2 k) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun n ↦ (u (ψ n)).toP2) atTop (𝓝 ν) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨(u 0).toP2, id, strictMono_id,
      tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦
        @Subsingleton.elim _ subsingleton_P2_zero (u n).toP2 (u 0).toP2⟩
  · have : NeZero k := ⟨hk.ne'⟩
    obtain ⟨φ, hφ_mono, hφ_fast⟩ := exists_strictMono_dist_le_half_pow hu
    let μ_sub : ℕ → P2 k := fun m ↦ (u (φ m)).toP2
    let ν_sub : ℕ → P2 k := fun m ↦ gaussianConv σ (μ_sub m)
    have hν_fast : ∀ m : ℕ, slicedWassersteinDist (ν_sub m) (ν_sub (m + 1)) ≤ (1 / 2 : ℝ) ^ m :=
      fun m ↦ by
        simpa only [RegSlicedWassersteinSpace.dist_def, regSlicedWassersteinDist_def]
          using hφ_fast m
    have hae := ae_summable_dist_projMeasure_of_fastCauchy hν_fast
    obtain ⟨θ, C, hθS, hC, hspan⟩ := exists_spanning_sphere_directions
      (S := {θ | Summable fun m : ℕ ↦
        dist (projMeasure θ.1 (ν_sub m)) (projMeasure θ.1 (ν_sub (m + 1)))}) hae
    have hdir_tail : ∀ (i : Fin k) (ε : ℝ≥0∞), 0 < ε → ∃ R : ℝ≥0, ∀ m : ℕ,
        ∫⁻ y in {y : ℝ | R ≤ nndist 0 y}, edist 0 y ^ (2 : ℝ)
          ∂((projMeasure (θ i : EuclideanSpace ℝ (Fin k)) (ν_sub m) : ProbabilityMeasure ℝ) :
            Measure ℝ) ≤ ε := by
      intro i ε hε
      let seq : ℕ → TauCeti.WassersteinSpace 2 ℝ :=
        fun m ↦ projMeasure (θ i : EuclideanSpace ℝ (Fin k)) (ν_sub m)
      have hsum_i : Summable fun m : ℕ ↦ dist (seq m) (seq (m + 1)) := hθS i
      obtain ⟨γ_lim, hlim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_i)
      have hcomp : IsCompact (closure (Set.range seq)) :=
        hlim.isCompact_insert_range.closure.of_isClosed_subset isClosed_closure
          (closure_mono (Set.subset_insert _ _))
      obtain ⟨R, hR⟩ :=
        TauCeti.WassersteinSpace.exists_setLIntegral_edist_rpow_le_of_isCompact_closure
          hcomp (0 : ℝ) hε
      exact ⟨R, fun m ↦ by
        simpa only [seq, toMeasure_projMeasure, ENNReal.toReal_ofNat]
          using hR (seq m) (Set.mem_range_self m)⟩
    have hν_tail := exists_tail_bound_of_dir_tail_bound hC hspan hdir_tail
    have hμ_tail := exists_tail_bound_of_gaussianConv_tail_bound σ hν_tail
    have hcomp_P2 : IsCompact (closure (Set.range μ_sub)) := by
      rw [TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
        ENNReal.ofNat_ne_top (0 : EuclideanSpace ℝ (Fin k))]
      intro ε hε
      obtain ⟨R, hR⟩ := hμ_tail ε hε
      refine ⟨R, ?_⟩
      rintro _ ⟨m, rfl⟩
      simpa using hR m
    have hsub_mem : ∀ m : ℕ, μ_sub m ∈ closure (Set.range μ_sub) :=
      fun m ↦ subset_closure ⟨m, rfl⟩
    obtain ⟨ν_lim, -, α, hα_mono, hα_lim⟩ := hcomp_P2.tendsto_subseq hsub_mem
    exact ⟨ν_lim, φ ∘ α, hφ_mono.comp hα_mono, hα_lim⟩

namespace RegSlicedWassersteinSpace

/-- **Completeness of $(\mathcal{P}_2(\mathbb{R}^k), SW_2^\sigma)$** (Lemma 2.1): for every
$\sigma \ge 0$, `RegSlicedWassersteinSpace k σ` is a complete metric space. -/
noncomputable instance instCompleteSpace {k : ℕ} {σ : ℝ} [Fact (0 ≤ σ)] :
    CompleteSpace (RegSlicedWassersteinSpace k σ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨ν, ψ, hψ, hlim⟩ := exists_strictMono_tendsto_P2_of_cauchySeq hu
  have hlim_sw : Tendsto (u ∘ ψ) atTop (𝓝 ⟨ν⟩) :=
    ((lipschitzWith_ofP2 k σ).continuous.tendsto ν).comp hlim
  exact ⟨⟨ν⟩, tendsto_nhds_of_cauchySeq_of_subseq hu hψ.tendsto_atTop hlim_sw⟩

/-- **Topological equivalence with $(\mathcal{P}_2(\mathbb{R}^k), W_2)$** (Lemma 2.1): for every
$\sigma \ge 0$, the identity map is a homeomorphism between `RegSlicedWassersteinSpace k σ` and
`P2 k`. -/
def homeomorphP2 (k : ℕ) (σ : ℝ) [Fact (0 ≤ σ)] :
    RegSlicedWassersteinSpace k σ ≃ₜ P2 k where
  toEquiv := (ofP2 k σ).symm
  continuous_toFun := by
    rw [continuous_iff_seqContinuous]
    intro x y hx
    refine tendsto_of_subseq_tendsto fun α hα ↦ ?_
    obtain ⟨ν, β, hβ, hlim⟩ :=
      exists_strictMono_tendsto_P2_of_cauchySeq (hx.comp hα).cauchySeq
    have hlim_sw : Tendsto (fun n ↦ x (α (β n))) atTop (𝓝 ⟨ν⟩) :=
      ((lipschitzWith_ofP2 k σ).continuous.tendsto ν).comp hlim
    have hy_eq : (⟨ν⟩ : RegSlicedWassersteinSpace k σ) = y :=
      tendsto_nhds_unique hlim_sw ((hx.comp hα).comp hβ.tendsto_atTop)
    have hν_eq : ν = y.toP2 := congrArg toP2 hy_eq
    refine ⟨β, ?_⟩
    simpa [ofP2, Function.comp_def, hν_eq] using hlim
  continuous_invFun := (lipschitzWith_ofP2 k σ).continuous

end RegSlicedWassersteinSpace

/-! ### Complete parabolic product space $[0, T] \times (\mathcal{P}_2(\mathbb{R}^k), SW_2^\sigma)$
-/

/-- The product space $[0, T] \times (\mathcal{P}_2(\mathbb{R}^k), SW_2^\sigma)$ equipped with the
$L^2$-product metric whose squared distance equals the parabolic gauge function $\rho_\sigma$. -/
@[ext]
structure TimeWassersteinSpace (k : ℕ) (T σ : ℝ) where
  /-- The time coordinate in $[0, T]$. -/
  time : Set.Icc (0 : ℝ) T
  /-- The measure coordinate in $\mathcal{P}_2(\mathbb{R}^k)$ equipped with $SW_2^\sigma$. -/
  measure : RegSlicedWassersteinSpace k σ

namespace TimeWassersteinSpace

/-- Canonical bijection between `TimeWassersteinSpace k T σ` and
`WithLp 2 (Set.Icc (0 : ℝ) T × RegSlicedWassersteinSpace k σ)`. -/
def equivWithLp (k : ℕ) (T σ : ℝ) :
    TimeWassersteinSpace k T σ ≃ WithLp 2 (Set.Icc (0 : ℝ) T × RegSlicedWassersteinSpace k σ) where
  toFun p := WithLp.toLp 2 (p.time, p.measure)
  invFun q := ⟨(WithLp.ofLp q).1, (WithLp.ofLp q).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma dist_equivWithLp_eq_sqrt {k : ℕ} {T σ : ℝ} [Fact (0 ≤ σ)]
    (p q : TimeWassersteinSpace k T σ) :
    dist (equivWithLp k T σ p) (equivWithLp k T σ q) =
      Real.sqrt (|(q.time : ℝ) - (p.time : ℝ)| ^ 2 +
        regSlicedWassersteinSq σ p.measure.toP2 q.measure.toP2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), Real.sqrt_eq_rpow]
  simp only [equivWithLp, Equiv.coe_fn_mk, WithLp.toLp_fst, WithLp.toLp_snd,
    ENNReal.toReal_ofNat, Real.rpow_two, one_div, Subtype.dist_eq, Real.dist_eq,
    abs_sub_comm (p.time : ℝ) (q.time : ℝ), RegSlicedWassersteinSpace.dist_def,
    regSlicedWassersteinDist_sq]

/-- Metric space structure on `TimeWassersteinSpace k T σ` with
`dist p q = √(|q.time - p.time|² + SW_2^σ(p.measure, q.measure)²)`. -/
noncomputable instance instMetricSpace {k : ℕ} {T σ : ℝ} [Fact (0 ≤ σ)] :
    MetricSpace (TimeWassersteinSpace k T σ) where
  dist p q := Real.sqrt (|(q.time : ℝ) - (p.time : ℝ)| ^ 2 +
    regSlicedWassersteinSq σ p.measure.toP2 q.measure.toP2)
  dist_self p := by
    rw [← dist_equivWithLp_eq_sqrt, dist_self]
  dist_comm p q := by
    rw [← dist_equivWithLp_eq_sqrt, ← dist_equivWithLp_eq_sqrt, dist_comm]
  dist_triangle p q r := by
    rw [← dist_equivWithLp_eq_sqrt, ← dist_equivWithLp_eq_sqrt, ← dist_equivWithLp_eq_sqrt]
    exact dist_triangle _ _ _
  eq_of_dist_eq_zero {p q} h := by
    rw [← dist_equivWithLp_eq_sqrt] at h
    exact (equivWithLp k T σ).injective (eq_of_dist_eq_zero h)

/-- Definitional distance formula on `TimeWassersteinSpace k T σ`. -/
theorem dist_def {k : ℕ} {T σ : ℝ} [Fact (0 ≤ σ)]
    (p q : TimeWassersteinSpace k T σ) :
    dist p q = Real.sqrt (|(q.time : ℝ) - (p.time : ℝ)| ^ 2 +
      regSlicedWassersteinSq σ p.measure.toP2 q.measure.toP2) :=
  rfl

/-- The squared distance on `TimeWassersteinSpace k T σ` equals the parabolic gauge function
`gaugeFunc σ (p.time, p.measure.toP2) (q.time, q.measure.toP2)`. -/
@[simp]
theorem dist_sq_eq_gaugeFunc {k : ℕ} {T σ : ℝ} [Fact (0 ≤ σ)]
    (p q : TimeWassersteinSpace k T σ) :
    dist p q ^ 2 = gaugeFunc σ (p.time, p.measure.toP2) (q.time, q.measure.toP2) := by
  rw [dist_def, gaugeFunc_def, Real.sq_sqrt]
  exact add_nonneg (sq_nonneg _)
    (by simpa [regSlicedWassersteinSq_def] using
      slicedWassersteinSq_nonneg (gaussianConv σ p.measure.toP2) (gaussianConv σ q.measure.toP2))

/-- Isometric equivalence between `TimeWassersteinSpace k T σ` and
`WithLp 2 (Set.Icc (0 : ℝ) T × RegSlicedWassersteinSpace k σ)`. -/
def isometryEquivWithLp (k : ℕ) (T σ : ℝ) [Fact (0 ≤ σ)] :
    TimeWassersteinSpace k T σ ≃ᵢ
      WithLp 2 (Set.Icc (0 : ℝ) T × RegSlicedWassersteinSpace k σ) where
  toEquiv := equivWithLp k T σ
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ dist_equivWithLp_eq_sqrt p q

/-- Completeness of the parabolic product space `TimeWassersteinSpace k T σ` for $\sigma \ge 0$. -/
noncomputable instance instCompleteSpace {k : ℕ} {T σ : ℝ} [Fact (0 ≤ σ)] :
    CompleteSpace (TimeWassersteinSpace k T σ) := by
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isometryEquivWithLp k T σ).completeSpace

/-- Canonical homeomorphism between `TimeWassersteinSpace k T σ` and `Set.Icc (0 : ℝ) T × P2 k`. -/
def homeomorphProd (k : ℕ) (T σ : ℝ) [Fact (0 ≤ σ)] :
    TimeWassersteinSpace k T σ ≃ₜ Set.Icc (0 : ℝ) T × P2 k where
  toEquiv :=
    { toFun := fun p ↦ (p.time, p.measure.toP2)
      invFun := fun q ↦ ⟨q.1, RegSlicedWassersteinSpace.ofP2 k σ q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  continuous_toFun := by
    have hcont_t : Continuous fun p : TimeWassersteinSpace k T σ ↦ p.time := by
      rw [continuous_iff_continuousAt]
      intro p
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun {q} hq ↦ ?_⟩
      have h1 : dist q.time p.time ≤ dist q p := by
        rw [Subtype.dist_eq, Real.dist_eq, dist_def]
        refine Real.le_sqrt_of_sq_le ?_
        have hnn : 0 ≤ regSlicedWassersteinSq σ q.measure.toP2 p.measure.toP2 := by
          simpa [regSlicedWassersteinSq_def] using
            slicedWassersteinSq_nonneg (gaussianConv σ q.measure.toP2)
              (gaussianConv σ p.measure.toP2)
        have habs : |(q.time : ℝ) - (p.time : ℝ)| ^ 2 = |(p.time : ℝ) - (q.time : ℝ)| ^ 2 := by
          rw [abs_sub_comm]
        linarith
      exact h1.trans_lt hq
    have hcont_m : Continuous fun p : TimeWassersteinSpace k T σ ↦ p.measure := by
      rw [continuous_iff_continuousAt]
      intro p
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun {q} hq ↦ ?_⟩
      have h1 : dist q.measure p.measure ≤ dist q p := by
        rw [RegSlicedWassersteinSpace.dist_def, dist_def,
          ← Real.sqrt_sq (regSlicedWassersteinDist_nonneg σ q.measure.toP2 p.measure.toP2),
          regSlicedWassersteinDist_sq]
        refine Real.sqrt_le_sqrt ?_
        linarith [sq_nonneg |(p.time : ℝ) - (q.time : ℝ)|]
      exact h1.trans_lt hq
    exact Continuous.prodMk hcont_t
      ((RegSlicedWassersteinSpace.homeomorphP2 k σ).continuous.comp hcont_m)
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro q
    rw [Metric.continuousAt_iff]
    intro ε hε
    let δ : ℝ := ε / Real.sqrt 2
    have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr two_pos)
    have ht_cont : Continuous fun r : Set.Icc (0 : ℝ) T × P2 k ↦ r.1 := continuous_fst
    have hm_cont : Continuous fun r : Set.Icc (0 : ℝ) T × P2 k ↦
        (RegSlicedWassersteinSpace.homeomorphP2 k σ).symm r.2 :=
      (RegSlicedWassersteinSpace.homeomorphP2 k σ).symm.continuous.comp continuous_snd
    have hnhds : ∀ᶠ r in 𝓝 q, dist r.1 q.1 < δ ∧
        dist ((RegSlicedWassersteinSpace.homeomorphP2 k σ).symm r.2)
          ((RegSlicedWassersteinSpace.homeomorphP2 k σ).symm q.2) < δ :=
      (Metric.tendsto_nhds.mp (ht_cont.tendsto q) δ hδ).and
        (Metric.tendsto_nhds.mp (hm_cont.tendsto q) δ hδ)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    refine ⟨η, hη, fun {r} hr ↦ ?_⟩
    obtain ⟨ht_lt, hm_lt⟩ := hball hr
    rw [dist_def]
    have hsq1 : |(q.1 : ℝ) - (r.1 : ℝ)| ^ 2 < δ ^ 2 := by
      have hsub : |(q.1 : ℝ) - (r.1 : ℝ)| = dist r.1 q.1 := by
        rw [abs_sub_comm, Subtype.dist_eq, Real.dist_eq]
      rw [hsub]
      exact sq_lt_sq' (by linarith [dist_nonneg (x := r.1) (y := q.1)]) ht_lt
    have hsq2 : regSlicedWassersteinSq σ r.2 q.2 < δ ^ 2 := by
      rw [← regSlicedWassersteinDist_sq]
      exact sq_lt_sq' (by linarith [regSlicedWassersteinDist_nonneg σ r.2 q.2]) hm_lt
    have hsum : |(q.1 : ℝ) - (r.1 : ℝ)| ^ 2 + regSlicedWassersteinSq σ r.2 q.2 < ε ^ 2 := by
      have h2δ : 2 * δ ^ 2 = ε ^ 2 := by
        dsimp [δ]
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      linarith
    exact (Real.sqrt_lt' hε).mpr hsum

/-- Evaluation lemma for `TimeWassersteinSpace.homeomorphProd`. -/
@[simp]
theorem homeomorphProd_apply {k : ℕ} {T σ : ℝ} [Fact (0 ≤ σ)]
    (p : TimeWassersteinSpace k T σ) :
    homeomorphProd k T σ p = (p.time, p.measure.toP2) := by
  unfold homeomorphProd
  rfl

/-- Evaluation lemma for `TimeWassersteinSpace.homeomorphProd.symm`. -/
@[simp]
theorem homeomorphProd_symm_apply {k : ℕ} {T σ : ℝ} [Fact (0 ≤ σ)]
    (q : Set.Icc (0 : ℝ) T × P2 k) :
    (homeomorphProd k T σ).symm q = ⟨q.1, RegSlicedWassersteinSpace.ofP2 k σ q.2⟩ := by
  unfold homeomorphProd
  rfl

end TimeWassersteinSpace

end Papers.arxiv_2209_15028
