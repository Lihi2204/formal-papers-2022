module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.Defs
public import PaperLib.Geometry.Metric.PowerMetric
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Verification of Assumptions in NPC, Power-Metric, and Wasserstein Spaces

This module formalizes the verification of the quadruple and variance inequalities in spaces of
nonpositive curvature (`TauCeti.IsCATZeroSpace`), power-transformed metrics $\eta = d^\alpha$,
Huber loss $\eta = L_\delta \circ d$, and the quadratic Wasserstein space
$\mathcal{P}_2(\mathbb{R})$ (`TauCeti.WassersteinSpace 2 ℝ`), under standard Lean axioms:

- Quadratic loss $\eta = d^2$ on $\mathrm{CAT}(0)$ spaces: CN inequality, Reshetnyak quadruple
  inequality, existence and uniqueness of the population Fréchet mean, and Sturm's variance
  inequality.
- Power-transformed metrics $\eta = d^\alpha$: snowflaked triangle inequality for
  $d^{\alpha / 2}$ (`dist_rpow_half_triangle`), Schötz's power quadruple inequality for
  $\alpha \in [1, 2]$ (with `HasQuadrupleInequality` for $\alpha \in (1, 2]$ and $\alpha = 1$),
  generalized CN inequality along geodesics, geodesic separation variance inequalities
  (`prop_gen_var_ineq`), specialization to $\alpha = 2$, and the derived `HasVarianceInequality`
  with constants $K_\alpha$ and $\beta = 2 - 2/\alpha$.
- Huber loss $L_\delta$: continuity, quadratic/linear upper bounds, global convexity, and
  integrability under finite first or second distance moments.
- Quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R})$: $\mathrm{CAT}(0)$ and midpoint NPC
  structure, quadruple and variance inequalities, existence and uniqueness of the quadratic
  Fréchet mean, non-compactness of $\mathcal{P}_2(\mathbb{R})$, and diameter $\le 2B$, closedness,
  total boundedness, and compactness of $\mathcal{P}_2([-B, B])$.

## Source correspondence

Corresponds to Ho Yun and Byeong U. Park (`arXiv:2211.17155`), Sections 4.1, 4.2
(Propositions 1–2, Remark `eta-choice`), and 4.4 (with auxiliary proofs in Appendix A.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_17155

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal Topology

/-! ### Common Choice $\eta = d^2$ on $\mathrm{CAT}(0)$ Spaces -/

section SquaredDistCATZero

/-- The Courbure Négative (CN) inequality along any constant-speed minimizing geodesic segment
in a $\mathrm{CAT}(0)$ pseudometric space. -/
theorem catZero_cn_inequality {M : Type*} [PseudoMetricSpace M] [TauCeti.IsCATZeroSpace M]
    {γ : ℝ → M} {x₀ x₁ : M} (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁) (y : M) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ t) y ^ 2 ≤
      (1 - t) * dist x₀ y ^ 2 + t * dist x₁ y ^ 2 - t * (1 - t) * dist x₀ x₁ ^ 2 := by
  have h := hγ.dist_sq_le y ht
  rwa [dist_comm y (γ t), dist_comm y x₀, dist_comm y x₁] at h

/-- The CN inequality along the canonical $\mathrm{CAT}(0)$ geodesic bicombing. -/
theorem catZero_cn_inequality_catZeroGeodesic {M : Type*} [MetricSpace M]
    [TauCeti.IsCATZeroSpace M] (x₀ x₁ y : M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (TauCeti.catZeroGeodesic x₀ x₁ t) y ^ 2 ≤
      (1 - t) * dist x₀ y ^ 2 + t * dist x₁ y ^ 2 - t * (1 - t) * dist x₀ x₁ ^ 2 :=
  catZero_cn_inequality (TauCeti.isGeodesicSegment_catZeroGeodesic x₀ x₁) y ht

/-- Reshetnyak's quadruple inequality for squared distance on a $\mathrm{CAT}(0)$ pseudometric
space. -/
theorem catZero_quadruple_dist_sq {M : Type*} [PseudoMetricSpace M]
    [TauCeti.IsCATZeroSpace M] (y z p q : M) :
    dist y p ^ 2 - dist z p ^ 2 - dist y q ^ 2 + dist z q ^ 2 ≤ 2 * dist y z * dist p q :=
  Metric.dist_sq_quadruple_le y z p q

/-- On any $\mathrm{CAT}(0)$ metric space, $\eta = d^2$ satisfies the quadruple inequality with
growth function $l = d$. -/
theorem catZero_hasQuadrupleInequality_dist_sq {M : Type*} [MetricSpace M]
    [TauCeti.IsCATZeroSpace M] :
    HasQuadrupleInequality (fun u v : M ↦ dist u v ^ 2) dist := by
  rw [hasQuadrupleInequality_iff]
  refine ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, fun y z p q ↦ ?_⟩
  linarith [Metric.dist_sq_quadruple_le y z p q]

/-- On a complete $\mathrm{CAT}(0)$ metric space, every Borel probability measure with finite
second distance moment has a unique quadratic Fréchet mean. -/
theorem catZero_existsUnique_isGeneralFrechetMean_dist_sq {M : Type*} [MetricSpace M]
    [CompleteSpace M] [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    (P : Measure M) [IsProbabilityMeasure P] (hP : HasFiniteDistanceMoment 2 P) :
    ∃! xStar : M, IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar := by
  have hP' : ∃ x₀ : M, Integrable (fun y ↦ dist x₀ y ^ 2) P :=
    hasFiniteDistanceMoment_two_iff.mp hP
  simp_rw [isGeneralFrechetMean_dist_sq_iff_isFrechetBarycenter]
  exact Metric.existsUnique_isFrechetBarycenter_two P hP'

/-- Sturm's variance inequality: any quadratic Fréchet mean on a $\mathrm{CAT}(0)$ space
satisfies `HasVarianceInequality` with $l = d$ and $K = \beta = 1$. -/
theorem catZero_hasVarianceInequality_dist_sq {M : Type*} [PseudoMetricSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {P : Measure M} [IsProbabilityMeasure P] {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar) :
    HasVarianceInequality P (fun u v ↦ dist u v ^ 2) dist xStar 1 1 := by
  have hx := isGeneralFrechetMean_iff.mp hxStar
  have hP' : ∃ x₀ : M, Integrable (fun y ↦ dist x₀ y ^ 2) P := ⟨xStar, hx.1 xStar⟩
  have hmin : ∀ z : M, ∫ y, dist xStar y ^ 2 ∂P ≤ ∫ y, dist z y ^ 2 ∂P := fun z ↦ by
    simpa only [frechetObjective_apply] using hx.2 z
  rw [hasVarianceInequality_iff]
  refine ⟨zero_lt_one, zero_lt_one, one_lt_two, fun x ↦ ?_⟩
  simpa only [one_mul, Real.rpow_one] using
    Metric.dist_sq_le_integral_sub_of_forall_integral_le hP' hmin x

end SquaredDistCATZero

/-! ### Power Transform Metric $\eta = d^\alpha$ -/

section PowerTransformMetric

/-- For $\alpha \in (0, 2]$, the snowflaked distance $d^{\alpha / 2}$ satisfies the triangle
inequality on any pseudometric space. -/
theorem dist_rpow_half_triangle {M : Type*} [PseudoMetricSpace M] {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (x y z : M) :
    dist x z ^ (α / 2) ≤ dist x y ^ (α / 2) + dist y z ^ (α / 2) :=
  Metric.dist_rpow_triangle (half_pos hα0) (by linarith) x y z

/-- Schötz's power quadruple inequality on a $\mathrm{CAT}(0)$ pseudometric space for
$\alpha \in [1, 2]$. -/
theorem power_quad_ineq {M : Type*} [PseudoMetricSpace M] [TauCeti.IsCATZeroSpace M]
    {α : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 2) (y z p q : M) :
    dist y p ^ α - dist z p ^ α - dist y q ^ α + dist z q ^ α ≤
      α * (2 : ℝ) ^ (-α + 2) * dist y z ^ (α - 1) * dist p q := by
  simpa only [show (2 : ℝ) - α = -α + 2 by ring] using
    Metric.dist_rpow_quadruple_le hα.1 hα.2 y z p q

/-- On a $\mathrm{CAT}(0)$ metric space, $\eta = d^\alpha$ with $\alpha \in (1, 2]$ satisfies
`HasQuadrupleInequality` with growth function `powerGrowth α`. -/
theorem hasQuadrupleInequality_dist_rpow {M : Type*} [MetricSpace M]
    [TauCeti.IsCATZeroSpace M] {α : ℝ} (hα : α ∈ Set.Ioc (1 : ℝ) 2) :
    HasQuadrupleInequality (fun u v : M ↦ dist u v ^ α) (powerGrowth α) := by
  rw [hasQuadrupleInequality_iff]
  have hα0 : 0 < α := by linarith [hα.1]
  refine ⟨fun y z ↦ ?_, fun y z ↦ ?_, fun y z p q ↦ ?_⟩
  · rw [powerGrowth_apply]
    exact mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg zero_le_two _))
      (Real.rpow_nonneg dist_nonneg _)
  · rw [powerGrowth_apply]
    have hpos : 0 < α * (2 : ℝ) ^ (-α + 1) :=
      mul_pos hα0 (Real.rpow_pos_of_pos zero_lt_two _)
    rw [mul_eq_zero, or_iff_right hpos.ne', Real.rpow_eq_zero dist_nonneg (sub_pos.2 hα.1).ne',
      dist_eq_zero]
  · have h2 : 2 * powerGrowth α y z * dist p q =
        α * (2 : ℝ) ^ (-α + 2) * dist y z ^ (α - 1) * dist p q := by
      rw [powerGrowth_apply]
      have hpow : (2 : ℝ) * (2 : ℝ) ^ (-α + 1) = (2 : ℝ) ^ (-α + 2) := by
        calc
          (2 : ℝ) * (2 : ℝ) ^ (-α + 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-α + 1) := by
            rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 + (-α + 1)) := (Real.rpow_add zero_lt_two _ _).symm
          _ = (2 : ℝ) ^ (-α + 2) := by ring_nf
      linear_combination α * dist y z ^ (α - 1) * dist p q * hpow
    linarith [power_quad_ineq ⟨hα.1.le, hα.2⟩ y z p q]

/-- At $\alpha = 1$, $\eta = d$ satisfies `HasQuadrupleInequality` with the discrete indicator
growth function $l(y, z) = \mathbf{1}_{y \neq z}$. -/
theorem hasQuadrupleInequality_dist_one {M : Type*} [MetricSpace M] [DecidableEq M] :
    HasQuadrupleInequality (dist : M → M → ℝ) (fun y z ↦ if y = z then 0 else 1) := by
  rw [hasQuadrupleInequality_iff]
  refine ⟨fun y z ↦ by split_ifs <;> norm_num, fun y z ↦ by split_ifs <;> simp_all,
    fun y z p q ↦ ?_⟩
  by_cases hyz : y = z
  · subst hyz; simp
  · simp only [hyz, ↓reduceIte, mul_one]
    have h1 := le_of_abs_le (abs_dist_sub_le p q y)
    have h2 := le_of_abs_le (abs_dist_sub_le q p z)
    rw [dist_comm p y, dist_comm q y] at h1
    rw [dist_comm q z, dist_comm p z, dist_comm q p] at h2
    linarith

/-- Power-transformed CN inequality along any constant-speed minimizing geodesic segment in a
$\mathrm{CAT}(0)$ pseudometric space for $\alpha \in [1, 2]$ and $\delta \ge 0$. -/
theorem thm_gen_CN {M : Type*} [PseudoMetricSpace M] [TauCeti.IsCATZeroSpace M]
    {γ : ℝ → M} {x₀ x₁ : M} (hγ : TauCeti.IsGeodesicSegment γ x₀ x₁)
    {α δ t : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 2) (hδ : 0 ≤ δ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (z : M) :
    dist (γ t) z ^ α ≤
      (1 + δ) ^ (1 - α / 2) *
          ((1 - t) ^ (α / 2) * dist x₀ z ^ α + t ^ (α / 2) * dist x₁ z ^ α) -
        δ ^ (1 - α / 2) * (t * (1 - t) * dist x₀ x₁ ^ 2) ^ (α / 2) :=
  Metric.dist_rpow_geodesic_le hγ hα.1 hα.2 hδ ht z

/-- Power-transformed CN inequality along the canonical $\mathrm{CAT}(0)$ geodesic bicombing. -/
theorem thm_gen_CN_catZeroGeodesic {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    (x₀ x₁ : M) {α δ t : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 2) (hδ : 0 ≤ δ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : M) :
    dist (TauCeti.catZeroGeodesic x₀ x₁ t) z ^ α ≤
      (1 + δ) ^ (1 - α / 2) *
          ((1 - t) ^ (α / 2) * dist x₀ z ^ α + t ^ (α / 2) * dist x₁ z ^ α) -
        δ ^ (1 - α / 2) * (t * (1 - t) * dist x₀ x₁ ^ 2) ^ (α / 2) :=
  thm_gen_CN (TauCeti.isGeodesicSegment_catZeroGeodesic x₀ x₁) hα hδ ht z

/-- Pointwise power-transform variance inequality from positivity of the geodesic separation
ratio $b_\alpha(x)$. -/
theorem prop_gen_var_ineq_pointwise {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 2) (hP : HasFiniteDistanceMoment α P) {xStar x : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hx : x ≠ xStar) (hgap : 0 < powerGeodesicGap P α xStar x) :
    dist x xStar ^ α ≤
      (powerGeodesicGap P α xStar x)⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hint (z : M) : Integrable (fun y ↦ dist z y ^ α) P := hP.integrable_dist_rpow hα0 z
  let γ := TauCeti.catZeroGeodesic xStar x
  let F : M → ℝ := fun z ↦ ∫ y, dist z y ^ α ∂P
  let ratio : ℝ → ℝ := fun t ↦
    (F (γ t) - (t ^ (α / 2) + (1 - t) ^ (α / 2)) * F xStar) /
      (t ^ (α / 2) * dist x xStar ^ α)
  have hgap_eq : powerGeodesicGap P α xStar x = sSup (ratio '' Set.Ioc 0 1) := by
    rw [powerGeodesicGap_def]
    simp only [frechetObjective_apply, γ, F, ratio]
  have hSne : (ratio '' Set.Ioc 0 1).Nonempty := ⟨ratio 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hcn_int {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      F (γ t) ≤ (1 - t) ^ (α / 2) * F xStar + t ^ (α / 2) * F x := by
    have hpt (y : M) :
        dist (γ t) y ^ α ≤
          (1 - t) ^ (α / 2) * dist xStar y ^ α + t ^ (α / 2) * dist x y ^ α := by
      have h := thm_gen_CN_catZeroGeodesic xStar x hα le_rfl ht y
      rw [add_zero, Real.one_rpow, one_mul] at h
      have hpen : 0 ≤ (0 : ℝ) ^ (1 - α / 2) * (t * (1 - t) * dist xStar x ^ 2) ^ (α / 2) :=
        mul_nonneg (Real.rpow_nonneg le_rfl _)
          (Real.rpow_nonneg (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)) _)
      linarith
    have hrhs :=
      ((hint xStar).const_mul ((1 - t) ^ (α / 2))).add ((hint x).const_mul (t ^ (α / 2)))
    have hint_le := integral_mono (hint (γ t)) hrhs hpt
    simp only [Pi.add_apply] at hint_le
    rw [integral_add ((hint xStar).const_mul _) ((hint x).const_mul _),
      integral_const_mul, integral_const_mul] at hint_le
    exact hint_le
  have hd_pos : 0 < dist x xStar ^ α := Real.rpow_pos_of_pos (dist_pos.2 hx) α
  have hmin : F xStar ≤ F x := by
    simpa only [frechetObjective_apply] using (isGeneralFrechetMean_iff.mp hxStar).2 x
  have hmain : powerGeodesicGap P α xStar x * dist x xStar ^ α ≤ F x - F xStar := by
    by_contra! hlt
    let b' : ℝ := (powerGeodesicGap P α xStar x + (F x - F xStar) / dist x xStar ^ α) / 2
    have hb'_lt : b' < powerGeodesicGap P α xStar x := by
      have hdiv : (F x - F xStar) / dist x xStar ^ α < powerGeodesicGap P α xStar x :=
        (div_lt_iff₀ hd_pos).2 hlt
      dsimp only [b']
      linarith
    rw [hgap_eq] at hb'_lt
    obtain ⟨_, ⟨t, ht, rfl⟩, ht_gt⟩ := exists_lt_of_lt_csSup hSne hb'_lt
    have ht_pow : 0 < t ^ (α / 2) := Real.rpow_pos_of_pos ht.1 _
    have hden_pos : 0 < t ^ (α / 2) * dist x xStar ^ α := mul_pos ht_pow hd_pos
    have hmul : b' * (t ^ (α / 2) * dist x xStar ^ α) <
        F (γ t) - (t ^ (α / 2) + (1 - t) ^ (α / 2)) * F xStar :=
      (lt_div_iff₀ hden_pos).1 ht_gt
    have hub : F (γ t) - (t ^ (α / 2) + (1 - t) ^ (α / 2)) * F xStar ≤
        t ^ (α / 2) * (F x - F xStar) := by
      have hci := hcn_int ⟨ht.1.le, ht.2⟩
      linarith
    have hmul' : t ^ (α / 2) * (b' * dist x xStar ^ α) < t ^ (α / 2) * (F x - F xStar) := by
      linarith
    have hstep := lt_of_mul_lt_mul_left hmul' ht_pow.le
    have hb'_prod : b' * dist x xStar ^ α =
        (powerGeodesicGap P α xStar x * dist x xStar ^ α + (F x - F xStar)) / 2 := by
      dsimp only [b']
      field_simp [hd_pos.ne']
    linarith [hmin]
  rw [integral_sub (hint x) (hint xStar)]
  exact (le_inv_mul_iff₀ hgap).2 (by simpa only [F] using hmain)

/-- Uniform power-transform variance inequality from positivity of the uniform geodesic
separation constant $B_\alpha = \inf_{x \neq x^*} b_\alpha(x)$. -/
theorem prop_gen_var_ineq {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 2) (hP : HasFiniteDistanceMoment α P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB : 0 < powerGeodesicInfGap P α xStar) (x : M) :
    dist x xStar ^ α ≤
      (powerGeodesicInfGap P α xStar)⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P := by
  have hα0 : 0 < α := by linarith [hα.1]
  by_cases hx : x = xStar
  · subst hx
    simp [Real.zero_rpow hα0.ne']
  · have hSbdd : BddBelow (powerGeodesicGap P α xStar '' {z : M | z ≠ xStar}) := by
      by_contra hnb
      rw [powerGeodesicInfGap_def, Real.sInf_of_not_bddBelow hnb] at hB
      exact lt_irrefl 0 hB
    have hle_gap : powerGeodesicInfGap P α xStar ≤ powerGeodesicGap P α xStar x := by
      rw [powerGeodesicInfGap_def]
      exact csInf_le hSbdd ⟨x, hx, rfl⟩
    have hgap_pos : 0 < powerGeodesicGap P α xStar x := hB.trans_le hle_gap
    have hpt := prop_gen_var_ineq_pointwise hα hP hxStar hx hgap_pos
    have hhint : ∀ z : M, Integrable (fun y ↦ dist z y ^ α) P := hP.integrable_dist_rpow hα0
    have hI_nn : 0 ≤ ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P := by
      rw [integral_sub (hhint x) (hhint xStar)]
      have hmin := (isGeneralFrechetMean_iff.mp hxStar).2 x
      simp only [frechetObjective_apply] at hmin
      linarith
    exact hpt.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hB hle_gap) hI_nn)

/-- At $\alpha = 2$, every point $x \ne x^*$ has geodesic separation ratio $b_2(x) \ge 1$. -/
theorem one_le_powerGeodesicGap_two {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {xStar x : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hx : x ≠ xStar) :
    1 ≤ powerGeodesicGap P 2 xStar x := by
  have hint : ∀ z : M, Integrable (fun y ↦ dist z y ^ 2) P :=
    (isGeneralFrechetMean_iff.mp hxStar).1
  let F : M → ℝ := fun z ↦ ∫ y, dist z y ^ 2 ∂P
  let ratio : ℝ → ℝ := fun t ↦
    (F (TauCeti.catZeroGeodesic xStar x t) - F xStar) / (t * dist x xStar ^ 2)
  have hS_eq :
      (fun t : ℝ ↦
        (frechetObjective P (fun u y ↦ dist u y ^ (2 : ℝ))
            (TauCeti.catZeroGeodesic xStar x t) -
          (t ^ ((2 : ℝ) / 2) + (1 - t) ^ ((2 : ℝ) / 2)) *
            frechetObjective P (fun u y ↦ dist u y ^ (2 : ℝ)) xStar) /
          (t ^ ((2 : ℝ) / 2) * dist x xStar ^ (2 : ℝ))) '' Set.Ioc 0 1 =
      ratio '' Set.Ioc 0 1 := by
    have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
    ext r
    simp only [Set.mem_image, frechetObjective_apply, hdiv, Real.rpow_one, Real.rpow_two]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
    · simp only [ratio, F]; ring_nf
    · simp only [ratio, F]; ring_nf
  have hd_pos : 0 < dist x xStar ^ 2 := sq_pos_of_pos (dist_pos.2 hx)
  have hSbdd : BddAbove (ratio '' Set.Ioc 0 1) := by
    refine ⟨(F x - F xStar) / dist x xStar ^ 2, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hpt (y : M) :
        dist (TauCeti.catZeroGeodesic xStar x t) y ^ 2 ≤
          (1 - t) * dist xStar y ^ 2 + t * dist x y ^ 2 := by
      have h := catZero_cn_inequality_catZeroGeodesic xStar x y ⟨ht.1.le, ht.2⟩
      have hpen : 0 ≤ t * (1 - t) * dist xStar x ^ 2 :=
        mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.2 ht.2)) (sq_nonneg _)
      linarith
    have hrhs := ((hint xStar).const_mul (1 - t)).add ((hint x).const_mul t)
    have hint_le := integral_mono (hint (TauCeti.catZeroGeodesic xStar x t)) hrhs hpt
    simp only [Pi.add_apply] at hint_le
    rw [integral_add ((hint xStar).const_mul _) ((hint x).const_mul _),
      integral_const_mul, integral_const_mul] at hint_le
    have hnum : F (TauCeti.catZeroGeodesic xStar x t) - F xStar ≤ t * (F x - F xStar) := by
      dsimp only [F] at hint_le ⊢
      linarith
    dsimp only [ratio]
    rw [div_le_div_iff₀ (mul_pos ht.1 hd_pos) hd_pos]
    nlinarith [ht.1, hd_pos]
  have h1_mem : (F x - F xStar) / dist x xStar ^ 2 ∈ ratio '' Set.Ioc 0 1 := by
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    simp [ratio, TauCeti.catZeroGeodesic_one]
  have hvar :=
    (hasVarianceInequality_iff.mp (catZero_hasVarianceInequality_dist_sq hxStar)).2.2.2 x
  simp only [one_mul, Real.rpow_one] at hvar
  rw [integral_sub (hint x) (hint xStar)] at hvar
  have h1_ge : 1 ≤ (F x - F xStar) / dist x xStar ^ 2 := (one_le_div hd_pos).2 hvar
  rw [powerGeodesicGap_def, hS_eq]
  exact h1_ge.trans (le_csSup hSbdd h1_mem)

/-- At $\alpha = 2$, on any nontrivial $\mathrm{CAT}(0)$ metric space, the uniform geodesic
separation constant satisfies $B_2 \ge 1$. -/
theorem one_le_powerGeodesicInfGap_two {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [Nontrivial M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar) :
    1 ≤ powerGeodesicInfGap P 2 xStar := by
  obtain ⟨x, hx⟩ := exists_ne xStar
  rw [powerGeodesicInfGap_def]
  exact le_csInf ⟨_, x, hx, rfl⟩ fun _ ⟨y, hy, hy_eq⟩ ↦
    hy_eq ▸ one_le_powerGeodesicGap_two hxStar hy

/-- Deriving `HasVarianceInequality` for $\eta = d^\alpha$ ($\alpha \in (1, 2]$) with
$K = K_\alpha = \alpha^2 2^{-2\alpha + 2} B_\alpha^{-2 + 2/\alpha}$ and
$\beta = 2 - 2/\alpha$ from a uniform power-transform variance bound. -/
theorem hasVarianceInequality_power {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    {P : Measure M} {α B_α : ℝ} {xStar : M} (hα : α ∈ Set.Ioc (1 : ℝ) 2) (hB : 0 < B_α)
    (hineq : ∀ x : M, dist x xStar ^ α ≤ B_α⁻¹ * ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P) :
    HasVarianceInequality P (fun u v ↦ dist u v ^ α) (powerGrowth α) xStar
      (powerVarConst α B_α) (2 - 2 / α) := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have hβ0 : 0 < 2 - 2 / α := sub_pos.2 ((div_lt_iff₀ hα_pos).2 (by linarith [hα.1]))
  have hβ2 : 2 - 2 / α < 2 := sub_lt_self 2 (div_pos zero_lt_two hα_pos)
  have hK : 0 < powerVarConst α B_α := by
    rw [powerVarConst_def]
    exact mul_pos (mul_pos (sq_pos_of_pos hα_pos) (Real.rpow_pos_of_pos zero_lt_two _))
      (Real.rpow_pos_of_pos hB _)
  rw [hasVarianceInequality_iff]
  refine ⟨hK, hβ0, hβ2, fun x ↦ ?_⟩
  set I := ∫ y, (dist x y ^ α - dist xStar y ^ α) ∂P
  have hI_nn : 0 ≤ I := by
    by_contra! hlt
    have hneg : B_α⁻¹ * I < 0 := mul_neg_of_pos_of_neg (inv_pos.2 hB) hlt
    linarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := xStar)) α, hineq x]
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg α) (hineq x) hβ0.le
  rw [← Real.rpow_mul dist_nonneg,
    show α * (2 - 2 / α) = 2 * (α - 1) by field_simp] at hrpow
  rw [Real.mul_rpow (inv_nonneg.2 hB.le) hI_nn, Real.inv_rpow hB.le, ← Real.rpow_neg hB.le,
    show -(2 - 2 / α) = -2 + 2 / α by ring] at hrpow
  rw [powerGrowth_apply, mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-α + 1)) 2,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (dist x xStar ^ (α - 1)) 2,
    ← Real.rpow_mul dist_nonneg, powerVarConst_def, mul_assoc]
  have h2pow : (-α + 1) * ((2 : ℕ) : ℝ) = -2 * α + 2 := by norm_num; ring
  have hdpow : (α - 1) * ((2 : ℕ) : ℝ) = 2 * (α - 1) := by norm_num; ring
  rw [h2pow, hdpow]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrpow
    (mul_nonneg (sq_nonneg α) (Real.rpow_nonneg zero_le_two _))

/-- Corollary of `prop_gen_var_ineq` and `hasVarianceInequality_power` using the infimal
geodesic separation constant $B_\alpha = \inf_{x \neq x^*} b_\alpha(x)$. -/
theorem hasVarianceInequality_power_of_gap {M : Type*} [MetricSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {P : Measure M} [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ioc (1 : ℝ) 2)
    (hP : HasFiniteDistanceMoment α P) {xStar : M}
    (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ α) xStar)
    (hB : 0 < powerGeodesicInfGap P α xStar) :
    HasVarianceInequality P (fun u v ↦ dist u v ^ α) (powerGrowth α) xStar
      (powerVarConst α (powerGeodesicInfGap P α xStar)) (2 - 2 / α) :=
  hasVarianceInequality_power hα hB (prop_gen_var_ineq ⟨hα.1.le, hα.2⟩ hP hxStar hB)

end PowerTransformMetric

/-! ### Huber Loss Properties -/

section HuberLoss

/-- The Huber loss $L_\delta$ is continuous on $\mathbb{R}$. -/
theorem continuous_huberLoss (δ : ℝ) : Continuous (huberLoss δ) := by
  rw [huberLoss_def]
  refine Continuous.if_le ((continuous_id.pow 2).div_const 2)
    (continuous_const.mul (continuous_id.sub continuous_const))
    continuous_id continuous_const fun x hx ↦ ?_
  rw [hx]
  ring

/-- The Huber loss is globally bounded above by $x^2 / 2$. -/
theorem huberLoss_le_sq_div_two (δ x : ℝ) : huberLoss δ x ≤ x ^ 2 / 2 := by
  rw [huberLoss_apply]
  split_ifs with h
  · exact le_rfl
  · linarith [sq_nonneg (x - δ)]

/-- On $[0, \infty)$, the Huber loss has linear growth $L_\delta(x) \le \delta x$. -/
theorem huberLoss_le_mul (δ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    huberLoss δ x ≤ δ * x := by
  rw [huberLoss_apply]
  split_ifs with h
  · calc
      x ^ 2 / 2 ≤ x ^ 2 := half_le_self (sq_nonneg x)
      _ = x * x := sq x
      _ ≤ δ * x := mul_le_mul_of_nonneg_right h hx
  · linarith [sq_nonneg δ]

/-- On $[0, \infty)$, $L_\delta(x) \le \min(x^2 / 2, \delta x)$. -/
theorem huberLoss_le_min (δ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    huberLoss δ x ≤ min (x ^ 2 / 2) (δ * x) :=
  le_min (huberLoss_le_sq_div_two δ x) (huberLoss_le_mul δ hx)

private lemma huberLoss_eq_sub_sq_of_min (δ w : ℝ) :
    huberLoss δ w = min w δ * w - min w δ ^ 2 / 2 := by
  rw [huberLoss_apply]
  split_ifs with h
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (le_of_not_ge h)]; ring

private lemma mul_sub_sq_div_two_le_huberLoss {δ z u : ℝ} (hz : z ≤ δ) :
    z * u - z ^ 2 / 2 ≤ huberLoss δ u := by
  rw [huberLoss_apply]
  split_ifs with h
  · linarith [sq_nonneg (u - z)]
  · have hgt : δ < u := not_le.1 h
    have hid : δ * (u - δ / 2) - (z * u - z ^ 2 / 2) =
        (u - δ) * (δ - z) + (δ - z) ^ 2 / 2 := by ring
    linarith [mul_nonneg (sub_pos.2 hgt).le (sub_nonneg.2 hz), sq_nonneg (δ - z)]

/-- The Huber loss is convex on all of $\mathbb{R}$. -/
theorem convexOn_huberLoss_univ (δ : ℝ) : ConvexOn ℝ Set.univ (huberLoss δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set w := a * x + b * y
  set z := min w δ
  have h1 := mul_sub_sq_div_two_le_huberLoss (u := x) (min_le_right w δ)
  have h2 := mul_sub_sq_div_two_le_huberLoss (u := y) (min_le_right w δ)
  have hid : z * w - z ^ 2 / 2 = a * (z * x - z ^ 2 / 2) + b * (z * y - z ^ 2 / 2) := by
    have hzw : z * w = z * (a * x + b * y) := rfl
    have hzsq : (a + b) * z ^ 2 / 2 = z ^ 2 / 2 := by rw [hab, one_mul]
    linarith
  rw [huberLoss_eq_sub_sq_of_min, hid]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- The Huber loss is convex on $[0, \infty)$. -/
theorem convexOn_huberLoss (δ : ℝ) : ConvexOn ℝ (Set.Ici 0) (huberLoss δ) :=
  (convexOn_huberLoss_univ δ).subset (Set.subset_univ _) (convex_Ici 0)

/-- Integrability of $y \mapsto L_\delta(d(x, y))$ under a finite first distance moment. -/
theorem integrable_huberLoss_dist {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    (hP : HasFiniteDistanceMoment 1 P) {δ : ℝ} (hδ : 0 ≤ δ) (x : M) :
    Integrable (fun y ↦ huberLoss δ (dist x y)) P := by
  have hint : Integrable (fun y ↦ dist x y) P :=
    (hP.integrable_dist_rpow zero_lt_one x).congr
      (Filter.Eventually.of_forall fun y ↦ Real.rpow_one (dist x y))
  have hmeas : AEStronglyMeasurable (fun y ↦ huberLoss δ (dist x y)) P :=
    ((continuous_huberLoss δ).comp
      (continuous_const.dist continuous_id)).measurable.aestronglyMeasurable
  refine (hint.const_mul δ).mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (huberLoss_nonneg hδ _)]
  exact huberLoss_le_mul δ dist_nonneg

/-- Integrability of $y \mapsto L_\delta(d(x, y))$ under a finite second distance moment. -/
theorem integrable_huberLoss_dist_of_moment_two {M : Type*} [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    (hP : HasFiniteDistanceMoment 2 P) {δ : ℝ} (hδ : 0 ≤ δ) (x : M) :
    Integrable (fun y ↦ huberLoss δ (dist x y)) P := by
  have hmeas : AEStronglyMeasurable (fun y ↦ huberLoss δ (dist x y)) P :=
    ((continuous_huberLoss δ).comp
      (continuous_const.dist continuous_id)).measurable.aestronglyMeasurable
  refine ((hP.integrable_dist x).const_mul δ).mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (huberLoss_nonneg hδ _)]
  exact huberLoss_le_mul δ dist_nonneg

end HuberLoss

/-! ### Quadratic Wasserstein Space $\mathcal{P}_2(\mathbb{R})$ -/

section WassersteinSpaceReal

/-- The quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R})$ is a $\mathrm{CAT}(0)$ space. -/
theorem wassersteinSpace_two_real_catZero :
    TauCeti.IsCATZeroSpace (TauCeti.WassersteinSpace 2 ℝ) :=
  inferInstance

/-- The quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R})$ satisfies the Bruhat–Tits
midpoint NPC condition. -/
theorem wassersteinSpace_two_real_isMidpointNPCSpace :
    Metric.IsMidpointNPCSpace (TauCeti.WassersteinSpace 2 ℝ) :=
  Metric.isMidpointNPCSpace_of_isCATZeroSpace

/-- On $\mathcal{P}_2(\mathbb{R})$, $\eta = W_2^2$ satisfies the quadruple inequality with growth
function $l = W_2$. -/
theorem wassersteinSpace_two_real_hasQuadrupleInequality :
    HasQuadrupleInequality (fun u v : TauCeti.WassersteinSpace 2 ℝ ↦ dist u v ^ 2) dist :=
  catZero_hasQuadrupleInequality_dist_sq

/-- Every Borel probability measure on $\mathcal{P}_2(\mathbb{R})$ with finite second
Wasserstein moment admits a unique quadratic Fréchet mean, and it satisfies the variance
inequality with $K = \beta = 1$. -/
theorem wassersteinSpace_two_real_existsUnique_frechetMean
    (P : Measure (TauCeti.WassersteinSpace 2 ℝ)) [IsProbabilityMeasure P]
    (hP : HasFiniteDistanceMoment 2 P) :
    ∃! xStar : TauCeti.WassersteinSpace 2 ℝ,
      IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar ∧
        HasVarianceInequality P (fun u v ↦ dist u v ^ 2) dist xStar 1 1 := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨xStar, hxStar, huniq⟩ := catZero_existsUnique_isGeneralFrechetMean_dist_sq P hP
  refine ⟨xStar, ⟨hxStar, catZero_hasVarianceInequality_dist_sq hxStar⟩, ?_⟩
  rintro x' ⟨hx', _⟩
  exact huniq x' hx'

/-- The full quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R})$ is not compact. -/
theorem not_compactSpace_wassersteinSpace_two_real :
    ¬ CompactSpace (TauCeti.WassersteinSpace 2 ℝ) := by
  intro hcomp
  obtain ⟨C, hC⟩ :=
    Metric.isBounded_iff.1 (isCompact_univ (X := TauCeti.WassersteinSpace 2 ℝ)).isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let μ₀ : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk (diracProba (0 : ℝ))
      (by
        simp only [diracProba, ProbabilityMeasure.coe_mk]
        exact TauCeti.hasFiniteMoment_dirac 2 0)
  let μn : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk (diracProba (n : ℝ))
      (by
        simp only [diracProba, ProbabilityMeasure.coe_mk]
        exact TauCeti.hasFiniteMoment_dirac 2 (n : ℝ))
  have hd : dist μ₀ μn = (n : ℝ) := by
    rw [TauCeti.WassersteinSpace.dist_def]
    dsimp only [μ₀, μn]
    rw [TauCeti.WassersteinSpace.coe_mk, TauCeti.WassersteinSpace.coe_mk]
    simp only [diracProba, ProbabilityMeasure.coe_mk]
    rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq, zero_sub,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg n), ENNReal.toReal_ofReal (Nat.cast_nonneg n)]
  have hle := hC (Set.mem_univ μ₀) (Set.mem_univ μn)
  linarith

/-- The subset $\mathcal{P}_2([-B, B]) \subseteq \mathcal{P}_2(\mathbb{R})$ of laws supported
on $[-B, B]$. -/
def compactWassersteinSet (B : ℝ) : Set (TauCeti.WassersteinSpace 2 ℝ) :=
  {μ | ((μ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Icc (-B) B)ᶜ = 0}

/-- Definitional expansion of `compactWassersteinSet`. -/
theorem compactWassersteinSet_def (B : ℝ) :
    compactWassersteinSet B =
      {μ : TauCeti.WassersteinSpace 2 ℝ |
        ((μ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Icc (-B) B)ᶜ = 0} := by rfl

/-- Membership characterization for `compactWassersteinSet`. -/
@[simp]
theorem mem_compactWassersteinSet {B : ℝ} {μ : TauCeti.WassersteinSpace 2 ℝ} :
    μ ∈ compactWassersteinSet B ↔
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Icc (-B) B)ᶜ = 0 := by rfl

/-- Any two laws in $\mathcal{P}_2([-B, B])$ ($B \ge 0$) have $W_2(\mu, \nu) \le 2B$. -/
theorem dist_le_two_mul_of_mem_compactWassersteinSet {B : ℝ} (hB : 0 ≤ B)
    {μ ν : TauCeti.WassersteinSpace 2 ℝ} (hμ : μ ∈ compactWassersteinSet B)
    (hν : ν ∈ compactWassersteinSet B) :
    dist μ ν ≤ 2 * B := by
  rw [mem_compactWassersteinSet] at hμ hν
  let μM : Measure ℝ := ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  let νM : Measure ℝ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
  let π : Measure (ℝ × ℝ) := μM.prod νM
  have hπ : TauCeti.IsCoupling π μM νM := TauCeti.isCoupling_prod μM νM
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hW := TauCeti.WassersteinSpace.dist_sq_le_integral hπ
  have h1 : TauCeti.HasFiniteMoment 2 π.fst := by rw [hπ.fst_eq]; exact μ.hasFiniteMoment
  have h2 : TauCeti.HasFiniteMoment 2 π.snd := by rw [hπ.snd_eq]; exact ν.hasFiniteMoment
  have hi := TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment h1 h2
  let s : Set ℝ := Set.Icc (-B) B
  have hnull : π (s ×ˢ s)ᶜ = 0 := by
    have hsub : (s ×ˢ s)ᶜ ⊆ sᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ sᶜ := by
      rintro ⟨x, y⟩ hxy
      rw [Set.mem_compl_iff, Set.mem_prod] at hxy
      rw [Set.mem_union, Set.mem_prod, Set.mem_prod, Set.mem_compl_iff, Set.mem_compl_iff]
      tauto
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hμ, zero_mul]
    · rw [Measure.prod_prod, hν, mul_zero]
  have hae : ∀ᵐ z ∂π, ‖z.1 - z.2‖ ^ 2 ≤ (2 * B) ^ 2 := by
    filter_upwards [mem_ae_iff.2 hnull] with z hz
    rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc] at hz
    have habs : ‖z.1 - z.2‖ ≤ 2 * B := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hz.1.1, hz.2.2], by linarith [hz.1.2, hz.2.1]⟩
    rw [sq, sq]
    exact mul_self_le_mul_self (norm_nonneg _) habs
  have hint_le : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π ≤ (2 * B) ^ 2 := by
    calc
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π ≤ ∫ _ : ℝ × ℝ, (2 * B) ^ 2 ∂π :=
        integral_mono_ae hi (integrable_const _) hae
      _ = (2 * B) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hsq : dist μ ν ^ 2 ≤ (2 * B) ^ 2 := hW.trans hint_le
  by_contra! hgt
  have hlt_sq : (2 * B) ^ 2 < dist μ ν ^ 2 := by
    rw [sq, sq]
    exact mul_self_lt_mul_self (by linarith) hgt
  linarith

/-- For every $B \in \mathbb{R}$, $\mathcal{P}_2([-B, B])$ is closed in
$\mathcal{P}_2(\mathbb{R})$. -/
theorem isClosed_compactWassersteinSet (B : ℝ) : IsClosed (compactWassersteinSet B) := by
  refine IsSeqClosed.isClosed fun μs μ hμs hlim ↦ ?_
  rw [mem_compactWassersteinSet]
  have hlimPM : Tendsto (fun n ↦ (μs n : ProbabilityMeasure ℝ)) atTop
      (𝓝 (μ : ProbabilityMeasure ℝ)) :=
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hlim
  have hG : IsOpen (Set.Icc (-B) B)ᶜ := isClosed_Icc.isOpen_compl
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlimPM hG
  have hzero : (fun n ↦ ((μs n : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Icc (-B) B)ᶜ) =
      fun _ ↦ (0 : ℝ≥0∞) := by
    ext n
    exact mem_compactWassersteinSet.mp (hμs n)
  rw [hzero, liminf_const] at hle
  exact le_antisymm hle bot_le

/-- For every $B \in \mathbb{R}$, $\mathcal{P}_2([-B, B])$ is compact in
$\mathcal{P}_2(\mathbb{R})$. -/
theorem isCompact_compactWassersteinSet (B : ℝ) : IsCompact (compactWassersteinSet B) := by
  have hclosed := isClosed_compactWassersteinSet B
  rw [← hclosed.closure_eq]
  refine (TauCeti.WassersteinSpace.isCompact_closure_iff_exists_setLIntegral_edist_rpow_le
    (X := ℝ) (p := 2) ENNReal.ofNat_ne_top 0).2 fun ε _ ↦ ?_
  refine ⟨Real.toNNReal (max B 0 + 1), fun μ hμ ↦ ?_⟩
  rw [mem_compactWassersteinSet] at hμ
  have hsub : {y : ℝ | Real.toNNReal (max B 0 + 1) ≤ nndist (0 : ℝ) y} ⊆
      (Set.Icc (-B) B)ᶜ := by
    intro y hy
    rw [Set.mem_compl_iff, Set.mem_Icc]
    rintro ⟨hy1, hy2⟩
    have hR : max B 0 + 1 ≤ |y| := by
      have hy' : (Real.toNNReal (max B 0 + 1) : ℝ) ≤ (nndist (0 : ℝ) y : ℝ) :=
        NNReal.coe_le_coe.mpr hy
      rw [Real.coe_toNNReal _ (by positivity), coe_nndist, dist_zero_left,
        Real.norm_eq_abs] at hy'
      exact hy'
    have habs : |y| ≤ B := abs_le.2 ⟨hy1, hy2⟩
    linarith [le_max_left B 0]
  have hmeas0 : ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
      {y : ℝ | Real.toNNReal (max B 0 + 1) ≤ nndist (0 : ℝ) y} = 0 :=
    measure_mono_null hsub hμ
  rw [Measure.restrict_eq_zero.mpr hmeas0, lintegral_zero_measure]
  exact bot_le

/-- For every $B \in \mathbb{R}$, $\mathcal{P}_2([-B, B])$ is totally bounded in
$\mathcal{P}_2(\mathbb{R})$. -/
theorem totallyBounded_compactWassersteinSet (B : ℝ) :
    TotallyBounded (compactWassersteinSet B) :=
  (isCompact_compactWassersteinSet B).totallyBounded

end WassersteinSpaceReal

end Papers.arxiv_2211_17155
