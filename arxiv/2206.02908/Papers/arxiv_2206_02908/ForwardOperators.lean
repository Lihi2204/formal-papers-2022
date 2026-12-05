module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Papanikos, Benedikt Wirth, "A
   non-convex variational model for joint polyenergetic CT reconstruction, sensor denoising and
   material decomposition", arXiv:2206.02908 (v1), https://arxiv.org/abs/2206.02908. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2206_02908.ForwardOperator

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Divergent X-Ray Transform and Dual Backprojection

This module formalizes in Lean with standard axioms the functional-analytic theory of the
divergent X-ray transform $\mathscr{D}$ and its dual backprojection $\mathscr{D}^*$ in
Section 2.1 of Georgios Papanikos and Benedikt Wirth, *"A non-convex variational model for joint
polyenergetic CT reconstruction, sensor denoising and material decomposition"*
(`arXiv:2206.02908v1`).

## Main declarations

* `Papers.arxiv_2206_02908.divXRayRaw`, `Papers.arxiv_2206_02908.divXRayDualRaw`: pointwise
  divergent X-ray transform and backprojection kernels.
* `Papers.arxiv_2206_02908.divXRay`, `Papers.arxiv_2206_02908.divXRayDual`: bounded linear
  operators $\mathscr{D} : L^q(\Omega) \to L^q(\Sigma)$ and
  $\mathscr{D}^* : L^p(\Sigma) \to L^p(\Omega)$ for $1 \le p, q \le \infty$.
* `Papers.arxiv_2206_02908.divXRay_dual_pairing`,
  `Papers.arxiv_2206_02908.inner_divXRayDual_eq_inner_divXRay`,
  `Papers.arxiv_2206_02908.divXRay_nonneg`, `Papers.arxiv_2206_02908.divXRayDual_nonneg`,
  `Papers.arxiv_2206_02908.norm_divXRay_top_le_diam`,
  `Papers.arxiv_2206_02908.divXRay_const_one_ne_zero`: duality pairing, $L^2$ adjointness,
  positivity preservation, $L^\infty$ diameter norm bound, and non-annihilation of constants.

## Source correspondence

* Section 2.1 ("The polyenergetic CT forward operator"):
  * Definition 2.1 (`divXRayRaw`, `divXRay`).
  * Lemma 2.2 (`divXRayDualRaw`, `divXRayDual`, `divXRay_dual_pairing`,
    `inner_divXRayDual_eq_inner_divXRay`, `divXRay_nonneg`, `divXRayDual_nonneg`,
    `norm_divXRay_top_le_diam`, `divXRay_const_one_ne_zero`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Metric Module Set Filter Function
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2206_02908

/-! ### 1. Divergent X-Ray Transform $\mathscr{D}$ and Backprojection $\mathscr{D}^*$ -/

/-- If $\xi$ is a smooth source curve disjoint from $\overline{\Omega}$, there exists $d > 0$
such that $\|z - x\| \ge d$ for all $x \in \xi$ and $z \in \overline{\Omega}$. -/
theorem exists_pos_lower_bound_norm_sub {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ ξ, ∀ z ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))), d ≤ ‖z - x‖ := by
  obtain ⟨r, hr, hlt⟩ := exists_pos_forall_lt_edist
    (IsSmoothSourceCurve.isCompact (ξ := ξ)) isClosed_closure hdisj
  refine ⟨r, hr, fun x hx z hz ↦ ?_⟩
  have hed : (r : ℝ≥0∞) ≤ edist z x := by
    rw [edist_comm]
    exact (hlt x hx z hz).le
  rw [edist_dist, dist_eq_norm] at hed
  exact (ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top (norm_nonneg _)).mp hed

private lemma upper_bound_zpow_source {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ B : ℝ≥0, 0 < B ∧ ∀ x ∈ ξ, ∀ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖z - x‖ ^ (1 - (n : ℤ)) ≤ (B : ℝ) := by
  have hn : 2 ≤ n := Fact.out
  obtain ⟨d, hd, hle⟩ := exists_pos_lower_bound_norm_sub hdisj
  refine ⟨⟨(d ^ (n - 1))⁻¹, by positivity⟩, inv_pos.mpr (pow_pos hd _), fun x hx z hz ↦ ?_⟩
  have hzx : d ≤ ‖z - x‖ := hle x hx z (subset_closure hz)
  rw [show 1 - (n : ℤ) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  exact inv_anti₀ (pow_pos hd _) (pow_le_pow_left₀ hd.le hzx _)

/-- Pointwise divergent X-ray transform:
$(\mathscr{D} u)(x, \theta) = \int_{L^+_{x,\theta} \cap \Omega} u\,\mathrm{d}\mathcal{H}^1$. -/
def divXRayRaw {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : RaySpace n) : ℝ :=
  ∫ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
    (Ω : Set (EuclideanSpace ℝ (Fin n))), u z ∂μHE[1]

theorem divXRayRaw_def {n : ℕ} (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (p : RaySpace n) :
    divXRayRaw Ω u p =
      ∫ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n))), u z ∂μHE[1] := by rfl

/-- Pointwise dual backprojection operator:
$(\mathscr{D}^* w)(z) =
  \int_\xi w(x, \frac{z - x}{\|z - x\|}) \|z - x\|^{1-n}\,\mathrm{d}\mathcal{H}^1(x)$. -/
def divXRayDualRaw {n : ℕ} (ξ : Set (EuclideanSpace ℝ (Fin n)))
    (w : RaySpace n → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x in ξ, w (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) * ‖z - x‖ ^ (1 - (n : ℤ)) ∂μHE[1]

theorem divXRayDualRaw_def {n : ℕ} (ξ : Set (EuclideanSpace ℝ (Fin n)))
    (w : RaySpace n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    divXRayDualRaw ξ w z =
      ∫ x in ξ, w (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) * ‖z - x‖ ^ (1 - (n : ℤ)) ∂μHE[1] := by
  rfl

private lemma aemeasurable_lintegral_halfLine {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) [IsSmoothSourceCurve ξ]
    {U : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hU : Measurable U) :
    AEMeasurable (fun p : RaySpace n ↦
      ∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n))), U z ∂μHE[1]) (rayMeasure Ω ξ) := by
  have hΩ_meas : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) := Ω.isOpen.measurableSet
  refine (Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ici (0 : ℝ)))
    (measurable_ray_eval (hU.indicator hΩ_meas))).aemeasurable.congr ?_
  rw [eventuallyEq_iff_exists_mem]
  refine ⟨rayDomain Ω ξ, self_mem_ae_restrict (measurableSet_rayDomain Ω ξ), fun p hp ↦ ?_⟩
  have hp' := mem_rayDomain_iff.mp hp
  have hθ : ‖(WithLp.ofLp p).2‖ = 1 := mem_sphere_zero_iff_norm.mp hp'.2.1
  have hemb := (isometry_rayParam (WithLp.ofLp p).1 hθ).isClosedEmbedding.measurableEmbedding
  dsimp only
  rw [Set.inter_comm, ← Measure.restrict_restrict hΩ_meas, ← lintegral_indicator hΩ_meas,
    ← map_rayParam_restrict_Ici _ hθ, hemb.lintegral_map]

private lemma aestronglyMeasurable_divXRayRaw_of_measurable {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) [IsSmoothSourceCurve ξ]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Measurable u) :
    AEStronglyMeasurable (divXRayRaw Ω u) (rayMeasure Ω ξ) := by
  have hΩ_meas : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) := Ω.isOpen.measurableSet
  have hc1 : Continuous fun ps : RaySpace n × ℝ ↦ (WithLp.ofLp ps.1).1 :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  have hc2 : Continuous fun ps : RaySpace n × ℝ ↦ ps.2 • (WithLp.ofLp ps.1).2 :=
    continuous_snd.smul
      (continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst))
  have hF : StronglyMeasurable fun p : RaySpace n ↦
      ∫ s in Set.Ici (0 : ℝ), ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator u)
        ((WithLp.ofLp p).1 + s • (WithLp.ofLp p).2) := by
    refine StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ici (0 : ℝ)))
      (f := fun ps : RaySpace n × ℝ ↦
        ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator u)
          ((WithLp.ofLp ps.1).1 + ps.2 • (WithLp.ofLp ps.1).2)) ?_
    exact ((hu.indicator hΩ_meas).comp (hc1.add hc2).measurable).stronglyMeasurable
  refine hF.aestronglyMeasurable.congr ?_
  rw [eventuallyEq_iff_exists_mem]
  refine ⟨rayDomain Ω ξ, self_mem_ae_restrict (measurableSet_rayDomain Ω ξ), fun p hp ↦ ?_⟩
  have hp' := mem_rayDomain_iff.mp hp
  have hθ : ‖(WithLp.ofLp p).2‖ = 1 := mem_sphere_zero_iff_norm.mp hp'.2.1
  have hemb := (isometry_rayParam (WithLp.ofLp p).1 hθ).isClosedEmbedding.measurableEmbedding
  dsimp only [divXRayRaw]
  rw [Set.inter_comm, ← Measure.restrict_restrict hΩ_meas, ← integral_indicator hΩ_meas,
    ← map_rayParam_restrict_Ici _ hθ, hemb.integral_map]

private lemma stronglyMeasurable_divXRayDualRaw_of_measurable {n : ℕ}
    (ξ : Set (EuclideanSpace ℝ (Fin n))) [IsSmoothSourceCurve ξ]
    {w : RaySpace n → ℝ} (hw : Measurable w) :
    StronglyMeasurable (divXRayDualRaw ξ w) := by
  refine StronglyMeasurable.integral_prod_right'
    (ν := (μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ)
    (f := fun zx : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      w (WithLp.toLp 2 (zx.2, ‖zx.1 - zx.2‖⁻¹ • (zx.1 - zx.2))) *
        ‖zx.1 - zx.2‖ ^ (1 - (n : ℤ))) ?_
  have hdiff : Measurable fun zx : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      zx.1 - zx.2 := measurable_fst.sub measurable_snd
  have hnrm : Measurable fun zx : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖zx.1 - zx.2‖ := continuous_norm.measurable.comp hdiff
  exact ((hw.comp ((WithLp.prod_continuous_toLp 2 _ _).measurable.comp
    (measurable_snd.prodMk (hnrm.inv.smul hdiff)))).mul
      (hnrm.pow_const (1 - (n : ℤ)))).stronglyMeasurable

private lemma measurable_source_kernel {n : ℕ} {W : RaySpace n → ℝ≥0∞} (hW : Measurable W) :
    Measurable fun zx : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖zx.1 - zx.2‖ ^ (1 - (n : ℤ))) *
        W (WithLp.toLp 2 (zx.2, ‖zx.1 - zx.2‖⁻¹ • (zx.1 - zx.2))) := by
  have hdiff : Measurable fun zx : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      zx.1 - zx.2 := measurable_fst.sub measurable_snd
  have hnrm : Measurable fun zx : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖zx.1 - zx.2‖ := continuous_norm.measurable.comp hdiff
  have hdir : Measurable fun zx : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖zx.1 - zx.2‖⁻¹ • (zx.1 - zx.2) := hnrm.inv.smul hdiff
  have htoLp : Measurable fun zx : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (zx.2, ‖zx.1 - zx.2‖⁻¹ • (zx.1 - zx.2)) :=
    (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (measurable_snd.prodMk hdir)
  exact (ENNReal.measurable_ofReal.comp (hnrm.pow_const (1 - (n : ℤ)))).mul (hW.comp htoLp)

private lemma measurableSet_halfLine_inter {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    MeasurableSet (halfLine x θ ∩ (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have himg : (fun s : ℝ ↦ x + s • θ) '' Set.Ici 0 = halfLine x θ := by
    ext z; simp [halfLine_def, eq_comm]
  rw [← himg]
  exact ((isometry_rayParam x hθ).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
    measurableSet_Ici).inter Ω.isOpen.measurableSet

private lemma ae_rayMeasure_halfLine_null_of_domain_null {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN_null : domainMeasure Ω N = 0) :
    ∀ᵐ p ∂rayMeasure Ω ξ,
      μHE[1] (N ∩ (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n))))) = 0 := by
  let M := toMeasurable (domainMeasure Ω) N
  let indM : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := M.indicator (fun _ ↦ 1)
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hindM_meas : Measurable indM := measurable_const.indicator hM_meas
  have hM_null : domainMeasure Ω M = 0 := by rw [measure_toMeasurable, hN_null]
  have hpol := lintegral_rayMeasure_halfLine_eq Ω ξ (U := indM) (W := fun _ ↦ 1)
    hindM_meas measurable_const
  simp only [mul_one] at hpol
  have hm_ker : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) ∂μHE[1] :=
    Measurable.lintegral_prod_right'
      (ν := (μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ)
      (by simpa only [mul_one] using
        measurable_source_kernel (W := fun _ ↦ 1) measurable_const)
  have hrhs0 : ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      indM z * ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) ∂μHE[1] = 0 := by
    refine (lintegral_eq_zero_iff' (hindM_meas.mul hm_ker).aemeasurable).mpr ?_
    refine measure_mono_null (fun z hz ↦ ?_) hM_null
    by_contra hzm
    apply hz
    change M.indicator (fun _ ↦ (1 : ℝ≥0∞)) z * _ = 0
    rw [Set.indicator_of_notMem hzm, zero_mul]
  rw [hrhs0] at hpol
  have hae := (lintegral_eq_zero_iff'
    (aemeasurable_lintegral_halfLine Ω ξ hindM_meas)).mp hpol
  filter_upwards [hae] with p hp0
  have hp0' : ∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
      (Ω : Set (EuclideanSpace ℝ (Fin n))), M.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μHE[1] = 0 := hp0
  rw [setLIntegral_indicator hM_meas, setLIntegral_one] at hp0'
  refine measure_mono_null (fun z hz ↦ ?_) hp0'
  exact ⟨subset_toMeasurable (domainMeasure Ω) N hz.1, hz.2⟩

/-- Almost-everywhere congruence of `divXRayRaw` under `domainMeasure Ω`-almost-everywhere
equality. -/
theorem divXRayRaw_congr_ae {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h : u₁ =ᵐ[domainMeasure Ω] u₂) :
    divXRayRaw Ω u₁ =ᵐ[rayMeasure Ω ξ] divXRayRaw Ω u₂ := by
  have hnull : domainMeasure Ω {z | u₁ z ≠ u₂ z} = 0 := by
    change domainMeasure Ω {z | ¬ u₁ z = u₂ z} = 0
    exact ae_iff.mp h
  filter_upwards [ae_rayMeasure_halfLine_null_of_domain_null hnull,
    self_mem_ae_restrict (measurableSet_rayDomain Ω ξ)] with p hp0 hpdom
  have hpdom' := mem_rayDomain_iff.mp hpdom
  have hL_meas := measurableSet_halfLine_inter Ω (WithLp.ofLp p).1
    (mem_sphere_zero_iff_norm.mp hpdom'.2.1)
  refine setIntegral_congr_ae hL_meas ?_
  change μHE[1] {z | ¬ ((z ∈ halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) → u₁ z = u₂ z)} = 0
  exact measure_mono_null (fun z hz ↦ by push Not at hz; exact ⟨hz.2, hz.1⟩) hp0

private lemma ae_domain_source_null_of_rayMeasure_null {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {N : Set (RaySpace n)} (hN_null : rayMeasure Ω ξ N = 0) :
    ∀ᵐ z ∂domainMeasure Ω,
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ)
        {x | WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)) ∈ N} = 0 := by
  let M := toMeasurable (rayMeasure Ω ξ) N
  let indM : RaySpace n → ℝ≥0∞ := M.indicator (fun _ ↦ 1)
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hindM_meas : Measurable indM := measurable_const.indicator hM_meas
  have hM_null : rayMeasure Ω ξ M = 0 := by rw [measure_toMeasurable, hN_null]
  have hpol := lintegral_rayMeasure_halfLine_eq Ω ξ (U := fun _ ↦ 1) (W := indM)
    measurable_const hindM_meas
  simp only [one_mul] at hpol
  have hm_lhs : AEMeasurable (fun p : RaySpace n ↦
      (∫⁻ _ in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 : ℝ≥0∞) ∂μHE[1]) * indM p)
      (rayMeasure Ω ξ) :=
    (aemeasurable_lintegral_halfLine Ω ξ measurable_const).mul hindM_meas.aemeasurable
  have hlhs0 : ∫⁻ p, (∫⁻ _ in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 : ℝ≥0∞) ∂μHE[1]) *
      indM p ∂rayMeasure Ω ξ = 0 := by
    refine (lintegral_eq_zero_iff' hm_lhs).mpr ?_
    refine measure_mono_null (fun p hp ↦ ?_) hM_null
    by_contra hpm
    apply hp
    change _ * M.indicator (fun _ ↦ (1 : ℝ≥0∞)) p = 0
    rw [Set.indicator_of_notMem hpm, mul_zero]
  rw [hlhs0] at hpol
  have hm_out : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
        indM (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) ∂μHE[1] :=
    Measurable.lintegral_prod_right'
      (ν := (μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ)
      (measurable_source_kernel hindM_meas)
  have hae := (lintegral_eq_zero_iff' hm_out.aemeasurable).mp hpol.symm
  filter_upwards [hae, self_mem_ae_restrict Ω.isOpen.measurableSet] with z hz0 hzΩ
  have hm_in : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
        indM (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) := by
    have hd1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ z - x :=
      measurable_const.sub measurable_id
    have hn1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖z - x‖ :=
      continuous_norm.measurable.comp hd1
    exact (ENNReal.measurable_ofReal.comp (hn1.pow_const (1 - (n : ℤ)))).mul
      (hindM_meas.comp ((WithLp.prod_continuous_toLp 2 _ _).measurable.comp
        (measurable_id.prodMk (hn1.inv.smul hd1))))
  have hz0' : ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
      indM (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) ∂μHE[1] = 0 := hz0
  have hae_x := (lintegral_eq_zero_iff' hm_in.aemeasurable).mp hz0'
  have hae_x' : ∀ᵐ x ∂((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ),
      WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)) ∉ M := by
    filter_upwards [hae_x, self_mem_ae_restrict IsSmoothSourceCurve.measurableSet] with x hx0 hxξ
    intro hxM
    have hx0' : ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
        M.indicator (fun _ ↦ (1 : ℝ≥0∞)) (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) = 0 := hx0
    have hzx : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
      Set.disjoint_left.mp hdisj hxξ (subset_closure (h ▸ hzΩ)))
    have hpos : 0 < ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) :=
      ENNReal.ofReal_pos.mpr (zpow_pos hzx _)
    rw [Set.indicator_of_mem hxM, mul_one] at hx0'
    exact hpos.ne' hx0'
  have hsub : {x : EuclideanSpace ℝ (Fin n) | WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)) ∈ N} ⊆
      {x | ¬ WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)) ∉ M} := fun x hx ↦
    not_not.mpr (subset_toMeasurable (rayMeasure Ω ξ) N hx)
  exact measure_mono_null hsub (ae_iff.mp hae_x')

/-- Almost-everywhere congruence of `divXRayDualRaw` under `rayMeasure Ω ξ`-almost-everywhere
equality. -/
theorem divXRayDualRaw_congr_ae {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {w₁ w₂ : RaySpace n → ℝ} (h : w₁ =ᵐ[rayMeasure Ω ξ] w₂) :
    divXRayDualRaw ξ w₁ =ᵐ[domainMeasure Ω] divXRayDualRaw ξ w₂ := by
  have hnull : rayMeasure Ω ξ {p | w₁ p ≠ w₂ p} = 0 := ae_iff.mp h
  filter_upwards [ae_domain_source_null_of_rayMeasure_null hdisj hnull] with z hz0
  refine integral_congr_ae (ae_iff.mpr ?_)
  exact measure_mono_null (fun x hx ↦ fun h12 ↦ hx (congrArg (· * _) h12)) hz0

private def divXRayBoundConst {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) (B : ℝ≥0) (q : ℝ≥0∞) : ℝ≥0 :=
  let D := Real.toNNReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))))
  if q = (∞ : ℝ≥0∞) then D
  else D ^ (1 - 1 / q.toReal) * (B * (μHE[1] ξ).toNNReal) ^ (1 / q.toReal)

private def divXRayDualBoundConst {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (ξ : Set (EuclideanSpace ℝ (Fin n))) (B : ℝ≥0) (p : ℝ≥0∞) : ℝ≥0 :=
  let D := Real.toNNReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))))
  let BL := B * (μHE[1] ξ).toNNReal
  if p = (∞ : ℝ≥0∞) then BL else BL ^ (1 - 1 / p.toReal) * D ^ (1 / p.toReal)

private lemma memLp_divXRayRaw_aux {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {B : ℝ≥0} (hB_le : ∀ x ∈ ξ, ∀ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖z - x‖ ^ (1 - (n : ℤ)) ≤ (B : ℝ))
    (q : ℝ≥0∞) [hq_fact : Fact (1 ≤ q)]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u q (domainMeasure Ω)) :
    MemLp (divXRayRaw Ω u) q (rayMeasure Ω ξ) ∧
      eLpNorm (divXRayRaw Ω u) q (rayMeasure Ω ξ) ≤
        divXRayBoundConst Ω ξ B q * eLpNorm u q (domainMeasure Ω) := by
  have hq1 : 1 ≤ q := hq_fact.out
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := hu.aestronglyMeasurable.mk u
  have hu₀_meas : Measurable u₀ := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu_ae : u =ᵐ[domainMeasure Ω] u₀ := hu.aestronglyMeasurable.ae_eq_mk
  have hDu_ae : divXRayRaw Ω u =ᵐ[rayMeasure Ω ξ] divXRayRaw Ω u₀ :=
    divXRayRaw_congr_ae hu_ae
  let D : ℝ≥0 := Real.toNNReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))))
  let Lξ : ℝ≥0 := (μHE[1] ξ).toNNReal
  suffices hbd : eLpNorm (divXRayRaw Ω u) q (rayMeasure Ω ξ) ≤
      divXRayBoundConst Ω ξ B q * eLpNorm u q (domainMeasure Ω) from
    ⟨hbd.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLpNorm_lt_top), hbd⟩
  by_cases hq_top : q = (∞ : ℝ≥0∞)
  · subst hq_top
    simp only [divXRayBoundConst, ↓reduceIte]
    rw [eLpNorm_congr_ae hDu_ae, eLpNorm_congr_ae hu_ae,
      eLpNorm_exponent_top (aestronglyMeasurable_divXRayRaw_of_measurable Ω ξ hu₀_meas),
      eLpNorm_exponent_top hu₀_meas.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hae_u₀ := eNorm_ae_le_eLpNormEssSup u₀ (domainMeasure Ω)
    have hnull : domainMeasure Ω {z | ¬ ‖u₀ z‖ₑ ≤ eLpNormEssSup u₀ (domainMeasure Ω)} = 0 :=
      ae_iff.mp hae_u₀
    filter_upwards [ae_rayMeasure_halfLine_null_of_domain_null hnull,
      self_mem_ae_restrict (measurableSet_rayDomain Ω ξ)] with p hp0 hpdom
    have hpdom' := mem_rayDomain_iff.mp hpdom
    have hθ : ‖(WithLp.ofLp p).2‖ = 1 := mem_sphere_zero_iff_norm.mp hpdom'.2.1
    have hL_meas := measurableSet_halfLine_inter Ω (WithLp.ofLp p).1 hθ
    calc
      ‖divXRayRaw Ω u₀ p‖ₑ
        ≤ ∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ ∂μHE[1] :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n))),
            eLpNormEssSup u₀ (domainMeasure Ω) ∂μHE[1] := by
          refine lintegral_mono_ae (ae_iff.mpr ?_)
          rw [Measure.restrict_apply' hL_meas]
          exact hp0
      _ = eLpNormEssSup u₀ (domainMeasure Ω) *
            μHE[1] (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
              (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
          setLIntegral_const _ _
      _ ≤ eLpNormEssSup u₀ (domainMeasure Ω) *
            ENNReal.ofReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
          gcongr; exact euclideanHausdorffMeasure_halfLine_inter_le_diam hΩb _ hθ
      _ = ↑D * eLpNormEssSup u₀ (domainMeasure Ω) := by rw [mul_comm, ENNReal.ofReal]
  · simp only [divXRayBoundConst, hq_top, ↓reduceIte]
    let qr : ℝ := q.toReal
    have hqr1 : 1 ≤ qr := by simpa using ENNReal.toReal_mono hq_top hq1
    have hqr_pos : 0 < qr := zero_lt_one.trans_le hqr1
    rw [eLpNorm_congr_ae hDu_ae, eLpNorm_congr_ae hu_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
        (aestronglyMeasurable_divXRayRaw_of_measurable Ω ξ hu₀_meas),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hu₀_meas.aestronglyMeasurable]
    change (∫⁻ p, ‖divXRayRaw Ω u₀ p‖ₑ ^ qr ∂rayMeasure Ω ξ) ^ (1 / qr) ≤
      ↑(D ^ (1 - 1 / qr) * (B * Lξ) ^ (1 / qr)) * (∫⁻ z, ‖u₀ z‖ₑ ^ qr ∂domainMeasure Ω) ^ (1 / qr)
    have hp_ray : ∀ p ∈ rayDomain Ω ξ,
        ‖divXRayRaw Ω u₀ p‖ₑ ^ qr ≤
          (↑D : ℝ≥0∞) ^ (qr - 1) *
            ∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
              (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ ^ qr ∂μHE[1] := by
      intro p hpdom
      have hpdom' := mem_rayDomain_iff.mp hpdom
      have hθ : ‖(WithLp.ofLp p).2‖ = 1 := mem_sphere_zero_iff_norm.mp hpdom'.2.1
      rcases eq_or_lt_of_le hqr1 with hqr_eq1 | hqr_gt1
      · rw [← hqr_eq1, sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one, divXRayRaw_def]
        simpa only [ENNReal.rpow_one] using eNorm_integral_le_lintegral_eNorm u₀
      · have hpq := Real.HolderConjugate.conjExponent hqr_gt1
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq
          ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
            (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
              (Ω : Set (EuclideanSpace ℝ (Fin n)))))
          hpq hu₀_meas.eNorm.aemeasurable aemeasurable_const (g := 1)
        simp only [Pi.mul_apply, Pi.one_apply, mul_one, ENNReal.one_rpow, setLIntegral_one]
          at hhold
        have hlen_le : μHE[1] (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤ ↑D := by
          simpa [D, ENNReal.ofReal] using
            euclideanHausdorffMeasure_halfLine_inter_le_diam hΩb _ hθ
        have hq_exp : (1 / Real.conjExponent qr) * qr = qr - 1 := by
          rw [one_div_mul_eq_div, hpq.div_conj_eq_sub_one]
        calc
          ‖divXRayRaw Ω u₀ p‖ₑ ^ qr
            ≤ (∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
                (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ ∂μHE[1]) ^ qr :=
              ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hqr_pos.le
          _ ≤ ((∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
                  (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ ^ qr ∂μHE[1]) ^ (1 / qr) *
                (↑D : ℝ≥0∞) ^ (1 / Real.conjExponent qr)) ^ qr := by
              refine ENNReal.rpow_le_rpow (hhold.trans ?_) hqr_pos.le
              gcongr; exact hpq.symm.one_div_nonneg
          _ = (↑D : ℝ≥0∞) ^ (qr - 1) *
                ∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
                  (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ ^ qr ∂μHE[1] := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hqr_pos.le, ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul, one_div_mul_cancel hqr_pos.ne', ENNReal.rpow_one,
                hq_exp, mul_comm]
    have hint_le :
        ∫⁻ p, ‖divXRayRaw Ω u₀ p‖ₑ ^ qr ∂rayMeasure Ω ξ ≤
          (↑D : ℝ≥0∞) ^ (qr - 1) * ↑(B * Lξ) * ∫⁻ z, ‖u₀ z‖ₑ ^ qr ∂domainMeasure Ω := by
      have hpol := lintegral_rayMeasure_halfLine_eq Ω ξ (U := fun z ↦ ‖u₀ z‖ₑ ^ qr)
        (W := fun _ ↦ 1) (hu₀_meas.eNorm.pow_const qr) measurable_const
      simp only [mul_one] at hpol
      calc
        ∫⁻ p, ‖divXRayRaw Ω u₀ p‖ₑ ^ qr ∂rayMeasure Ω ξ
          ≤ ∫⁻ p, (↑D : ℝ≥0∞) ^ (qr - 1) *
              (∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
                  (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ ^ qr ∂μHE[1])
              ∂rayMeasure Ω ξ :=
            setLIntegral_mono' (measurableSet_rayDomain Ω ξ) hp_ray
        _ = (↑D : ℝ≥0∞) ^ (qr - 1) *
              ∫⁻ p, ∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
                  (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ ^ qr ∂μHE[1]
              ∂rayMeasure Ω ξ :=
            lintegral_const_mul'' _
              (aemeasurable_lintegral_halfLine Ω ξ (hu₀_meas.eNorm.pow_const qr))
        _ = (↑D : ℝ≥0∞) ^ (qr - 1) *
              ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ ^ qr *
                (∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) ∂μHE[1]) := by
            rw [hpol]
        _ ≤ (↑D : ℝ≥0∞) ^ (qr - 1) *
              ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ ^ qr * ↑(B * Lξ) := by
            refine mul_le_mul_right (setLIntegral_mono' Ω.isOpen.measurableSet fun z hz ↦ ?_) _
            refine mul_le_mul_right ?_ _
            calc
              ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) ∂μHE[1]
                ≤ ∫⁻ _ in ξ, ↑B ∂μHE[1] :=
                  setLIntegral_mono' IsSmoothSourceCurve.measurableSet fun x hx ↦ by
                    rw [← ENNReal.ofReal_coe_nnreal]
                    exact ENNReal.ofReal_le_ofReal (hB_le x hx z hz)
              _ = ↑B * μHE[1] ξ := setLIntegral_const _ _
              _ = ↑(B * Lξ) := by
                  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal IsSmoothSourceCurve.measure_lt_top.ne]
        _ = (↑D : ℝ≥0∞) ^ (qr - 1) * ↑(B * Lξ) * ∫⁻ z, ‖u₀ z‖ₑ ^ qr ∂domainMeasure Ω := by
            rw [lintegral_mul_const _ (hu₀_meas.eNorm.pow_const qr), ← mul_assoc,
              mul_right_comm]
    calc
      (∫⁻ p, ‖divXRayRaw Ω u₀ p‖ₑ ^ qr ∂rayMeasure Ω ξ) ^ (1 / qr)
        ≤ ((↑D : ℝ≥0∞) ^ (qr - 1) * ↑(B * Lξ) * ∫⁻ z, ‖u₀ z‖ₑ ^ qr ∂domainMeasure Ω) ^
            (1 / qr) :=
          ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = ↑(D ^ (1 - 1 / qr) * (B * Lξ) ^ (1 / qr)) *
            (∫⁻ z, ‖u₀ z‖ₑ ^ qr ∂domainMeasure Ω) ^ (1 / qr) := by
          have hexp1 : ((↑D : ℝ≥0∞) ^ (qr - 1)) ^ (1 / qr) = ↑(D ^ (1 - 1 / qr)) := by
            rw [← ENNReal.rpow_mul, show (qr - 1) * (1 / qr) = 1 - 1 / qr by field_simp,
              ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr (div_le_one_of_le₀ hqr1 hqr_pos.le))]
          have hexp2 : (↑(B * Lξ) : ℝ≥0∞) ^ (1 / qr) = ↑((B * Lξ) ^ (1 / qr)) := by
            rw [ENNReal.coe_rpow_of_nonneg _ (by positivity)]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hexp1, hexp2, ← ENNReal.coe_mul]

private lemma memLp_divXRayDualRaw_aux {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {B : ℝ≥0} (hB_le : ∀ x ∈ ξ, ∀ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖z - x‖ ^ (1 - (n : ℤ)) ≤ (B : ℝ))
    (p : ℝ≥0∞) [hp_fact : Fact (1 ≤ p)]
    {w : RaySpace n → ℝ} (hw : MemLp w p (rayMeasure Ω ξ)) :
    MemLp (divXRayDualRaw ξ w) p (domainMeasure Ω) ∧
      eLpNorm (divXRayDualRaw ξ w) p (domainMeasure Ω) ≤
        divXRayDualBoundConst Ω ξ B p * eLpNorm w p (rayMeasure Ω ξ) := by
  have hp1 : 1 ≤ p := hp_fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  let w₀ : RaySpace n → ℝ := hw.aestronglyMeasurable.mk w
  have hw₀_meas : Measurable w₀ := hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw_ae : w =ᵐ[rayMeasure Ω ξ] w₀ := hw.aestronglyMeasurable.ae_eq_mk
  have hDw_ae : divXRayDualRaw ξ w =ᵐ[domainMeasure Ω] divXRayDualRaw ξ w₀ :=
    divXRayDualRaw_congr_ae hdisj hw_ae
  let D : ℝ≥0 := Real.toNNReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))))
  let BL : ℝ≥0 := B * (μHE[1] ξ).toNNReal
  suffices hbd : eLpNorm (divXRayDualRaw ξ w) p (domainMeasure Ω) ≤
      divXRayDualBoundConst Ω ξ B p * eLpNorm w p (rayMeasure Ω ξ) from
    ⟨hbd.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hw.eLpNorm_lt_top), hbd⟩
  by_cases hp_top : p = (∞ : ℝ≥0∞)
  · subst hp_top
    simp only [divXRayDualBoundConst, ↓reduceIte]
    rw [eLpNorm_congr_ae hDw_ae, eLpNorm_congr_ae hw_ae,
      eLpNorm_exponent_top
        (stronglyMeasurable_divXRayDualRaw_of_measurable ξ hw₀_meas).aestronglyMeasurable,
      eLpNorm_exponent_top hw₀_meas.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hae_w₀ := eNorm_ae_le_eLpNormEssSup w₀ (rayMeasure Ω ξ)
    have hnull : rayMeasure Ω ξ {q | ¬ ‖w₀ q‖ₑ ≤ eLpNormEssSup w₀ (rayMeasure Ω ξ)} = 0 :=
      ae_iff.mp hae_w₀
    filter_upwards [ae_domain_source_null_of_rayMeasure_null hdisj hnull,
      self_mem_ae_restrict Ω.isOpen.measurableSet] with z hz0 hzΩ
    calc
      ‖divXRayDualRaw ξ w₀ z‖ₑ
        ≤ ∫⁻ x in ξ, ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) *
            ‖z - x‖ ^ (1 - (n : ℤ))‖ₑ ∂μHE[1] := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ in ξ, eLpNormEssSup w₀ (rayMeasure Ω ξ) * ↑B ∂μHE[1] := by
          refine lintegral_mono_ae ?_
          have hae_x : ∀ᵐ x ∂((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ),
              ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))‖ₑ ≤
                eLpNormEssSup w₀ (rayMeasure Ω ξ) := ae_iff.mpr hz0
          filter_upwards [hae_x, self_mem_ae_restrict IsSmoothSourceCurve.measurableSet]
            with x hx_le hxξ
          rw [eNorm_mul]; gcongr
          have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
            Set.disjoint_left.mp hdisj hxξ (subset_closure (h ▸ hzΩ)))
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (zpow_pos hzx_pos _),
            ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (hB_le x hxξ z hzΩ)
      _ = eLpNormEssSup w₀ (rayMeasure Ω ξ) * ↑B * μHE[1] ξ := setLIntegral_const _ _
      _ = ↑BL * eLpNormEssSup w₀ (rayMeasure Ω ξ) := by
          rw [mul_assoc, mul_comm (eLpNormEssSup _ _), ENNReal.coe_mul,
            ENNReal.coe_toNNReal IsSmoothSourceCurve.measure_lt_top.ne]
  · simp only [divXRayDualBoundConst, hp_top, ↓reduceIte]
    let pr : ℝ := p.toReal
    have hpr1 : 1 ≤ pr := by simpa using ENNReal.toReal_mono hp_top hp1
    have hpr_pos : 0 < pr := zero_lt_one.trans_le hpr1
    rw [eLpNorm_congr_ae hDw_ae, eLpNorm_congr_ae hw_ae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (stronglyMeasurable_divXRayDualRaw_of_measurable ξ hw₀_meas).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hw₀_meas.aestronglyMeasurable]
    change (∫⁻ z, ‖divXRayDualRaw ξ w₀ z‖ₑ ^ pr ∂domainMeasure Ω) ^ (1 / pr) ≤
      ↑(BL ^ (1 - 1 / pr) * D ^ (1 / pr)) * (∫⁻ q, ‖w₀ q‖ₑ ^ pr ∂rayMeasure Ω ξ) ^ (1 / pr)
    have hz_dom : ∀ z ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖divXRayDualRaw ξ w₀ z‖ₑ ^ pr ≤
          (↑BL : ℝ≥0∞) ^ (pr - 1) *
            ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
              ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))‖ₑ ^ pr ∂μHE[1] := by
      intro z hzΩ
      have hker_le : ∀ x ∈ ξ,
          ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) * ‖z - x‖ ^ (1 - (n : ℤ))‖ₑ ≤
            ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
              ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))‖ₑ := fun x hxξ ↦ by
        rw [eNorm_mul, mul_comm]; gcongr
        have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
          Set.disjoint_left.mp hdisj hxξ (subset_closure (h ▸ hzΩ)))
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (zpow_pos hzx_pos _)]
      rcases eq_or_lt_of_le hpr1 with hpr_eq1 | hpr_gt1
      · rw [← hpr_eq1, sub_self, ENNReal.rpow_zero, one_mul, ENNReal.rpow_one]
        exact (eNorm_integral_le_lintegral_eNorm _).trans
          (setLIntegral_mono' IsSmoothSourceCurve.measurableSet fun x hx ↦
            (hker_le x hx).trans_eq (by rw [ENNReal.rpow_one]))
      · have hpq := Real.HolderConjugate.conjExponent hpr_gt1
        let Kz : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
          fun x ↦ ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ)))
        let Wz : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
          fun x ↦ ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))‖ₑ
        have hKz_meas : Measurable Kz := by
          have hd : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖z - x‖ :=
            continuous_norm.measurable.comp (measurable_const.sub measurable_id)
          exact ENNReal.measurable_ofReal.comp (hd.pow_const (1 - (n : ℤ)))
        have hWz_meas : Measurable Wz := by
          have hd1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ z - x :=
            measurable_const.sub measurable_id
          exact hw₀_meas.eNorm.comp ((WithLp.prod_continuous_toLp 2 _ _).measurable.comp
            (measurable_id.prodMk ((continuous_norm.measurable.comp hd1).inv.smul hd1)))
        have hsum_exp : 1 / pr + 1 / Real.conjExponent pr = 1 := by
          simpa only [one_div] using hpq.inv_add_inv_eq_one
        have hsplit (x : EuclideanSpace ℝ (Fin n)) : Kz x * Wz x =
            (Kz x ^ (1 / pr) * Wz x) * Kz x ^ (1 / Real.conjExponent pr) := by
          rw [mul_comm (Kz x ^ (1 / pr)), mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
            hpq.one_div_nonneg hpq.symm.one_div_nonneg, hsum_exp, ENNReal.rpow_one, mul_comm]
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq
          ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ) hpq
          ((hKz_meas.pow_const (1 / pr)).mul hWz_meas).aemeasurable
          (hKz_meas.pow_const (1 / Real.conjExponent pr)).aemeasurable
        have hK_le : ∫⁻ x in ξ, Kz x ∂μHE[1] ≤ ↑BL := by
          calc
            ∫⁻ x in ξ, Kz x ∂μHE[1] ≤ ∫⁻ _ in ξ, ↑B ∂μHE[1] :=
              setLIntegral_mono' IsSmoothSourceCurve.measurableSet fun x hx ↦ by
                rw [← ENNReal.ofReal_coe_nnreal]
                exact ENNReal.ofReal_le_ofReal (hB_le x hx z hzΩ)
            _ = ↑B * μHE[1] ξ := setLIntegral_const _ _
            _ = ↑BL := by
                rw [ENNReal.coe_mul, ENNReal.coe_toNNReal IsSmoothSourceCurve.measure_lt_top.ne]
        have hp_exp : (1 / Real.conjExponent pr) * pr = pr - 1 := by
          rw [one_div_mul_eq_div, hpq.div_conj_eq_sub_one]
        calc
          ‖divXRayDualRaw ξ w₀ z‖ₑ ^ pr
            ≤ (∫⁻ x in ξ, Kz x * Wz x ∂μHE[1]) ^ pr :=
              ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans
                (setLIntegral_mono' IsSmoothSourceCurve.measurableSet hker_le)) hpr_pos.le
          _ ≤ ((∫⁻ x in ξ, Kz x * Wz x ^ pr ∂μHE[1]) ^ (1 / pr) *
                (↑BL : ℝ≥0∞) ^ (1 / Real.conjExponent pr)) ^ pr := by
              refine ENNReal.rpow_le_rpow ?_ hpr_pos.le
              calc
                ∫⁻ x in ξ, Kz x * Wz x ∂μHE[1]
                  = ∫⁻ x in ξ, ((fun y ↦ Kz y ^ (1 / pr) * Wz y) *
                      (fun y ↦ Kz y ^ (1 / Real.conjExponent pr))) x ∂μHE[1] :=
                    lintegral_congr hsplit
                _ ≤ (∫⁻ x in ξ, (Kz x ^ (1 / pr) * Wz x) ^ pr ∂μHE[1]) ^ (1 / pr) *
                      (∫⁻ x in ξ, (Kz x ^ (1 / Real.conjExponent pr)) ^ Real.conjExponent pr
                        ∂μHE[1]) ^ (1 / Real.conjExponent pr) := hhold
                _ ≤ (∫⁻ x in ξ, Kz x * Wz x ^ pr ∂μHE[1]) ^ (1 / pr) *
                      (↑BL : ℝ≥0∞) ^ (1 / Real.conjExponent pr) := by
                    have hsimp1 : ∀ x, (Kz x ^ (1 / pr) * Wz x) ^ pr = Kz x * Wz x ^ pr :=
                      fun x ↦ by
                        rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le, ← ENNReal.rpow_mul,
                          one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one]
                    have hsimp2 : ∀ x,
                        (Kz x ^ (1 / Real.conjExponent pr)) ^ Real.conjExponent pr = Kz x :=
                      fun x ↦ by
                        rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.symm.pos.ne',
                          ENNReal.rpow_one]
                    simp_rw [hsimp1, hsimp2]
                    gcongr; exact hpq.symm.one_div_nonneg
          _ = (↑BL : ℝ≥0∞) ^ (pr - 1) * ∫⁻ x in ξ, Kz x * Wz x ^ pr ∂μHE[1] := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le, ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne', ENNReal.rpow_one,
                hp_exp, mul_comm]
    have hint_le :
        ∫⁻ z, ‖divXRayDualRaw ξ w₀ z‖ₑ ^ pr ∂domainMeasure Ω ≤
          (↑BL : ℝ≥0∞) ^ (pr - 1) * ↑D * ∫⁻ q, ‖w₀ q‖ₑ ^ pr ∂rayMeasure Ω ξ := by
      have hm_inner : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
          ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
            ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))‖ₑ ^ pr ∂μHE[1] :=
        Measurable.lintegral_prod_right'
          (ν := (μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ)
          (measurable_source_kernel (hw₀_meas.eNorm.pow_const pr))
      have hpol := lintegral_rayMeasure_halfLine_eq Ω ξ (U := fun _ ↦ 1)
        (W := fun q ↦ ‖w₀ q‖ₑ ^ pr) measurable_const (hw₀_meas.eNorm.pow_const pr)
      simp only [one_mul, setLIntegral_one] at hpol
      calc
        ∫⁻ z, ‖divXRayDualRaw ξ w₀ z‖ₑ ^ pr ∂domainMeasure Ω
          ≤ ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), (↑BL : ℝ≥0∞) ^ (pr - 1) *
              ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
                ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))‖ₑ ^ pr ∂μHE[1] :=
            setLIntegral_mono' Ω.isOpen.measurableSet hz_dom
        _ = (↑BL : ℝ≥0∞) ^ (pr - 1) *
              ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))),
                ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
                  ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))‖ₑ ^ pr ∂μHE[1] :=
            lintegral_const_mul'' _ hm_inner.aemeasurable
        _ = (↑BL : ℝ≥0∞) ^ (pr - 1) *
              ∫⁻ q, μHE[1] (halfLine (WithLp.ofLp q).1 (WithLp.ofLp q).2 ∩
                  (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
                ‖w₀ q‖ₑ ^ pr ∂rayMeasure Ω ξ := by
            rw [← hpol]
        _ ≤ (↑BL : ℝ≥0∞) ^ (pr - 1) * ∫⁻ q, ↑D * ‖w₀ q‖ₑ ^ pr ∂rayMeasure Ω ξ := by
            refine mul_le_mul_right (setLIntegral_mono' (measurableSet_rayDomain Ω ξ)
              fun q hqdom ↦ mul_le_mul_left ?_ _) _
            simpa [D, ENNReal.ofReal] using euclideanHausdorffMeasure_halfLine_inter_le_diam hΩb _
              (mem_sphere_zero_iff_norm.mp (mem_rayDomain_iff.mp hqdom).2.1)
        _ = (↑BL : ℝ≥0∞) ^ (pr - 1) * ↑D * ∫⁻ q, ‖w₀ q‖ₑ ^ pr ∂rayMeasure Ω ξ := by
            rw [lintegral_const_mul _ (hw₀_meas.eNorm.pow_const pr), mul_assoc]
    calc
      (∫⁻ z, ‖divXRayDualRaw ξ w₀ z‖ₑ ^ pr ∂domainMeasure Ω) ^ (1 / pr)
        ≤ ((↑BL : ℝ≥0∞) ^ (pr - 1) * ↑D * ∫⁻ q, ‖w₀ q‖ₑ ^ pr ∂rayMeasure Ω ξ) ^ (1 / pr) :=
          ENNReal.rpow_le_rpow hint_le (by positivity)
      _ = ↑(BL ^ (1 - 1 / pr) * D ^ (1 / pr)) *
            (∫⁻ q, ‖w₀ q‖ₑ ^ pr ∂rayMeasure Ω ξ) ^ (1 / pr) := by
          have hexp1 : ((↑BL : ℝ≥0∞) ^ (pr - 1)) ^ (1 / pr) = ↑(BL ^ (1 - 1 / pr)) := by
            rw [← ENNReal.rpow_mul, show (pr - 1) * (1 / pr) = 1 - 1 / pr by field_simp,
              ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr (div_le_one_of_le₀ hpr1 hpr_pos.le))]
          have hexp2 : (↑D : ℝ≥0∞) ^ (1 / pr) = ↑(D ^ (1 / pr)) := by
            rw [ENNReal.coe_rpow_of_nonneg _ (by positivity)]
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hexp1, hexp2, ← ENNReal.coe_mul]

/-- Functions in $L^q(\Omega)$ ($1 \le q \le \infty$) are integrable along $\mathcal{H}^n$-almost
every active ray segment $L^+_{x,\theta} \cap \Omega$. -/
theorem integrableOn_halfLine_of_memLp {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u q (domainMeasure Ω)) :
    ∀ᵐ p ∂rayMeasure Ω ξ,
      IntegrableOn u (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n)))) μHE[1] := by
  have : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩb
  have hu1 : MemLp u 1 (domainMeasure Ω) := hu.mono_exponent Fact.out
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := hu1.aestronglyMeasurable.mk u
  have hu₀_meas : Measurable u₀ := hu1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu_ae : u =ᵐ[domainMeasure Ω] u₀ := hu1.aestronglyMeasurable.ae_eq_mk
  have hnull : domainMeasure Ω {z | u z ≠ u₀ z} = 0 := ae_iff.mp hu_ae
  obtain ⟨B, _, hB_le⟩ := upper_bound_zpow_source hdisj
  have hpol := lintegral_rayMeasure_halfLine_eq Ω ξ (U := fun z ↦ ‖u₀ z‖ₑ) (W := fun _ ↦ 1)
    hu₀_meas.eNorm measurable_const
  simp only [mul_one] at hpol
  have hrhs_lt : ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ *
      (∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) ∂μHE[1]) < ⊤ := by
    calc
      ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ *
          (∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) ∂μHE[1])
        ≤ ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u₀ z‖ₑ * (↑B * μHE[1] ξ) :=
          setLIntegral_mono' Ω.isOpen.measurableSet fun z hz ↦ by
            gcongr
            exact (setLIntegral_mono' IsSmoothSourceCurve.measurableSet fun x hx ↦ by
              rw [← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (hB_le x hx z hz)).trans_eq (setLIntegral_const _ _)
      _ = (∫⁻ z, ‖u₀ z‖ₑ ∂domainMeasure Ω) * (↑B * μHE[1] ξ) :=
          lintegral_mul_const _ hu₀_meas.eNorm
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top ENNReal.coe_lt_top
            IsSmoothSourceCurve.measure_lt_top)
          have h1 := (hu1.ae_eq hu_ae).eLpNorm_lt_top
          rwa [eLpNorm_one_eq_lintegral_eNorm hu₀_meas.aestronglyMeasurable] at h1
  rw [← hpol] at hrhs_lt
  have hae_fin := ae_lt_top' (aemeasurable_lintegral_halfLine Ω ξ hu₀_meas.eNorm) hrhs_lt.ne
  filter_upwards [hae_fin, ae_rayMeasure_halfLine_null_of_domain_null hnull,
    self_mem_ae_restrict (measurableSet_rayDomain Ω ξ)] with p hp_lt hp_eq hpdom
  have hpdom' := mem_rayDomain_iff.mp hpdom
  have hθ : ‖(WithLp.ofLp p).2‖ = 1 := mem_sphere_zero_iff_norm.mp hpdom'.2.1
  have hL_meas := measurableSet_halfLine_inter Ω (WithLp.ofLp p).1 hθ
  have hu₀_int : IntegrableOn u₀
      (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n)))) μHE[1] :=
    ⟨hu₀_meas.aestronglyMeasurable, hp_lt⟩
  have hae_u₀ : u =ᵐ[(μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n))))] u₀ := by
    rw [EventuallyEq, ae_iff, Measure.restrict_apply' hL_meas]
    exact hp_eq
  exact Integrable.congr hu₀_int hae_u₀.symm

/-- Functions in $L^p(\Sigma)$ ($1 \le p \le \infty$) have integrable weighted backprojection
kernels along $\xi$ for $\mathcal{L}^n$-almost every $z \in \Omega$. -/
theorem integrable_source_of_memLp {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : RaySpace n → ℝ} (hw : MemLp w p (rayMeasure Ω ξ)) :
    ∀ᵐ z ∂domainMeasure Ω,
      Integrable (fun x ↦ w (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) * ‖z - x‖ ^ (1 - (n : ℤ)))
        ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ) := by
  have hw1 : MemLp w 1 (rayMeasure Ω ξ) := hw.mono_exponent Fact.out
  let w₀ : RaySpace n → ℝ := hw1.aestronglyMeasurable.mk w
  have hw₀_meas : Measurable w₀ := hw1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw_ae : w =ᵐ[rayMeasure Ω ξ] w₀ := hw1.aestronglyMeasurable.ae_eq_mk
  have hnull : rayMeasure Ω ξ {q | w q ≠ w₀ q} = 0 := ae_iff.mp hw_ae
  have hpol := lintegral_rayMeasure_halfLine_eq Ω ξ (U := fun _ ↦ 1) (W := fun q ↦ ‖w₀ q‖ₑ)
    measurable_const hw₀_meas.eNorm
  simp only [one_mul, setLIntegral_one] at hpol
  have hlhs_lt : ∫⁻ q, μHE[1] (halfLine (WithLp.ofLp q).1 (WithLp.ofLp q).2 ∩
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) * ‖w₀ q‖ₑ ∂rayMeasure Ω ξ < ⊤ := by
    calc
      ∫⁻ q, μHE[1] (halfLine (WithLp.ofLp q).1 (WithLp.ofLp q).2 ∩
          (Ω : Set (EuclideanSpace ℝ (Fin n)))) * ‖w₀ q‖ₑ ∂rayMeasure Ω ξ
        ≤ ∫⁻ q, ENNReal.ofReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
            ‖w₀ q‖ₑ ∂rayMeasure Ω ξ :=
          setLIntegral_mono' (measurableSet_rayDomain Ω ξ) fun q hqdom ↦ by
            gcongr
            exact euclideanHausdorffMeasure_halfLine_inter_le_diam hΩb _
              (mem_sphere_zero_iff_norm.mp (mem_rayDomain_iff.mp hqdom).2.1)
      _ = ENNReal.ofReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
            ∫⁻ q, ‖w₀ q‖ₑ ∂rayMeasure Ω ξ :=
          lintegral_const_mul _ hw₀_meas.eNorm
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
          have h1 := (hw1.ae_eq hw_ae).eLpNorm_lt_top
          rwa [eLpNorm_one_eq_lintegral_eNorm hw₀_meas.aestronglyMeasurable] at h1
  rw [hpol] at hlhs_lt
  have hm_out : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
        ‖w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))‖ₑ ∂μHE[1] :=
    Measurable.lintegral_prod_right'
      (ν := (μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ)
      (measurable_source_kernel hw₀_meas.eNorm)
  have hae_fin := ae_lt_top' hm_out.aemeasurable hlhs_lt.ne
  filter_upwards [hae_fin, ae_domain_source_null_of_rayMeasure_null hdisj hnull,
    self_mem_ae_restrict Ω.isOpen.measurableSet] with z hz_lt hz_eq hzΩ
  have hw₀_int : Integrable
      (fun x ↦ w₀ (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) * ‖z - x‖ ^ (1 - (n : ℤ)))
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ) := by
    refine ⟨?_, ?_⟩
    · have hd1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ z - x :=
        measurable_const.sub measurable_id
      have hn1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ‖z - x‖ :=
        continuous_norm.measurable.comp hd1
      exact ((hw₀_meas.comp ((WithLp.prod_continuous_toLp 2 _ _).measurable.comp
        (measurable_id.prodMk (hn1.inv.smul hd1)))).mul
          (hn1.pow_const (1 - (n : ℤ)))).aestronglyMeasurable
    · refine (setLIntegral_mono' IsSmoothSourceCurve.measurableSet fun x hxξ ↦ ?_).trans_lt hz_lt
      rw [eNorm_mul, mul_comm]; gcongr
      have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
        Set.disjoint_left.mp hdisj hxξ (subset_closure (h ▸ hzΩ)))
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (zpow_pos hzx_pos _)]
  refine hw₀_int.congr (ae_iff.mpr ?_)
  exact measure_mono_null (fun x hx ↦ fun h12 ↦ hx (congrArg (· * _) h12.symm)) hz_eq

/-- $L^q(\Omega) \to L^q(\Sigma)$ membership for `divXRayRaw` ($1 \le q \le \infty$). -/
theorem memLp_divXRayRaw {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u q (domainMeasure Ω)) :
    MemLp (divXRayRaw Ω u) q (rayMeasure Ω ξ) :=
  (memLp_divXRayRaw_aux hΩb (upper_bound_zpow_source hdisj).choose_spec.2 q hu).1

/-- $L^p(\Sigma) \to L^p(\Omega)$ membership for `divXRayDualRaw` ($1 \le p \le \infty$). -/
theorem memLp_divXRayDualRaw {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : RaySpace n → ℝ} (hw : MemLp w p (rayMeasure Ω ξ)) :
    MemLp (divXRayDualRaw ξ w) p (domainMeasure Ω) :=
  (memLp_divXRayDualRaw_aux hΩb hdisj (upper_bound_zpow_source hdisj).choose_spec.2 p hw).1

/-- **Bounded linear divergent X-ray transform**
$\mathscr{D} : L^q(\Omega) \to L^q(\Sigma)$ ($1 \le q \le \infty$). -/
def divXRay {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (domainMeasure Ω) →L[ℝ] Lp ℝ q (rayMeasure Ω ξ) :=
  LinearMap.mkContinuous
    { toFun u := (memLp_divXRayRaw hΩb hdisj q (Lp.memLp u)).toLp (divXRayRaw Ω u)
      map_add' u v := by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_divXRayRaw hΩb hdisj q (Lp.memLp (u + v))),
          Lp.coeFn_add
            ((memLp_divXRayRaw hΩb hdisj q (Lp.memLp u)).toLp (divXRayRaw Ω u))
            ((memLp_divXRayRaw hΩb hdisj q (Lp.memLp v)).toLp (divXRayRaw Ω v)),
          MemLp.coeFn_toLp (memLp_divXRayRaw hΩb hdisj q (Lp.memLp u)),
          MemLp.coeFn_toLp (memLp_divXRayRaw hΩb hdisj q (Lp.memLp v)),
          divXRayRaw_congr_ae (ξ := ξ) (Lp.coeFn_add u v),
          integrableOn_halfLine_of_memLp hΩb hdisj (Lp.memLp u),
          integrableOn_halfLine_of_memLp hΩb hdisj (Lp.memLp v)]
          with p hp_uv hp_sum hp_u hp_v hp_congr huint hvint
        rw [hp_uv, hp_sum, Pi.add_apply, hp_u, hp_v, hp_congr]
        exact integral_add huint hvint
      map_smul' c u := by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_divXRayRaw hΩb hdisj q (Lp.memLp (c • u))),
          Lp.coeFn_smul c ((memLp_divXRayRaw hΩb hdisj q (Lp.memLp u)).toLp (divXRayRaw Ω u)),
          MemLp.coeFn_toLp (memLp_divXRayRaw hΩb hdisj q (Lp.memLp u)),
          divXRayRaw_congr_ae (ξ := ξ) (Lp.coeFn_smul c u)]
          with p hp_cu hp_smul hp_u hp_congr
        rw [hp_cu, RingHom.id_apply, hp_smul, Pi.smul_apply, hp_u, hp_congr]
        exact integral_smul c _ }
    (divXRayBoundConst Ω ξ (upper_bound_zpow_source hdisj).choose q) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        Lp.norm_toLp _ (memLp_divXRayRaw hΩb hdisj q (Lp.memLp u)),
        Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top u))
        (memLp_divXRayRaw_aux hΩb (upper_bound_zpow_source hdisj).choose_spec.2 q
          (Lp.memLp u)).2

theorem coeFn_divXRay {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : Lp ℝ q (domainMeasure Ω)) :
    divXRay hΩb hdisj q u =ᵐ[rayMeasure Ω ξ] divXRayRaw Ω u :=
  MemLp.coeFn_toLp (memLp_divXRayRaw hΩb hdisj q (Lp.memLp u))

/-- **Bounded linear dual backprojection operator**
$\mathscr{D}^* : L^p(\Sigma) \to L^p(\Omega)$ ($1 \le p \le \infty$). -/
def divXRayDual {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (rayMeasure Ω ξ) →L[ℝ] Lp ℝ p (domainMeasure Ω) :=
  LinearMap.mkContinuous
    { toFun w := (memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp w)).toLp (divXRayDualRaw ξ w)
      map_add' w v := by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp (w + v))),
          Lp.coeFn_add
            ((memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp w)).toLp (divXRayDualRaw ξ w))
            ((memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp v)).toLp (divXRayDualRaw ξ v)),
          MemLp.coeFn_toLp (memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp w)),
          MemLp.coeFn_toLp (memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp v)),
          divXRayDualRaw_congr_ae hdisj (Lp.coeFn_add w v),
          integrable_source_of_memLp hΩb hdisj (Lp.memLp w),
          integrable_source_of_memLp hΩb hdisj (Lp.memLp v)]
          with z hz_wv hz_sum hz_w hz_v hz_congr hwint hvint
        rw [hz_wv, hz_sum, Pi.add_apply, hz_w, hz_v, hz_congr]
        simpa only [divXRayDualRaw, Pi.add_apply, add_mul] using integral_add hwint hvint
      map_smul' c w := by
        ext1
        filter_upwards [MemLp.coeFn_toLp (memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp (c • w))),
          Lp.coeFn_smul c
            ((memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp w)).toLp (divXRayDualRaw ξ w)),
          MemLp.coeFn_toLp (memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp w)),
          divXRayDualRaw_congr_ae hdisj (Lp.coeFn_smul c w)]
          with z hz_cw hz_smul hz_w hz_congr
        rw [hz_cw, RingHom.id_apply, hz_smul, Pi.smul_apply, hz_w, hz_congr]
        simpa only [divXRayDualRaw, Pi.smul_apply, smul_eq_mul, mul_assoc] using
          integral_const_mul c _ }
    (divXRayDualBoundConst Ω ξ (upper_bound_zpow_source hdisj).choose p) fun w ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        Lp.norm_toLp _ (memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp w)),
        Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top w))
        (memLp_divXRayDualRaw_aux hΩb hdisj (upper_bound_zpow_source hdisj).choose_spec.2 p
          (Lp.memLp w)).2

theorem coeFn_divXRayDual {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : Lp ℝ p (rayMeasure Ω ξ)) :
    divXRayDual hΩb hdisj p w =ᵐ[domainMeasure Ω] divXRayDualRaw ξ w :=
  MemLp.coeFn_toLp (memLp_divXRayDualRaw hΩb hdisj p (Lp.memLp w))

/-- **Positivity preservation of $\mathscr{D}$**: if $u \ge 0$ a.e. on $\Omega$, then
$\mathscr{D} u \ge 0$ a.e. on $\Sigma$. -/
theorem divXRay_nonneg {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : Lp ℝ q (domainMeasure Ω))
    (hu : ∀ᵐ z ∂domainMeasure Ω, 0 ≤ u z) :
    ∀ᵐ p ∂rayMeasure Ω ξ, 0 ≤ divXRay hΩb hdisj q u p := by
  have hnull : domainMeasure Ω {z | ¬ 0 ≤ u z} = 0 := ae_iff.mp hu
  filter_upwards [coeFn_divXRay hΩb hdisj q u,
    ae_rayMeasure_halfLine_null_of_domain_null hnull,
    self_mem_ae_restrict (measurableSet_rayDomain Ω ξ)] with p hp_coe hp0 hpdom
  rw [hp_coe, divXRayRaw_def]
  have hpdom' := mem_rayDomain_iff.mp hpdom
  have hL_meas := measurableSet_halfLine_inter Ω (WithLp.ofLp p).1
    (mem_sphere_zero_iff_norm.mp hpdom'.2.1)
  refine integral_nonneg_of_ae (ae_iff.mpr ?_)
  rw [Measure.restrict_apply' hL_meas]
  exact hp0

/-- **Positivity preservation of $\mathscr{D}^*$**: if $w \ge 0$ a.e. on $\Sigma$, then
$\mathscr{D}^* w \ge 0$ a.e. on $\Omega$. -/
theorem divXRayDual_nonneg {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : Lp ℝ p (rayMeasure Ω ξ))
    (hw : ∀ᵐ q ∂rayMeasure Ω ξ, 0 ≤ w q) :
    ∀ᵐ z ∂domainMeasure Ω, 0 ≤ divXRayDual hΩb hdisj p w z := by
  have hnull : rayMeasure Ω ξ {q | ¬ 0 ≤ w q} = 0 := ae_iff.mp hw
  filter_upwards [coeFn_divXRayDual hΩb hdisj p w,
    ae_domain_source_null_of_rayMeasure_null hdisj hnull,
    self_mem_ae_restrict Ω.isOpen.measurableSet] with z hz_coe hz0 hzΩ
  rw [hz_coe]
  refine integral_nonneg_of_ae ?_
  have hae_x : ∀ᵐ x ∂((μHE[1] : Measure (EuclideanSpace ℝ (Fin n))).restrict ξ),
      0 ≤ w (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) := ae_iff.mpr hz0
  filter_upwards [hae_x, self_mem_ae_restrict IsSmoothSourceCurve.measurableSet] with x hwx hxξ
  have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    Set.disjoint_left.mp hdisj hxξ (subset_closure (h ▸ hzΩ)))
  exact mul_nonneg hwx (zpow_nonneg hzx_pos.le _)

/-- **$L^\infty$ operator norm bound**:
$\|\mathscr{D}\|_{L^\infty(\Omega) \to L^\infty(\Sigma)} \le \mathrm{diam}(\Omega)$. -/
theorem norm_divXRay_top_le_diam {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖divXRay hΩb hdisj (∞ : ℝ≥0∞)‖ ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  refine ContinuousLinearMap.opNorm_le_bound _ Metric.diam_nonneg fun u ↦ ?_
  have hbd := (memLp_divXRayRaw_aux hΩb (upper_bound_zpow_source hdisj).choose_spec.2
    (∞ : ℝ≥0∞) (Lp.memLp u)).2
  simp only [divXRayBoundConst, ↓reduceIte] at hbd
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_divXRay hΩb hdisj (∞ : ℝ≥0∞) u)]
  calc
    (eLpNorm (divXRayRaw Ω u) (∞ : ℝ≥0∞) (rayMeasure Ω ξ)).toReal
      ≤ (↑(Real.toNNReal (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))))) *
          eLpNorm u (∞ : ℝ≥0∞) (domainMeasure Ω)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top u)) hbd
    _ = Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin n))) *
          (eLpNorm u (∞ : ℝ≥0∞) (domainMeasure Ω)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ Metric.diam_nonneg]

/-- Constant unit function $1_\Omega \in L^q(\Omega)$ on a bounded open domain $\Omega$. -/
def domainConstOne {n : ℕ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (q : ℝ≥0∞) :
    Lp ℝ q (domainMeasure Ω) :=
  have := isFiniteMeasure_domainMeasure hΩb
  (MeasureTheory.memLp_const (μ := domainMeasure Ω) (p := q) (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

/-- **Constant functions are not in $\ker(\mathscr{D})$**: for nonempty bounded open $\Omega$
with $\xi \cap \overline{\Omega} = \emptyset$, $\mathscr{D} 1 \neq 0$ in $L^q(\Sigma)$. -/
theorem divXRay_const_one_ne_zero {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (q : ℝ≥0∞) [hq_fact : Fact (1 ≤ q)] :
    divXRay hΩb hdisj q (domainConstOne hΩb q) ≠ 0 := by
  have := isFiniteMeasure_domainMeasure hΩb
  intro h0
  have hc1_ae : (domainConstOne hΩb q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω]
      fun _ ↦ (1 : ℝ) :=
    MemLp.coeFn_toLp (MeasureTheory.memLp_const (μ := domainMeasure Ω) (p := q) (1 : ℝ))
  have hD0 : divXRayRaw Ω (fun _ ↦ (1 : ℝ)) =ᵐ[rayMeasure Ω ξ] 0 :=
    (divXRayRaw_congr_ae (ξ := ξ) hc1_ae).symm.trans
      ((coeFn_divXRay hΩb hdisj q (domainConstOne hΩb q)).symm.trans
        (h0 ▸ Lp.coeFn_zero ℝ q (rayMeasure Ω ξ)))
  have hae_pos : ∀ᵐ p ∂rayMeasure Ω ξ, divXRayRaw Ω (fun _ ↦ (1 : ℝ)) p ≠ 0 := by
    filter_upwards [self_mem_ae_restrict (measurableSet_rayDomain Ω ξ)] with p hpdom
    have hpdom' := mem_rayDomain_iff.mp hpdom
    rw [divXRayRaw_def, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hlt : μHE[1] (halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
        (Ω : Set (EuclideanSpace ℝ (Fin n)))) < ⊤ :=
      (euclideanHausdorffMeasure_halfLine_inter_le_diam hΩb _
        (mem_sphere_zero_iff_norm.mp hpdom'.2.1)).trans_lt ENNReal.ofReal_lt_top
    exact (ENNReal.toReal_pos hpdom'.2.2.ne' hlt.ne).ne'
  have hfalse : ∀ᵐ _ ∂rayMeasure Ω ξ, False := by
    filter_upwards [hD0, hae_pos] with p hp1 hp2
    exact hp2 hp1
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true] at hfalse
  exact (rayMeasure_univ_pos hΩ hdisj).ne' hfalse

private lemma bochner_pairing_nonneg {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {w : RaySpace n → ℝ}
    (hu_meas : Measurable u) (hw_meas : Measurable w)
    (hu_nn : ∀ z, 0 ≤ u z) (hw_nn : ∀ p, 0 ≤ w p)
    (hu1 : MemLp u 1 (domainMeasure Ω)) (hw1 : MemLp w 1 (rayMeasure Ω ξ))
    (huw_int : Integrable (fun p ↦ divXRayRaw Ω u p * w p) (rayMeasure Ω ξ))
    (hwu_int : Integrable (fun z ↦ u z * divXRayDualRaw ξ w z) (domainMeasure Ω)) :
    ∫ p, divXRayRaw Ω u p * w p ∂rayMeasure Ω ξ =
      ∫ z, u z * divXRayDualRaw ξ w z ∂domainMeasure Ω := by
  have h1 : ∀ᵐ p ∂rayMeasure Ω ξ, 0 ≤ divXRayRaw Ω u p * w p :=
    Eventually.of_forall fun p ↦ mul_nonneg (integral_nonneg hu_nn) (hw_nn p)
  have h2 : ∀ᵐ z ∂domainMeasure Ω, 0 ≤ u z * divXRayDualRaw ξ w z :=
    Eventually.of_forall fun z ↦ mul_nonneg (hu_nn z)
      (integral_nonneg fun x ↦ mul_nonneg (hw_nn _) (zpow_nonneg (norm_nonneg _) _))
  rw [integral_eq_lintegral_of_nonneg_ae h1 huw_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae h2 hwu_int.aestronglyMeasurable]
  congr 1
  have hlhs_eq :
      ∫⁻ p, ENNReal.ofReal (divXRayRaw Ω u p * w p) ∂rayMeasure Ω ξ =
        ∫⁻ p, (∫⁻ z in halfLine (WithLp.ofLp p).1 (WithLp.ofLp p).2 ∩
            (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ENNReal.ofReal (u z) ∂μHE[1]) * ENNReal.ofReal (w p) ∂rayMeasure Ω ξ := by
    refine lintegral_congr_ae ?_
    filter_upwards [integrableOn_halfLine_of_memLp hΩb hdisj hu1] with p hp_int
    have hDu_nn : 0 ≤ divXRayRaw Ω u p := integral_nonneg hu_nn
    rw [ENNReal.ofReal_mul hDu_nn, divXRayRaw_def,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu_nn)
        hu_meas.aestronglyMeasurable]
    congr 1
    refine ENNReal.ofReal_toReal ?_
    have hlt := hp_int.2
    rw [← lintegral_congr (fun z ↦ Real.eNorm_eq_ofReal (hu_nn z))]
    exact hlt.ne
  have hrhs_eq :
      ∫⁻ z, ENNReal.ofReal (u z * divXRayDualRaw ξ w z) ∂domainMeasure Ω =
        ∫⁻ z in (Ω : Set (EuclideanSpace ℝ (Fin n))), ENNReal.ofReal (u z) *
          (∫⁻ x in ξ, ENNReal.ofReal (‖z - x‖ ^ (1 - (n : ℤ))) *
            ENNReal.ofReal (w (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x)))) ∂μHE[1]) := by
    refine lintegral_congr_ae ?_
    filter_upwards [integrable_source_of_memLp hΩb hdisj hw1] with z hz_int
    rw [ENNReal.ofReal_mul (hu_nn z)]
    congr 1
    rw [divXRayDualRaw_def, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (hw_nn _) (zpow_nonneg (norm_nonneg _) _))
      hz_int.aestronglyMeasurable]
    have hne : ∫⁻ x in ξ, ENNReal.ofReal
        (w (WithLp.toLp 2 (x, ‖z - x‖⁻¹ • (z - x))) * ‖z - x‖ ^ (1 - (n : ℤ))) ∂μHE[1] ≠ ⊤ := by
      have hlt := hz_int.2
      rw [← lintegral_congr fun x ↦
        Real.eNorm_eq_ofReal (mul_nonneg (hw_nn _) (zpow_nonneg (norm_nonneg _) _))]
      exact hlt.ne
    rw [ENNReal.ofReal_toReal hne]
    refine setLIntegral_congr_fun IsSmoothSourceCurve.measurableSet fun x _ ↦ ?_
    rw [ENNReal.ofReal_mul (hw_nn _), mul_comm]
  rw [hlhs_eq, hrhs_eq]
  exact lintegral_rayMeasure_halfLine_eq Ω ξ hu_meas.ennreal_ofReal hw_meas.ennreal_ofReal

/-- **Duality pairing between $\mathscr{D}$ and $\mathscr{D}^*$**:
for $1 \le q \le \infty$ and Hölder conjugates $q, p$ ($1/q + 1/p = 1$),
$\int_\Sigma (\mathscr{D} u) w\,\mathrm{d}\mathcal{H}^n =
  \int_\Omega u (\mathscr{D}^* w)\,\mathrm{d}z$
for all $u \in L^q(\Omega)$ and $w \in L^p(\Sigma)$. -/
theorem divXRay_dual_pairing {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {q p : ℝ≥0∞} [hq_fact : Fact (1 ≤ q)] [hp_fact : Fact (1 ≤ p)]
    [hqp : q.HolderConjugate p]
    (u : Lp ℝ q (domainMeasure Ω)) (w : Lp ℝ p (rayMeasure Ω ξ)) :
    ∫ ray, divXRay hΩb hdisj q u ray * w ray ∂rayMeasure Ω ξ =
      ∫ z, u z * divXRayDual hΩb hdisj p w z ∂domainMeasure Ω := by
  have : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_domainMeasure hΩb
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := (Lp.aestronglyMeasurable u).mk u
  let w₀ : RaySpace n → ℝ := (Lp.aestronglyMeasurable w).mk w
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hw₀_meas : Measurable w₀ := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
  have hu_ae : (u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure Ω] u₀ :=
    (Lp.aestronglyMeasurable u).ae_eq_mk
  have hw_ae : (w : RaySpace n → ℝ) =ᵐ[rayMeasure Ω ξ] w₀ :=
    (Lp.aestronglyMeasurable w).ae_eq_mk
  have hu₀_mem : MemLp u₀ q (domainMeasure Ω) := (Lp.memLp u).ae_eq hu_ae
  have hw₀_mem : MemLp w₀ p (rayMeasure Ω ξ) := (Lp.memLp w).ae_eq hw_ae
  let uPos : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ max (u₀ z) 0
  let uNeg : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ max (-u₀ z) 0
  let wPos : RaySpace n → ℝ := fun q ↦ max (w₀ q) 0
  let wNeg : RaySpace n → ℝ := fun q ↦ max (-w₀ q) 0
  have huPos_meas : Measurable uPos := hu₀_meas.max measurable_const
  have huNeg_meas : Measurable uNeg := hu₀_meas.neg.max measurable_const
  have hwPos_meas : Measurable wPos := hw₀_meas.max measurable_const
  have hwNeg_meas : Measurable wNeg := hw₀_meas.neg.max measurable_const
  have huPos_mem : MemLp uPos q (domainMeasure Ω) :=
    hu₀_mem.of_le_mul (c := 1) huPos_meas.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have huNeg_mem : MemLp uNeg q (domainMeasure Ω) :=
    hu₀_mem.of_le_mul (c := 1) huNeg_meas.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have hwPos_mem : MemLp wPos p (rayMeasure Ω ξ) :=
    hw₀_mem.of_le_mul (c := 1) hwPos_meas.aestronglyMeasurable (Eventually.of_forall fun r ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hwNeg_mem : MemLp wNeg p (rayMeasure Ω ξ) :=
    hw₀_mem.of_le_mul (c := 1) hwNeg_meas.aestronglyMeasurable (Eventually.of_forall fun r ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
  have hu₀_eq : ∀ z, u₀ z = uPos z - uNeg z := fun z ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  have hw₀_eq : ∀ r, w₀ r = wPos r - wNeg r := fun r ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  have int_pair (u' : EuclideanSpace ℝ (Fin n) → ℝ) (w' : RaySpace n → ℝ)
      (hu' : MemLp u' q (domainMeasure Ω)) (hw' : MemLp w' p (rayMeasure Ω ξ)) :
      Integrable (fun r ↦ divXRayRaw Ω u' r * w' r) (rayMeasure Ω ξ) ∧
        Integrable (fun z ↦ u' z * divXRayDualRaw ξ w' z) (domainMeasure Ω) := by
    have hDu' : MemLp (divXRayRaw Ω u') q (rayMeasure Ω ξ) := memLp_divXRayRaw hΩb hdisj q hu'
    have hDw' : MemLp (divXRayDualRaw ξ w') p (domainMeasure Ω) :=
      memLp_divXRayDualRaw hΩb hdisj p hw'
    exact ⟨memLp_one_iff_integrable.mp (hDu'.mul hw'),
      memLp_one_iff_integrable.mp (hu'.mul hDw')⟩
  have hpp := int_pair uPos wPos huPos_mem hwPos_mem
  have hpn := int_pair uPos wNeg huPos_mem hwNeg_mem
  have hnp := int_pair uNeg wPos huNeg_mem hwPos_mem
  have hnn := int_pair uNeg wNeg huNeg_mem hwNeg_mem
  have pair_pp := bochner_pairing_nonneg hΩb hdisj huPos_meas hwPos_meas
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
    (huPos_mem.mono_exponent hq_fact.out) (hwPos_mem.mono_exponent hp_fact.out) hpp.1 hpp.2
  have pair_pn := bochner_pairing_nonneg hΩb hdisj huPos_meas hwNeg_meas
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
    (huPos_mem.mono_exponent hq_fact.out) (hwNeg_mem.mono_exponent hp_fact.out) hpn.1 hpn.2
  have pair_np := bochner_pairing_nonneg hΩb hdisj huNeg_meas hwPos_meas
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
    (huNeg_mem.mono_exponent hq_fact.out) (hwPos_mem.mono_exponent hp_fact.out) hnp.1 hnp.2
  have pair_nn := bochner_pairing_nonneg hΩb hdisj huNeg_meas hwNeg_meas
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
    (huNeg_mem.mono_exponent hq_fact.out) (hwNeg_mem.mono_exponent hp_fact.out) hnn.1 hnn.2
  have hlhs_congr :
      ∫ ray, divXRay hΩb hdisj q u ray * w ray ∂rayMeasure Ω ξ =
        ∫ ray, divXRayRaw Ω u₀ ray * w₀ ray ∂rayMeasure Ω ξ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_divXRay hΩb hdisj q u, divXRayRaw_congr_ae (ξ := ξ) hu_ae, hw_ae]
      with r h1 h2 h3
    rw [h1, h2, h3]
  have hrhs_congr :
      ∫ z, u z * divXRayDual hΩb hdisj p w z ∂domainMeasure Ω =
        ∫ z, u₀ z * divXRayDualRaw ξ w₀ z ∂domainMeasure Ω := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_divXRayDual hΩb hdisj p w, divXRayDualRaw_congr_ae hdisj hw_ae, hu_ae]
      with z h1 h2 h3
    rw [h1, h2, h3]
  have hDu₀_split : divXRayRaw Ω u₀ =ᵐ[rayMeasure Ω ξ]
      fun r ↦ divXRayRaw Ω uPos r - divXRayRaw Ω uNeg r := by
    filter_upwards [integrableOn_halfLine_of_memLp hΩb hdisj (huPos_mem.mono_exponent hq_fact.out),
      integrableOn_halfLine_of_memLp hΩb hdisj (huNeg_mem.mono_exponent hq_fact.out)]
      with r hp_int hn_int
    simpa only [divXRayRaw_def, hu₀_eq] using integral_sub hp_int hn_int
  have hDw₀_split : divXRayDualRaw ξ w₀ =ᵐ[domainMeasure Ω]
      fun z ↦ divXRayDualRaw ξ wPos z - divXRayDualRaw ξ wNeg z := by
    filter_upwards [integrable_source_of_memLp hΩb hdisj (hwPos_mem.mono_exponent hp_fact.out),
      integrable_source_of_memLp hΩb hdisj (hwNeg_mem.mono_exponent hp_fact.out)]
      with z hp_int hn_int
    simpa only [divXRayDualRaw_def, hw₀_eq, sub_mul] using integral_sub hp_int hn_int
  rw [hlhs_congr, hrhs_congr]
  have hlhs_expand :
      ∫ r, divXRayRaw Ω u₀ r * w₀ r ∂rayMeasure Ω ξ =
        (∫ r, divXRayRaw Ω uPos r * wPos r ∂rayMeasure Ω ξ -
          ∫ r, divXRayRaw Ω uPos r * wNeg r ∂rayMeasure Ω ξ) -
        (∫ r, divXRayRaw Ω uNeg r * wPos r ∂rayMeasure Ω ξ -
          ∫ r, divXRayRaw Ω uNeg r * wNeg r ∂rayMeasure Ω ξ) := by
    calc
      ∫ r, divXRayRaw Ω u₀ r * w₀ r ∂rayMeasure Ω ξ
        = ∫ r, ((divXRayRaw Ω uPos r * wPos r - divXRayRaw Ω uPos r * wNeg r) -
            (divXRayRaw Ω uNeg r * wPos r - divXRayRaw Ω uNeg r * wNeg r)) ∂rayMeasure Ω ξ :=
          integral_congr_ae (hDu₀_split.mono fun r hr ↦ by dsimp only; rw [hr, hw₀_eq]; ring)
      _ = ∫ r, (divXRayRaw Ω uPos r * wPos r - divXRayRaw Ω uPos r * wNeg r) ∂rayMeasure Ω ξ -
            ∫ r, (divXRayRaw Ω uNeg r * wPos r - divXRayRaw Ω uNeg r * wNeg r) ∂rayMeasure Ω ξ :=
          integral_sub (hpp.1.sub hpn.1) (hnp.1.sub hnn.1)
      _ = (∫ r, divXRayRaw Ω uPos r * wPos r ∂rayMeasure Ω ξ -
            ∫ r, divXRayRaw Ω uPos r * wNeg r ∂rayMeasure Ω ξ) -
          (∫ r, divXRayRaw Ω uNeg r * wPos r ∂rayMeasure Ω ξ -
            ∫ r, divXRayRaw Ω uNeg r * wNeg r ∂rayMeasure Ω ξ) := by
          rw [integral_sub hpp.1 hpn.1, integral_sub hnp.1 hnn.1]
  have hrhs_expand :
      ∫ z, u₀ z * divXRayDualRaw ξ w₀ z ∂domainMeasure Ω =
        (∫ z, uPos z * divXRayDualRaw ξ wPos z ∂domainMeasure Ω -
          ∫ z, uPos z * divXRayDualRaw ξ wNeg z ∂domainMeasure Ω) -
        (∫ z, uNeg z * divXRayDualRaw ξ wPos z ∂domainMeasure Ω -
          ∫ z, uNeg z * divXRayDualRaw ξ wNeg z ∂domainMeasure Ω) := by
    calc
      ∫ z, u₀ z * divXRayDualRaw ξ w₀ z ∂domainMeasure Ω
        = ∫ z, ((uPos z * divXRayDualRaw ξ wPos z - uPos z * divXRayDualRaw ξ wNeg z) -
            (uNeg z * divXRayDualRaw ξ wPos z - uNeg z * divXRayDualRaw ξ wNeg z))
            ∂domainMeasure Ω :=
          integral_congr_ae (hDw₀_split.mono fun z hz ↦ by dsimp only; rw [hz, hu₀_eq]; ring)
      _ = ∫ z, (uPos z * divXRayDualRaw ξ wPos z - uPos z * divXRayDualRaw ξ wNeg z)
              ∂domainMeasure Ω -
            ∫ z, (uNeg z * divXRayDualRaw ξ wPos z - uNeg z * divXRayDualRaw ξ wNeg z)
              ∂domainMeasure Ω :=
          integral_sub (hpp.2.sub hpn.2) (hnp.2.sub hnn.2)
      _ = (∫ z, uPos z * divXRayDualRaw ξ wPos z ∂domainMeasure Ω -
            ∫ z, uPos z * divXRayDualRaw ξ wNeg z ∂domainMeasure Ω) -
          (∫ z, uNeg z * divXRayDualRaw ξ wPos z ∂domainMeasure Ω -
            ∫ z, uNeg z * divXRayDualRaw ξ wNeg z ∂domainMeasure Ω) := by
          rw [integral_sub hpp.2 hpn.2, integral_sub hnp.2 hnn.2]
  rw [hlhs_expand, hrhs_expand, pair_pp, pair_pn, pair_np, pair_nn]

/-- $L^2$ Hilbert-space adjointness $\langle u, \mathscr{D}^* w \rangle_{L^2(\Omega)} =
\langle \mathscr{D} u, w \rangle_{L^2(\Sigma)}$. -/
theorem inner_divXRayDual_eq_inner_divXRay {n : ℕ} [Fact (2 ≤ n)]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {ξ : Set (EuclideanSpace ℝ (Fin n))} [IsSmoothSourceCurve ξ]
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint ξ (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (u : Lp ℝ 2 (domainMeasure Ω)) (w : Lp ℝ 2 (rayMeasure Ω ξ)) :
    inner ℝ u (divXRayDual hΩb hdisj 2 w) = inner ℝ (divXRay hΩb hdisj 2 u) w := by
  have : ENNReal.HolderConjugate 2 2 := inferInstance
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using
    (divXRay_dual_pairing hΩb hdisj u w).symm

end Papers.arxiv_2206_02908
