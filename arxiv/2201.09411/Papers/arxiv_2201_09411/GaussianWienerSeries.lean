module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HilbertGaussian
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Independence.InfinitePi

/-!
# Independent Brownian Modes and Orthogonal Hilbert-Space $L^2$ Wiener Series

This module constructs the stochastic building blocks underlying Stochastic Asymptotical
Regularization (SAR) in Ye Zhang and Chuchu Chen, *Stochastic asymptotical regularization for
linear inverse problems* (`arXiv:2201.09411v1`):

1. **Countable independent Brownian families (`IsIndepBrownianFamily`)**: families
   `β : ℕ → ℝ≥0 → Ω → ℝ` of standard real Brownian motions on a probability space `(Ω, P)` with
   mutually independent coordinate sample-path maps, concrete realization on the countable Wiener
   product `Measure.infinitePi (fun _ : ℕ ↦ stdWienerInfinitePi)`, cross-mode independence of
   increments, and mutual independence and `L²(P)` orthogonality of Paley–Wiener–Zygmund
   deterministic Wiener integrals `IsPreBrownianReal.wienerIntegralL2`.
2. **Scalar Gaussian Wiener shifts**: exact `gaussianReal` distribution, expectation, variance,
   and weak zero-variance limit for affine shifts `ω ↦ μ₀ + wienerIntegralL2 T g ω`.
3. **Orthogonal Hilbert-space `L²` Wiener series (`hilbertWienerSeriesL2`)**: unconditional `L²`
   series `∑' j, (wienerIntegralL2 T (g j) ω) • e j` in `Lp X 2 P` along an orthonormal sequence
   `e : ℕ → X` when `Summable (fun j ↦ ‖g j‖ ^ 2)`, together with exact mean-square norm,
   zero Bochner expectation, coordinatewise Wiener-integral projections, Hilbert-space Gaussian
   law (`HasGaussianLaw`), Riesz centered covariance operator expansion, bias–variance identity,
   linearity and difference isometry in `g`, and bounded linear operator pushforwards.

## Main declarations

* `Papers.arxiv_2201_09411.IsIndepBrownianFamily`,
  `Papers.arxiv_2201_09411.isIndepBrownianFamily_infinitePi_gluedWienerProcess`,
  `Papers.arxiv_2201_09411.exists_isIndepBrownianFamily`,
  `Papers.arxiv_2201_09411.not_isIndepBrownianFamily_const`,
  `Papers.arxiv_2201_09411.IsIndepBrownianFamily.iIndepFun_wienerIntegralL2`,
  `Papers.arxiv_2201_09411.IsIndepBrownianFamily.inner_wienerIntegralL2_eq_zero_of_ne`.
* `Papers.arxiv_2201_09411.hasLaw_const_add_wienerIntegralL2`,
  `Papers.arxiv_2201_09411.hasGaussianLaw_const_add_wienerIntegralL2`,
  `Papers.arxiv_2201_09411.integral_const_add_wienerIntegralL2`,
  `Papers.arxiv_2201_09411.variance_const_add_wienerIntegralL2`,
  `Papers.arxiv_2201_09411.tendsto_law_const_add_wienerIntegralL2`.
* `Papers.arxiv_2201_09411.hilbertWienerTermL2`,
  `Papers.arxiv_2201_09411.hilbertWienerSeriesL2`,
  `Papers.arxiv_2201_09411.norm_hilbertWienerSeriesL2_sq`,
  `Papers.arxiv_2201_09411.integral_norm_hilbertWienerSeriesL2_sq`,
  `Papers.arxiv_2201_09411.integral_hilbertWienerSeriesL2_eq_zero`,
  `Papers.arxiv_2201_09411.inner_hilbertWienerSeriesL2_ae`,
  `Papers.arxiv_2201_09411.integral_norm_const_add_sub_sq`,
  `Papers.arxiv_2201_09411.hilbertWienerSeriesL2_add`,
  `Papers.arxiv_2201_09411.hilbertWienerSeriesL2_sub`,
  `Papers.arxiv_2201_09411.norm_hilbertWienerSeriesL2_sub_sq`,
  `Papers.arxiv_2201_09411.integral_norm_clm_const_add_sub_sq`,
  `Papers.arxiv_2201_09411.hasGaussianLaw_hilbertWienerSeriesL2`,
  `Papers.arxiv_2201_09411.hasGaussianLaw_const_add_hilbertWienerSeriesL2`,
  `Papers.arxiv_2201_09411.inner_centeredCovarianceOperator_const_add_hilbertWienerSeriesL2`.

## Source correspondence

* `ChenZhang.tex` (`arXiv:2201.09411v1`):
  * Eq. (6) (Section 1, line 120): `IsIndepBrownianFamily`,
    `isIndepBrownianFamily_infinitePi_gluedWienerProcess`, `exists_isIndepBrownianFamily`,
    `IsIndepBrownianFamily.iIndepFun_wienerIntegralL2`.
  * Proposition 1, Eqs. (7), (8), (9) (Section 2.1, lines 145–182): `hilbertWienerSeriesL2`,
    `norm_hilbertWienerSeriesL2_sq`, `integral_hilbertWienerSeriesL2_eq_zero`,
    `hasGaussianLaw_const_add_hilbertWienerSeriesL2`,
    `integral_id_map_const_add_hilbertWienerSeriesL2`,
    `inner_centeredCovarianceOperator_const_add_hilbertWienerSeriesL2`.
  * Proposition 3, Eqs. (17)–(18) (Section 2.2, lines 289–307): `inner_hilbertWienerSeriesL2_ae`,
    `hasLaw_const_add_wienerIntegralL2`, `integral_const_add_wienerIntegralL2`,
    `variance_const_add_wienerIntegralL2`, `tendsto_law_const_add_wienerIntegralL2`.
  * Eq. (22) (Section 2.2), Eq. (32) (Section 2.3), and Proposition 5 (Section 3):
    `integral_norm_const_add_sub_sq`, `integral_norm_clm_const_add_sub_sq`,
    `hilbertWienerSeriesL2_add`, `hilbertWienerSeriesL2_sub`, `norm_hilbertWienerSeriesL2_sub_sq`.

## Formalization Notes

None at the abstract Wiener-series level; in `tendsto_law_const_add_wienerIntegralL2` the
zero-variance Gaussian limit is stated directly under vanishing `L²` integrand norm `‖g t‖ → 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_09411

open Complex Filter InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### Step-integrand approximation of deterministic Wiener integrals -/

section StepApproximation

private lemma smul_indicatorConstLp_one (T : ℝ≥0) {s : Set ℝ≥0} (hs : MeasurableSet s) (c : ℝ) :
    c • indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) (1 : ℝ) =
      indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) c := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul c (indicatorConstLp (μ := timeMeasure T) 2 hs (measure_ne_top _ _) (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := hs)
      (hμs := measure_ne_top _ _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2) (hs := hs)
      (hμs := measure_ne_top _ _) (c := c)] with x hx1 hx2 hx3
  rw [hx1, hx3]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hx2]
  by_cases hxs : x ∈ s <;> simp [hxs]

private def stepToTimeLp (T : ℝ≥0) :
    ((ℝ≥0 × ℝ≥0) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (timeMeasure T) :=
  Finsupp.linearCombination ℝ fun p : ℝ≥0 × ℝ≥0 ↦
    indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (measure_ne_top _ _) 1

private lemma denseRange_stepToTimeLp (T : ℝ≥0) : DenseRange (stepToTimeLp T) := by
  let S : Set (Set ℝ≥0) := insert {0} {s | ∃ a b : ℝ≥0, s = Ioc a b}
  have hgen : NNReal.measurableSpace = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ≥0), borel_eq_generateFrom_Ioc_le ℝ≥0]
      refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨a, b, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨a, b, rfl⟩)
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s (rfl | ⟨a, b, rfl⟩)
      · exact measurableSet_singleton 0
      · exact measurableSet_Ioc
  have hpi : IsPiSystem S := by
    rintro u (rfl | ⟨a, b, rfl⟩) v (rfl | ⟨c, d, rfl⟩) hne
    · exact Or.inl (inter_self {0})
    · obtain ⟨x, hx0, hx⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · obtain ⟨x, hx, hx0⟩ := hne
      simp [mem_singleton_iff.mp hx0] at hx
    · exact Or.inr ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n ↦ match n with | 0 => {0} | m + 1 => Ioc 0 (m + 1), ?_, ?_⟩
    · rintro (_ | m)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, m + 1, rfl⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      · obtain ⟨m, hm⟩ := exists_nat_ge x
        exact ⟨m + 1, pos_iff_ne_zero.mpr hx, hm.trans (by exact_mod_cast Nat.le_succ m)⟩
  have hfin : ∀ s ∈ S, timeMeasure T s ≠ ∞ := fun s _ ↦ measure_ne_top _ _
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  have hspan_top :
      (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
          (measure_ne_top _ _) 1}).topologicalClosure = ⊤ := by
    apply top_unique
    rw [← hd]
    apply Submodule.topologicalClosure_mono
    refine Submodule.span_le.mpr ?_
    rintro g ⟨s, hs, rfl⟩
    rcases hs with rfl | ⟨a, b, rfl⟩
    · have hz : indicatorConstLp (μ := timeMeasure T) 2 (s := {0})
          (measurableSet_singleton 0) (hfin {0} (Or.inl rfl)) (1 : ℝ) = 0 := by
        apply norm_eq_zero.mp
        simp [norm_indicatorConstLp, measureReal_def]
      rw [hz]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨a, b, rfl⟩
  change Dense (Set.range (stepToTimeLp T))
  have hset : Set.range (fun p : ℝ≥0 × ℝ≥0 ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) (1 : ℝ)) =
      {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1} := by
    ext g
    exact ⟨fun ⟨⟨a, b⟩, hg⟩ ↦ ⟨a, b, hg.symm⟩, fun ⟨a, b, hg⟩ ↦ ⟨(a, b), hg.symm⟩⟩
  have hrange : Set.range (stepToTimeLp T) =
      (Submodule.span ℝ {g : Lp ℝ 2 (timeMeasure T) | ∃ a b : ℝ≥0,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
          (measure_ne_top _ _) 1} : Set (Lp ℝ 2 (timeMeasure T))) := by
    rw [← LinearMap.coe_range, stepToTimeLp, Finsupp.range_linearCombination, hset]
  rw [hrange, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hspan_top,
    Submodule.top_coe]

private def evalStepPath (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) (w : ℝ≥0 → ℝ) : ℝ :=
  v.sum fun p c ↦ if p.1 ≤ p.2 then c * (w (min p.2 T) - w (min p.1 T)) else 0

private lemma measurable_evalStepPath (T : ℝ≥0) (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    Measurable (evalStepPath T v) := by
  unfold evalStepPath Finsupp.sum
  refine Finset.measurable_sum v.support fun p _ ↦ ?_
  by_cases hp : p.1 ≤ p.2
  · simp only [hp, ↓reduceIte]
    exact measurable_const.mul
      ((measurable_pi_apply (min p.2 T)).sub (measurable_pi_apply (min p.1 T)))
  · simp only [hp, ↓reduceIte]
    exact measurable_const

private lemma coeFn_wienerIntegralL2_stepToTimeLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (T : ℝ≥0)
    (v : (ℝ≥0 × ℝ≥0) →₀ ℝ) :
    ⇑(hB.wienerIntegralL2 T (stepToTimeLp T v)) =ᵐ[P]
      fun ω ↦ evalStepPath T v (fun t ↦ B t ω) := by
  have hstep : stepToTimeLp T v =
      ∑ p ∈ v.support, indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (measure_ne_top _ _) (v p) := by
    rw [stepToTimeLp, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun p _ ↦ smul_indicatorConstLp_one T measurableSet_Ioc (v p)
  rw [hstep, map_sum]
  have hcoe_sum := Lp.coeFn_finsetSum v.support fun p ↦
    hB.wienerIntegralL2 T (indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (measure_ne_top _ _) (v p))
  have hcoe_term : ∀ p ∈ v.support,
      ∀ᵐ ω ∂P, (hB.wienerIntegralL2 T
        (indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc p.1 p.2)
          measurableSet_Ioc (measure_ne_top _ _) (v p))) ω =
        if p.1 ≤ p.2 then v p * (B (min p.2 T) ω - B (min p.1 T) ω) else 0 := by
    intro p _
    rw [hB.wienerIntegralL2_indicatorConstLp_Ioc]
    by_cases hp : p.1 ≤ p.2
    · simp only [hp, ↓reduceIte]
      filter_upwards [
        Lp.coeFn_smul (v p) (hB.toL2 (min p.2 T) - hB.toL2 (min p.1 T)),
        Lp.coeFn_sub (hB.toL2 (min p.2 T)) (hB.toL2 (min p.1 T)),
        hB.coeFn_toL2 (min p.2 T), hB.coeFn_toL2 (min p.1 T)] with ω h1 h2 h3 h4
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4]
    · simp only [hp, ↓reduceIte]
      exact Lp.coeFn_zero ℝ 2 P
  filter_upwards [hcoe_sum, (ae_ball_iff v.support.countable_toSet).2 hcoe_term] with ω h1 h2
  rw [h1, Finset.sum_apply]
  unfold evalStepPath Finsupp.sum
  exact Finset.sum_congr rfl h2

private lemma exists_measurable_pathFunctional_ae_eq_wienerIntegralL2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    ∃ Φ : (ℝ≥0 → ℝ) → ℝ, Measurable Φ ∧
      (fun ω ↦ Φ (fun t ↦ B t ω)) =ᵐ[P] hB.wienerIntegralL2 T f := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (denseRange_stepToTimeLp T f)
  choose v hv using hu_mem
  have hv_tend : Tendsto (fun n ↦ stepToTimeLp T (v n)) atTop (𝓝 f) := by
    simpa only [hv] using hu_tend
  have hLp_tend : Tendsto (fun n ↦ hB.wienerIntegralL2 T (stepToTimeLp T (v n)))
      atTop (𝓝 (hB.wienerIntegralL2 T f)) :=
    ((hB.wienerIntegralL2 T).continuous.tendsto f).comp hv_tend
  have hprob_lp : TendstoInMeasure P
      (fun n ↦ ⇑(hB.wienerIntegralL2 T (stepToTimeLp T (v n))))
      atTop ⇑(hB.wienerIntegralL2 T f) :=
    tendstoInMeasure_of_tendsto_Lp hLp_tend
  have hprob : TendstoInMeasure P
      (fun n ω ↦ evalStepPath T (v n) (fun t ↦ B t ω))
      atTop ⇑(hB.wienerIntegralL2 T f) :=
    hprob_lp.congr (fun n ↦ coeFn_wienerIntegralL2_stepToTimeLp hB T (v n)) EventuallyEq.rfl
  obtain ⟨ns, -, hae⟩ := hprob.exists_seq_tendsto_ae
  let Φ : (ℝ≥0 → ℝ) → ℝ := fun w ↦ limUnder atTop (fun k ↦ evalStepPath T (v (ns k)) w)
  have hΦ_meas : Measurable Φ :=
    (StronglyMeasurable.limUnder fun k ↦
      (measurable_evalStepPath T (v (ns k))).stronglyMeasurable).measurable
  refine ⟨Φ, hΦ_meas, ?_⟩
  filter_upwards [hae] with ω hω
  exact hω.limUnder_eq

end StepApproximation

/-! ### Independent families of standard real Brownian motions -/

section IndepBrownianFamily

/-- **Countable independent family of standard real Brownian motions**:
`P` is a probability measure on `Ω`, each mode `β j` is a standard real Brownian motion
(`ProbabilityTheory.IsBrownianReal`), and the sample-path maps `ω ↦ (t ↦ β j t ω)` are mutually
independent across `j : ℕ`. -/
structure IsIndepBrownianFamily {Ω : Type*} [MeasurableSpace Ω]
    (β : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- The underlying measure `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Each coordinate process `β j` is a standard real Brownian motion under `P`. -/
  isBrownian : ∀ j : ℕ, IsBrownianReal (β j) P
  /-- The coordinate sample-path maps `ω ↦ (t ↦ β j t ω)` are mutually independent under `P`. -/
  iIndepFun_path : iIndepFun (fun j ω (t : ℝ≥0) ↦ β j t ω) P

/-- Definitional expansion of `IsIndepBrownianFamily`. -/
theorem isIndepBrownianFamily_def {Ω : Type*} [MeasurableSpace Ω]
    (β : ℕ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    IsIndepBrownianFamily β P =
      (IsProbabilityMeasure P ∧ (∀ j : ℕ, IsBrownianReal (β j) P) ∧
        iIndepFun (fun j ω (t : ℝ≥0) ↦ β j t ω) P) :=
  propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

theorem isIndepBrownianFamily_iff {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsIndepBrownianFamily β P ↔
      IsProbabilityMeasure P ∧ (∀ j : ℕ, IsBrownianReal (β j) P) ∧
        iIndepFun (fun j ω (t : ℝ≥0) ↦ β j t ω) P :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

private lemma comap_path_eq_iSup_comap {Ω : Type*} (β : ℝ≥0 → Ω → ℝ) :
    (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap (fun ω (t : ℝ≥0) ↦ β t ω) =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (β t) inferInstance := by
  change (⨆ t : ℝ≥0, MeasurableSpace.comap (fun w : ℝ≥0 → ℝ ↦ w t) inferInstance).comap
      (fun ω (t : ℝ≥0) ↦ β t ω) = _
  rw [MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

/-- Characterization of `IsIndepBrownianFamily` via mutual independence of the coordinate
σ-algebras `⨆ t : ℝ≥0, MeasurableSpace.comap (β j t) inferInstance`. -/
theorem isIndepBrownianFamily_iff_iIndep_iSup_comap {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω} :
    IsIndepBrownianFamily β P ↔
      IsProbabilityMeasure P ∧ (∀ j : ℕ, IsBrownianReal (β j) P) ∧
        iIndep (fun j : ℕ ↦ ⨆ t : ℝ≥0, MeasurableSpace.comap (β j t) inferInstance) P := by
  rw [isIndepBrownianFamily_iff, iIndepFun_iff_iIndep]
  simp_rw [comap_path_eq_iSup_comap]

namespace IsIndepBrownianFamily

variable {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Underlying pre-Brownian structure on mode `j`. -/
theorem isPreBrownian (hβ : IsIndepBrownianFamily β P) (j : ℕ) :
    IsPreBrownianReal (β j) P :=
  (hβ.isBrownian j).toIsPreBrownianReal

/-- Mutual independence of the natural coordinate σ-algebras
`⨆ t : ℝ≥0, MeasurableSpace.comap (β j t) inferInstance`. -/
theorem iIndep_iSup_comap (hβ : IsIndepBrownianFamily β P) :
    iIndep (fun j : ℕ ↦ ⨆ t : ℝ≥0, MeasurableSpace.comap (β j t) inferInstance) P :=
  (isIndepBrownianFamily_iff_iIndep_iSup_comap.mp hβ).2.2

/-- Pointwise evaluations `ω ↦ β j (t j) ω` across modes `j : ℕ` are mutually independent. -/
theorem iIndepFun_eval (hβ : IsIndepBrownianFamily β P) (t : ℕ → ℝ≥0) :
    iIndepFun (fun j ω ↦ β j (t j) ω) P :=
  hβ.iIndepFun_path.comp (fun j w ↦ w (t j)) fun j ↦ measurable_pi_apply (t j)

/-- Modewise increments `ω ↦ β j (b j) ω - β j (a j) ω` across `j : ℕ` are mutually
independent. -/
theorem iIndepFun_sub (hβ : IsIndepBrownianFamily β P) (a b : ℕ → ℝ≥0) :
    iIndepFun (fun j ω ↦ β j (b j) ω - β j (a j) ω) P :=
  hβ.iIndepFun_path.comp (fun j w ↦ w (b j) - w (a j)) fun j ↦
    (measurable_pi_apply (b j)).sub (measurable_pi_apply (a j))

/-- Uniform-time Brownian increments `ω ↦ β j b ω - β j a ω` across `j : ℕ` are mutually
independent. -/
theorem iIndepFun_sub_const (hβ : IsIndepBrownianFamily β P) (a b : ℝ≥0) :
    iIndepFun (fun j ω ↦ β j b ω - β j a ω) P :=
  hβ.iIndepFun_sub (fun _ ↦ a) (fun _ ↦ b)

/-- **Cross-mode mutual independence of deterministic Wiener integrals**: for any horizon
`T : ℝ≥0` and integrand sequence `g : ℕ → Lp ℝ 2 (timeMeasure T)`, the Wiener integrals
`j ↦ ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j))` are mutually independent
under `P`. -/
theorem iIndepFun_wienerIntegralL2 (hβ : IsIndepBrownianFamily β P) (T : ℝ≥0)
    (g : ℕ → Lp ℝ 2 (timeMeasure T)) :
    iIndepFun
      (fun j ω ↦ ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j)) ω) P := by
  choose Φ hΦ_meas hΦ_ae using fun j : ℕ ↦
    exists_measurable_pathFunctional_ae_eq_wienerIntegralL2 (hβ.isPreBrownian j) T (g j)
  exact (hβ.iIndepFun_path.comp Φ hΦ_meas).congr hΦ_ae

/-- Cross-mode covariance of deterministic Wiener integrals vanishes for `j ≠ k`. -/
theorem covariance_wienerIntegralL2_eq_zero_of_ne (hβ : IsIndepBrownianFamily β P) (T : ℝ≥0)
    (f₁ f₂ : Lp ℝ 2 (timeMeasure T)) {j k : ℕ} (hjk : j ≠ k) :
    cov[(hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T f₁,
      (hβ.isBrownian k).toIsPreBrownianReal.wienerIntegralL2 T f₂; P] = 0 := by
  have := hβ.isProbabilityMeasure
  let g : ℕ → Lp ℝ 2 (timeMeasure T) := fun n ↦ if n = j then f₁ else f₂
  have hind := (hβ.iIndepFun_wienerIntegralL2 T g).indepFun hjk
  simp only [g, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (hjk.symm h).elim] at hind
  exact hind.covariance_eq_zero (Lp.memLp _) (Lp.memLp _)

/-- **Cross-mode `L²(P)` orthogonality of deterministic Wiener integrals**: for distinct modes
`j ≠ k`, `(hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T f₁` and
`(hβ.isBrownian k).toIsPreBrownianReal.wienerIntegralL2 T f₂` are orthogonal in `Lp ℝ 2 P`. -/
theorem inner_wienerIntegralL2_eq_zero_of_ne (hβ : IsIndepBrownianFamily β P) (T : ℝ≥0)
    (f₁ f₂ : Lp ℝ 2 (timeMeasure T)) {j k : ℕ} (hjk : j ≠ k) :
    ⟪(hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T f₁,
      (hβ.isBrownian k).toIsPreBrownianReal.wienerIntegralL2 T f₂⟫_ℝ = 0 := by
  have := hβ.isProbabilityMeasure
  let I₁ := (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T f₁
  let I₂ := (hβ.isBrownian k).toIsPreBrownianReal.wienerIntegralL2 T f₂
  have hcov : cov[I₁, I₂; P] = 0 := hβ.covariance_wienerIntegralL2_eq_zero_of_ne T f₁ f₂ hjk
  rw [covariance_eq_sub (Lp.memLp I₁) (Lp.memLp I₂),
    (hβ.isPreBrownian j).integral_wienerIntegralL2_eq_zero,
    (hβ.isPreBrownian k).integral_wienerIntegralL2_eq_zero, mul_zero, sub_zero] at hcov
  change ⟪I₁, I₂⟫_ℝ = 0
  rw [L2.inner_def]
  refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans hcov
  simp [RCLike.inner_apply, mul_comm]

end IsIndepBrownianFamily

/-- **Canonical realization of `IsIndepBrownianFamily`** on the countable Wiener product space
`ℕ → ℕ → C(unitInterval, ℝ)` equipped with
`Measure.infinitePi (fun _ : ℕ ↦ stdWienerInfinitePi)`. -/
theorem isIndepBrownianFamily_infinitePi_gluedWienerProcess :
    IsIndepBrownianFamily
      (fun j t (ω : ℕ → ℕ → C(unitInterval, ℝ)) ↦ gluedWienerProcess t (ω j))
      (Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi) where
  isProbabilityMeasure := inferInstance
  isBrownian j := by
    have hmp : MeasurePreserving (fun ω : ℕ → ℕ → C(unitInterval, ℝ) ↦ ω j)
        (Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi) stdWienerInfinitePi :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdWienerInfinitePi) j
    exact ⟨⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp hmp.hasLaw⟩,
      Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)⟩
  iIndepFun_path :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ stdWienerInfinitePi)
      (X := fun _ x t ↦ gluedWienerProcess t x)
      (fun _ ↦ measurable_pi_iff.mpr fun t ↦ measurable_gluedWienerProcess t)

/-- **Unconditional existence of a countable independent Brownian family**. -/
theorem exists_isIndepBrownianFamily :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (β : ℕ → ℝ≥0 → Ω → ℝ),
      @IsIndepBrownianFamily Ω mΩ β P :=
  ⟨ℕ → ℕ → C(unitInterval, ℝ), inferInstance,
    Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi, inferInstance,
    fun j t ω ↦ gluedWienerProcess t (ω j),
    isIndepBrownianFamily_infinitePi_gluedWienerProcess⟩

/-- Non-degeneracy check: repeating a single scalar process `W` across `ℕ` never forms an
`IsIndepBrownianFamily`. -/
theorem not_isIndepBrownianFamily_const {Ω : Type*} [MeasurableSpace Ω]
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    ¬ IsIndepBrownianFamily (fun _ : ℕ ↦ W) P := by
  intro h
  have := h.isProbabilityMeasure
  have hind : IndepFun (W 1) (W 1) P :=
    (h.iIndepFun_eval (fun _ ↦ 1)).indepFun (by decide : (0 : ℕ) ≠ 1)
  have hL2 : MemLp (W 1) 2 P :=
    ((h.isPreBrownian 0).hasLaw_eval 1).memLp (memLp_id_gaussianReal 2)
  have hcov0 : cov[W 1, W 1; P] = 0 := hind.covariance_eq_zero hL2 hL2
  have hcov1 : cov[W 1, W 1; P] = 1 := by simpa using (h.isPreBrownian 0).covariance_eval 1 1
  linarith

end IndepBrownianFamily

/-! ### Scalar Gaussian Wiener shifts -/

section ScalarWienerShift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Gaussian distribution of an affine-shifted deterministic Wiener integral**: `ω ↦ μ₀ +
hB.wienerIntegralL2 T g ω` has law
`gaussianReal μ₀ (‖g‖₊ ^ 2)` under `P`. -/
theorem hasLaw_const_add_wienerIntegralL2 (hB : IsPreBrownianReal B P) (μ₀ : ℝ) (T : ℝ≥0)
    (g : Lp ℝ 2 (timeMeasure T)) :
    HasLaw (fun ω ↦ μ₀ + hB.wienerIntegralL2 T g ω) (gaussianReal μ₀ (‖g‖₊ ^ 2)) P := by
  simpa only [zero_add] using gaussianReal_const_add (hB.hasLaw_wienerIntegralL2 T g) μ₀

/-- Every affine-shifted deterministic Wiener integral `ω ↦ μ₀ + hB.wienerIntegralL2 T g ω` has
a Gaussian law on `ℝ`. -/
theorem hasGaussianLaw_const_add_wienerIntegralL2 (hB : IsPreBrownianReal B P) (μ₀ : ℝ)
    (T : ℝ≥0) (g : Lp ℝ 2 (timeMeasure T)) :
    HasGaussianLaw (fun ω ↦ μ₀ + hB.wienerIntegralL2 T g ω) P :=
  (hasLaw_const_add_wienerIntegralL2 hB μ₀ T g).hasGaussianLaw

@[simp]
theorem integral_const_add_wienerIntegralL2 (hB : IsPreBrownianReal B P) (μ₀ : ℝ) (T : ℝ≥0)
    (g : Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, (μ₀ + hB.wienerIntegralL2 T g ω) ∂P = μ₀ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [integral_add (integrable_const μ₀) ((Lp.memLp _).integrable one_le_two), integral_const,
    probReal_univ, one_smul, hB.integral_wienerIntegralL2_eq_zero, add_zero]

@[simp]
theorem variance_const_add_wienerIntegralL2 (hB : IsPreBrownianReal B P) (μ₀ : ℝ) (T : ℝ≥0)
    (g : Lp ℝ 2 (timeMeasure T)) :
    Var[fun ω ↦ μ₀ + hB.wienerIntegralL2 T g ω; P] = ‖g‖ ^ 2 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hcomm : (fun ω ↦ μ₀ + hB.wienerIntegralL2 T g ω) =
      fun ω ↦ hB.wienerIntegralL2 T g ω + μ₀ :=
    funext fun _ ↦ add_comm _ _
  rw [hcomm, variance_add_const (Lp.stronglyMeasurable _).aestronglyMeasurable μ₀,
    hB.variance_wienerIntegralL2]

/-- **Asymptotic degenerate Gaussian limit of scalar Wiener shifts**:
when `μ₀ t → μ_lim` and `‖g t‖ → 0` as `t → ∞`, the pushforward probability laws of
`ω ↦ μ₀ t + hB.wienerIntegralL2 t (g t) ω` converge weakly to `gaussianReal μ_lim 0`
(`= Measure.dirac μ_lim`). -/
theorem tendsto_law_const_add_wienerIntegralL2 (hB : IsPreBrownianReal B P)
    {μ₀ : ℝ≥0 → ℝ} {μ_lim : ℝ} (hμ : Tendsto μ₀ atTop (𝓝 μ_lim))
    (g : (t : ℝ≥0) → Lp ℝ 2 (timeMeasure t))
    (hg : Tendsto (fun t : ℝ≥0 ↦ ‖g t‖) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun t : ℝ≥0 ↦
        ⟨P.map (fun ω ↦ μ₀ t + hB.wienerIntegralL2 t (g t) ω),
          (hasLaw_const_add_wienerIntegralL2 hB (μ₀ t) t (g t)).map_eq ▸ inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal μ_lim 0, inferInstance⟩) := by
  have hv : Tendsto (fun t : ℝ≥0 ↦ ‖g t‖₊ ^ 2) atTop (𝓝 (0 : ℝ≥0)) := by
    have hnn : Tendsto (fun t : ℝ≥0 ↦ ‖g t‖₊) atTop (𝓝 (0 : ℝ≥0)) :=
      NNReal.tendsto_coe.mp (by simpa using hg)
    simpa using hnn.pow 2
  have hcont : Continuous (fun p : ℝ × ℝ≥0 ↦ (gaussianReal p.1 p.2).toProbabilityMeasure) :=
    Continuous.gaussianReal continuous_fst continuous_snd
  have hlim := (hcont.tendsto (μ_lim, 0)).comp (hμ.prodMk_nhds hv)
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  refine ProbabilityMeasure.toMeasure_injective ?_
  exact (hasLaw_const_add_wienerIntegralL2 hB (μ₀ t) t (g t)).map_eq.symm

end ScalarWienerShift

/-! ### Orthogonal Hilbert-space $L^2$ Wiener series -/

section HilbertWienerTerm

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Single-mode Hilbert-space `L²(P; X)` Wiener term representing
`ω ↦ ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j) ω) • e j`. -/
def hilbertWienerTermL2 (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (g : ℕ → Lp ℝ 2 (timeMeasure T)) (j : ℕ) : Lp X 2 P :=
  (ContinuousLinearMap.toSpanSingleton ℝ (e j)).compLp
    ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j))

/-- Definitional expansion of `hilbertWienerTermL2`. -/
theorem hilbertWienerTermL2_def (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (g : ℕ → Lp ℝ 2 (timeMeasure T)) (j : ℕ) :
    hilbertWienerTermL2 hβ e T g j =
      (ContinuousLinearMap.toSpanSingleton ℝ (e j)).compLp
        ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j)) := by rfl

/-- Pointwise almost-everywhere representative of `hilbertWienerTermL2`. -/
theorem coeFn_hilbertWienerTermL2 (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (g : ℕ → Lp ℝ 2 (timeMeasure T)) (j : ℕ) :
    ⇑(hilbertWienerTermL2 hβ e T g j) =ᵐ[P]
      fun ω ↦ ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j) ω) • e j := by
  rw [hilbertWienerTermL2_def]
  filter_upwards [ContinuousLinearMap.coeFn_compLp'
    (ContinuousLinearMap.toSpanSingleton ℝ (e j))
    ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j))] with ω hω
  simpa using hω

@[simp]
theorem hilbertWienerTermL2_zero_right (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (j : ℕ) :
    hilbertWienerTermL2 hβ e T 0 j = 0 := by
  have := hβ.isProbabilityMeasure
  rw [hilbertWienerTermL2_def]
  change (ContinuousLinearMap.toSpanSingleton ℝ (e j)).compLpL 2 P
    ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T 0) = 0
  simp only [map_zero]

@[simp]
theorem hilbertWienerTermL2_horizon_zero (hβ : IsIndepBrownianFamily β P) (e : ℕ → X)
    (g : ℕ → Lp ℝ 2 (timeMeasure 0)) (j : ℕ) :
    hilbertWienerTermL2 hβ e 0 g j = 0 := by
  have := hβ.isProbabilityMeasure
  rw [hilbertWienerTermL2_def]
  change (ContinuousLinearMap.toSpanSingleton ℝ (e j)).compLpL 2 P
    ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 0 (g j)) = 0
  rw [show (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 0 (g j) = 0 from by simp,
    map_zero]

theorem hilbertWienerTermL2_add (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (g₁ g₂ : ℕ → Lp ℝ 2 (timeMeasure T)) (j : ℕ) :
    hilbertWienerTermL2 hβ e T (g₁ + g₂) j =
      hilbertWienerTermL2 hβ e T g₁ j + hilbertWienerTermL2 hβ e T g₂ j := by
  have := hβ.isProbabilityMeasure
  simp only [hilbertWienerTermL2_def]
  change (ContinuousLinearMap.toSpanSingleton ℝ (e j)).compLpL 2 P
    ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g₁ j + g₂ j)) = _
  rw [map_add, map_add]
  rfl

theorem hilbertWienerTermL2_sub (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (g₁ g₂ : ℕ → Lp ℝ 2 (timeMeasure T)) (j : ℕ) :
    hilbertWienerTermL2 hβ e T (g₁ - g₂) j =
      hilbertWienerTermL2 hβ e T g₁ j - hilbertWienerTermL2 hβ e T g₂ j := by
  have := hβ.isProbabilityMeasure
  simp only [hilbertWienerTermL2_def]
  change (ContinuousLinearMap.toSpanSingleton ℝ (e j)).compLpL 2 P
    ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g₁ j - g₂ j)) = _
  rw [map_sub, map_sub]
  rfl

theorem hilbertWienerTermL2_smul (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (c : ℝ) (g : ℕ → Lp ℝ 2 (timeMeasure T)) (j : ℕ) :
    hilbertWienerTermL2 hβ e T (c • g) j = c • hilbertWienerTermL2 hβ e T g j := by
  have := hβ.isProbabilityMeasure
  simp only [hilbertWienerTermL2_def]
  change (ContinuousLinearMap.toSpanSingleton ℝ (e j)).compLpL 2 P
    ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (c • g j)) = _
  rw [map_smul, map_smul]
  rfl

/-- Evaluation of `hilbertWienerTermL2` on half-open interval indicators `(a, b] ⊆ (0, T]`. -/
theorem coeFn_hilbertWienerTermL2_indicatorConstLp_Ioc_of_le (hβ : IsIndepBrownianFamily β P)
    (e : ℕ → X) {a b T : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) (c : ℕ → ℝ) (j : ℕ) :
    ⇑(hilbertWienerTermL2 hβ e T
      (fun k ↦ indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) (c k)) j) =ᵐ[P]
      fun ω ↦ (c j * (β j b ω - β j a ω)) • e j := by
  have hB := hβ.isPreBrownian j
  have hwi : hB.wienerIntegralL2 T
      (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) (c j)) =
      c j • (hB.toL2 b - hB.toL2 a) := by
    rw [hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hab (c j),
      min_eq_left hbT, min_eq_left (hab.trans hbT)]
  filter_upwards [coeFn_hilbertWienerTermL2 hβ e T
      (fun k ↦ indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) (c k)) j,
    hwi ▸ Lp.coeFn_smul (c j) (hB.toL2 b - hB.toL2 a),
    Lp.coeFn_sub (hB.toL2 b) (hB.toL2 a),
    hB.coeFn_toL2 b, hB.coeFn_toL2 a] with ω h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5]

/-- Exact `Lp X 2 P` inner product between two mode terms `hilbertWienerTermL2`. -/
theorem inner_hilbertWienerTermL2 (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (g₁ g₂ : ℕ → Lp ℝ 2 (timeMeasure T)) (i j : ℕ) :
    ⟪hilbertWienerTermL2 hβ e T g₁ i, hilbertWienerTermL2 hβ e T g₂ j⟫_ℝ =
      if i = j then ⟪e i, e j⟫_ℝ * ⟪g₁ i, g₂ j⟫_ℝ else 0 := by
  let I₁ := (hβ.isBrownian i).toIsPreBrownianReal.wienerIntegralL2 T (g₁ i)
  let I₂ := (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g₂ j)
  have hint : ⟪hilbertWienerTermL2 hβ e T g₁ i, hilbertWienerTermL2 hβ e T g₂ j⟫_ℝ =
      ⟪e i, e j⟫_ℝ * ⟪I₁, I₂⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hilbertWienerTermL2 hβ e T g₁ i,
      coeFn_hilbertWienerTermL2 hβ e T g₂ j] with ω h1 h2
    rw [h1, h2, inner_smul_left, inner_smul_right]
    simp [I₁, I₂, RCLike.inner_apply, mul_left_comm, mul_comm]
  rw [hint]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, I₁, I₂, (hβ.isPreBrownian i).inner_wienerIntegralL2]
  · simp only [hij, ↓reduceIte, I₁, I₂,
      hβ.inner_wienerIntegralL2_eq_zero_of_ne T (g₁ i) (g₂ j) hij, mul_zero]

/-- Distinct mode terms `hilbertWienerTermL2` are orthogonal in `Lp X 2 P` for any `e : ℕ → X`. -/
theorem inner_hilbertWienerTermL2_eq_zero_of_ne (hβ : IsIndepBrownianFamily β P) (e : ℕ → X)
    (T : ℝ≥0) (g₁ g₂ : ℕ → Lp ℝ 2 (timeMeasure T)) {i j : ℕ} (hij : i ≠ j) :
    ⟪hilbertWienerTermL2 hβ e T g₁ i, hilbertWienerTermL2 hβ e T g₂ j⟫_ℝ = 0 := by
  rw [inner_hilbertWienerTermL2, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]

/-- Exact `Lp X 2 P` norm of `hilbertWienerTermL2`. -/
theorem norm_hilbertWienerTermL2 (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (g : ℕ → Lp ℝ 2 (timeMeasure T)) (j : ℕ) :
    ‖hilbertWienerTermL2 hβ e T g j‖ = ‖e j‖ * ‖g j‖ := by
  have hsq : ‖hilbertWienerTermL2 hβ e T g j‖ ^ 2 = (‖e j‖ * ‖g j‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_hilbertWienerTermL2]
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, mul_pow]
  nlinarith [norm_nonneg (hilbertWienerTermL2 hβ e T g j),
    mul_nonneg (norm_nonneg (e j)) (norm_nonneg (g j))]

/-- For an orthonormal family `e : ℕ → X`, `‖hilbertWienerTermL2 hβ e T g j‖ = ‖g j‖`. -/
theorem norm_hilbertWienerTermL2_of_orthonormal (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) (g : ℕ → Lp ℝ 2 (timeMeasure T)) (j : ℕ) :
    ‖hilbertWienerTermL2 hβ e T g j‖ = ‖g j‖ := by
  rw [norm_hilbertWienerTermL2, he.1 j, one_mul]

/-- Squared `L²(P; X)` norm of `hilbertWienerTermL2` along an orthonormal sequence `e`. -/
theorem norm_hilbertWienerTermL2_sq (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) (g : ℕ → Lp ℝ 2 (timeMeasure T)) (j : ℕ) :
    ‖hilbertWienerTermL2 hβ e T g j‖ ^ 2 = ‖g j‖ ^ 2 := by
  rw [norm_hilbertWienerTermL2_of_orthonormal hβ he]

private lemma compLpL_innerSL_hilbertWienerTermL2 (hβ : IsIndepBrownianFamily β P) (e : ℕ → X)
    (T : ℝ≥0) (g : ℕ → Lp ℝ 2 (timeMeasure T)) (x : X) (j : ℕ) :
    (innerSL ℝ x).compLpL 2 P (hilbertWienerTermL2 hβ e T g j) =
      ⟪x, e j⟫_ℝ • (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j) := by
  have := hβ.isProbabilityMeasure
  apply Lp.ext
  let Ij := (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j)
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (innerSL ℝ x)
      (hilbertWienerTermL2 hβ e T g j),
    coeFn_hilbertWienerTermL2 hβ e T g j,
    Lp.coeFn_smul ⟪x, e j⟫_ℝ Ij] with ω h1 h2 h3
  rw [h1, h2, h3]
  simp [Ij, innerSL_apply_apply, mul_comm]

/-- **Orthogonal Hilbert-space `L²(P; X)` Wiener series**:
the unconditional Hilbert-space series `∑' j : ℕ, hilbertWienerTermL2 hβ e T g j` in `Lp X 2 P`
(totalizing to `0` if not summable). -/
def hilbertWienerSeriesL2 (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (g : ℕ → Lp ℝ 2 (timeMeasure T)) : Lp X 2 P :=
  ∑' j : ℕ, hilbertWienerTermL2 hβ e T g j

/-- Definitional expansion of `hilbertWienerSeriesL2`. -/
theorem hilbertWienerSeriesL2_def (hβ : IsIndepBrownianFamily β P) (e : ℕ → X) (T : ℝ≥0)
    (g : ℕ → Lp ℝ 2 (timeMeasure T)) :
    hilbertWienerSeriesL2 hβ e T g = ∑' j : ℕ, hilbertWienerTermL2 hβ e T g j := by rfl

@[simp]
theorem hilbertWienerSeriesL2_zero_right (hβ : IsIndepBrownianFamily β P) (e : ℕ → X)
    (T : ℝ≥0) :
    hilbertWienerSeriesL2 hβ e T 0 = 0 := by
  simp [hilbertWienerSeriesL2_def]

@[simp]
theorem hilbertWienerSeriesL2_horizon_zero (hβ : IsIndepBrownianFamily β P) (e : ℕ → X)
    (g : ℕ → Lp ℝ 2 (timeMeasure 0)) :
    hilbertWienerSeriesL2 hβ e 0 g = 0 := by
  simp [hilbertWienerSeriesL2_def]

end HilbertWienerTerm

section HilbertWienerSeriesComplete

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Summability of `hilbertWienerTermL2` in `Lp X 2 P` whenever `∑ ‖e j‖² ‖g j‖² < ∞`. -/
theorem summable_hilbertWienerTermL2_of_norm_mul (hβ : IsIndepBrownianFamily β P) (e : ℕ → X)
    (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖e j‖ ^ 2 * ‖g j‖ ^ 2) :
    Summable (hilbertWienerTermL2 hβ e T g) := by
  let Z := hilbertWienerTermL2 hβ e T g
  have horth : Pairwise fun i j ↦ ⟪Z i, Z j⟫_ℝ = 0 :=
    fun _ _ hij ↦ inner_hilbertWienerTermL2_eq_zero_of_ne hβ e T g g hij
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp hg (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s₀, fun t hdisj ↦ ?_⟩
  have ht_lt : ∑ j ∈ t, ‖e j‖ ^ 2 * ‖g j‖ ^ 2 < ε ^ 2 := by
    have habs := hs₀ t hdisj
    rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity)] at habs
  have hsq : ‖∑ j ∈ t, Z j‖ ^ 2 = ∑ j ∈ t, ‖e j‖ ^ 2 * ‖g j‖ ^ 2 := by
    rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
      (fun _ _ _ _ hij ↦ horth hij)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_hilbertWienerTermL2, mul_pow]
  nlinarith [norm_nonneg (∑ j ∈ t, Z j)]

/-- Summability of `hilbertWienerTermL2` in `Lp X 2 P` along an orthonormal sequence `e` when
`Summable (fun j ↦ ‖g j‖ ^ 2)`. -/
theorem summable_hilbertWienerTermL2 (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    Summable (hilbertWienerTermL2 hβ e T g) := by
  refine summable_hilbertWienerTermL2_of_norm_mul hβ e T ?_
  simpa [he.1] using hg

/-- Unconditional `HasSum` convergence of `hilbertWienerTermL2` to `hilbertWienerSeriesL2`. -/
theorem hasSum_hilbertWienerTermL2 (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    HasSum (hilbertWienerTermL2 hβ e T g) (hilbertWienerSeriesL2 hβ e T g) := by
  rw [hilbertWienerSeriesL2_def]
  exact (summable_hilbertWienerTermL2 hβ he T hg).hasSum

/-- Prefix-sum convergence in `Lp X 2 P` along `Finset.range N` to `hilbertWienerSeriesL2`. -/
theorem tendsto_sum_hilbertWienerTermL2 (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, hilbertWienerTermL2 hβ e T g j)
      atTop (𝓝 (hilbertWienerSeriesL2 hβ e T g)) :=
  (hasSum_hilbertWienerTermL2 hβ he T hg).tendsto_sum_nat

/-- Squared `Lp X 2 P` norm of `hilbertWienerSeriesL2` for arbitrary `e : ℕ → X` satisfying
`Summable (fun j ↦ ‖e j‖ ^ 2 * ‖g j‖ ^ 2)`. -/
theorem norm_hilbertWienerSeriesL2_sq_of_norm_mul (hβ : IsIndepBrownianFamily β P) (e : ℕ → X)
    (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖e j‖ ^ 2 * ‖g j‖ ^ 2) :
    ‖hilbertWienerSeriesL2 hβ e T g‖ ^ 2 = ∑' j : ℕ, ‖e j‖ ^ 2 * ‖g j‖ ^ 2 := by
  have horth : Pairwise fun i j ↦
      ⟪hilbertWienerTermL2 hβ e T g i, hilbertWienerTermL2 hβ e T g j⟫_ℝ = 0 :=
    fun _ _ hij ↦ inner_hilbertWienerTermL2_eq_zero_of_ne hβ e T g g hij
  rw [hilbertWienerSeriesL2_def]
  have hhas := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth
    (summable_hilbertWienerTermL2_of_norm_mul hβ e T hg).hasSum
  have hcongr : (fun j : ℕ ↦ ‖hilbertWienerTermL2 hβ e T g j‖ ^ 2) =
      fun j : ℕ ↦ ‖e j‖ ^ 2 * ‖g j‖ ^ 2 :=
    funext fun j ↦ by rw [norm_hilbertWienerTermL2, mul_pow]
  rw [hcongr] at hhas
  exact hhas.tsum_eq.symm

/-- **Hilbert-space Itô–Wiener isometry (`Lp` norm form)**: along an orthonormal sequence
`e : ℕ → X` with `Summable (fun j ↦ ‖g j‖ ^ 2)`,
`‖hilbertWienerSeriesL2 hβ e T g‖ ^ 2 = ∑' j, ‖g j‖ ^ 2`. -/
theorem norm_hilbertWienerSeriesL2_sq (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    ‖hilbertWienerSeriesL2 hβ e T g‖ ^ 2 = ∑' j : ℕ, ‖g j‖ ^ 2 := by
  have hg' : Summable fun j : ℕ ↦ ‖e j‖ ^ 2 * ‖g j‖ ^ 2 := by simpa [he.1] using hg
  simpa [he.1] using norm_hilbertWienerSeriesL2_sq_of_norm_mul hβ e T hg'

/-- **Hilbert-space Itô–Wiener isometry (Bochner mean-square form)**: along an orthonormal
sequence `e : ℕ → X` with `Summable (fun j ↦ ‖g j‖ ^ 2)`,
`∫ ω, ‖(hilbertWienerSeriesL2 hβ e T g) ω‖ ^ 2 ∂P = ∑' j, ‖g j‖ ^ 2`. -/
theorem integral_norm_hilbertWienerSeriesL2_sq (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    ∫ ω, ‖(hilbertWienerSeriesL2 hβ e T g) ω‖ ^ 2 ∂P = ∑' j : ℕ, ‖g j‖ ^ 2 := by
  rw [Lp.integral_norm_sq_eq_norm_sq, norm_hilbertWienerSeriesL2_sq hβ he T hg]

private lemma inner_const_lp_eq_inner_integral [IsProbabilityMeasure P] (x : X)
    (Y : Lp X 2 P) :
    ⟪Lp.const 2 P x, Y⟫_ℝ = ⟪x, ∫ ω, Y ω ∂P⟫_ℝ := by
  change ⟪Lp.const 2 P x, Y⟫_ℝ = (innerSL ℝ x) (∫ ω, Y ω ∂P)
  rw [← (innerSL ℝ x).integral_comp_comm ((Lp.memLp Y).integrable one_le_two), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 P x] with ω hω
  rw [hω]
  rfl

/-- **Zero Bochner expectation of `hilbertWienerSeriesL2`**:
`∫ ω, (hilbertWienerSeriesL2 hβ e T g) ω ∂P = 0`. -/
@[simp]
theorem integral_hilbertWienerSeriesL2_eq_zero (hβ : IsIndepBrownianFamily β P) (e : ℕ → X)
    (T : ℝ≥0) (g : ℕ → Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, (hilbertWienerSeriesL2 hβ e T g) ω ∂P = 0 := by
  have := hβ.isProbabilityMeasure
  by_cases hsum : Summable (hilbertWienerTermL2 hβ e T g)
  · refine ext_inner_left ℝ fun x ↦ ?_
    rw [inner_zero_right, ← inner_const_lp_eq_inner_integral x, hilbertWienerSeriesL2_def]
    have hmap := (innerSL ℝ (Lp.const 2 P x)).map_tsum hsum
    dsimp only [innerSL_apply_apply] at hmap
    rw [hmap]
    refine (tsum_congr fun j ↦ ?_).trans tsum_zero
    rw [inner_const_lp_eq_inner_integral x, hilbertWienerTermL2_def,
      ContinuousLinearMap.integral_compLp]
    have hzero : ∫ ω, (ContinuousLinearMap.toSpanSingleton ℝ (e j))
        (((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j)) ω) ∂P = 0 := by
      rw [ContinuousLinearMap.integral_comp_comm _ ((Lp.memLp _).integrable one_le_two),
        (hβ.isPreBrownian j).integral_wienerIntegralL2_eq_zero, map_zero]
    rw [hzero, inner_zero_right]
  · rw [hilbertWienerSeriesL2_def, tsum_eq_zero_of_not_summable hsum]
    refine (integral_congr_ae (Lp.coeFn_zero X 2 P)).trans ?_
    simp

/-- Bochner expectation of an affine shift `ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω` equals
`m`. -/
@[simp]
theorem integral_const_add_hilbertWienerSeriesL2 (hβ : IsIndepBrownianFamily β P) (m : X)
    (e : ℕ → X) (T : ℝ≥0) (g : ℕ → Lp ℝ 2 (timeMeasure T)) :
    ∫ ω, (m + (hilbertWienerSeriesL2 hβ e T g) ω) ∂P = m := by
  have := hβ.isProbabilityMeasure
  rw [integral_add (integrable_const m) ((Lp.memLp _).integrable one_le_two), integral_const,
    probReal_univ, one_smul, integral_hilbertWienerSeriesL2_eq_zero, add_zero]

private lemma hasSum_innerSL_hilbertWienerSeriesL2 (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) (x : X) :
    HasSum
      (fun j : ℕ ↦ ⟪x, e j⟫_ℝ •
        (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j))
      ((innerSL ℝ x).compLpL 2 P (hilbertWienerSeriesL2 hβ e T g)) := by
  have := hβ.isProbabilityMeasure
  have h := ((innerSL ℝ x).compLpL 2 P).hasSum (hasSum_hilbertWienerTermL2 hβ he T hg)
  exact h.congr_fun fun j ↦ (compLpL_innerSL_hilbertWienerTermL2 hβ e T g x j).symm

/-- **Coordinate Wiener-integral projection**: along an orthonormal
sequence `e : ℕ → X` with `Summable (fun j ↦ ‖g j‖ ^ 2)`, the `j`-th mode projection
`ω ↦ ⟪(hilbertWienerSeriesL2 hβ e T g) ω, e j⟫_ℝ` agrees `P`-almost everywhere with
`(hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j)`. -/
theorem inner_hilbertWienerSeriesL2_ae (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) (j : ℕ) :
    (fun ω ↦ ⟪(hilbertWienerSeriesL2 hβ e T g) ω, e j⟫_ℝ) =ᵐ[P]
      (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j) := by
  have := hβ.isProbabilityMeasure
  have hhas := hasSum_innerSL_hilbertWienerSeriesL2 hβ he T hg (e j)
  have hsingle : HasSum
      (fun k : ℕ ↦ ⟪e j, e k⟫_ℝ •
        (hβ.isBrownian k).toIsPreBrownianReal.wienerIntegralL2 T (g k))
      ((hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j)) := by
    convert hasSum_single j (fun k hkj ↦ ?_)
    · rw [real_inner_self_eq_norm_sq, he.1 j, one_pow, one_smul]
    · rw [he.2 hkj.symm, zero_smul]
  have heq_lp : (innerSL ℝ (e j)).compLpL 2 P (hilbertWienerSeriesL2 hβ e T g) =
      (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j) :=
    hhas.unique hsingle
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (innerSL ℝ (e j))
    (hilbertWienerSeriesL2 hβ e T g)] with ω hω
  rw [heq_lp] at hω
  simpa [innerSL_apply_apply, real_inner_comm] using hω.symm

/-- Affine-shifted coordinate projection `ω ↦ ⟪m + (hilbertWienerSeriesL2 hβ e T g) ω, e j⟫_ℝ`
along an orthonormal sequence `e`. -/
theorem inner_const_add_hilbertWienerSeriesL2_ae (hβ : IsIndepBrownianFamily β P) (m : X)
    {e : ℕ → X} (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) (j : ℕ) :
    (fun ω ↦ ⟪m + (hilbertWienerSeriesL2 hβ e T g) ω, e j⟫_ℝ) =ᵐ[P]
      fun ω ↦ ⟪m, e j⟫_ℝ +
        (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j) ω := by
  filter_upwards [inner_hilbertWienerSeriesL2_ae hβ he T hg j] with ω hω
  rw [inner_add_left, hω]

/-- Scalar multiplication in the integrand family `g` of `hilbertWienerSeriesL2`. -/
theorem hilbertWienerSeriesL2_smul (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) (c : ℝ) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    hilbertWienerSeriesL2 hβ e T (c • g) = c • hilbertWienerSeriesL2 hβ e T g := by
  have hhas := (hasSum_hilbertWienerTermL2 hβ he T hg).const_smul c
  have hcongr : (fun j : ℕ ↦ c • hilbertWienerTermL2 hβ e T g j) =
      hilbertWienerTermL2 hβ e T (c • g) :=
    funext fun j ↦ (hilbertWienerTermL2_smul hβ e T c g j).symm
  rw [hcongr] at hhas
  rw [hilbertWienerSeriesL2_def, hhas.tsum_eq]

/-- Negation in the integrand family `g` of `hilbertWienerSeriesL2`. -/
theorem hilbertWienerSeriesL2_neg (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    hilbertWienerSeriesL2 hβ e T (-g) = -hilbertWienerSeriesL2 hβ e T g := by
  simpa using hilbertWienerSeriesL2_smul hβ he T (-1 : ℝ) hg

/-- **Additivity of `hilbertWienerSeriesL2` in the integrand sequence `g`**. -/
theorem hilbertWienerSeriesL2_add (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g₁ g₂ : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg₁ : Summable fun j : ℕ ↦ ‖g₁ j‖ ^ 2) (hg₂ : Summable fun j : ℕ ↦ ‖g₂ j‖ ^ 2) :
    hilbertWienerSeriesL2 hβ e T (g₁ + g₂) =
      hilbertWienerSeriesL2 hβ e T g₁ + hilbertWienerSeriesL2 hβ e T g₂ := by
  rw [hilbertWienerSeriesL2_def, hilbertWienerSeriesL2_def, hilbertWienerSeriesL2_def,
    ← (summable_hilbertWienerTermL2 hβ he T hg₁).tsum_add
      (summable_hilbertWienerTermL2 hβ he T hg₂)]
  exact tsum_congr fun j ↦ hilbertWienerTermL2_add hβ e T g₁ g₂ j

/-- **Subtraction of `hilbertWienerSeriesL2` in the integrand sequence `g`**. -/
theorem hilbertWienerSeriesL2_sub (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g₁ g₂ : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg₁ : Summable fun j : ℕ ↦ ‖g₁ j‖ ^ 2) (hg₂ : Summable fun j : ℕ ↦ ‖g₂ j‖ ^ 2) :
    hilbertWienerSeriesL2 hβ e T (g₁ - g₂) =
      hilbertWienerSeriesL2 hβ e T g₁ - hilbertWienerSeriesL2 hβ e T g₂ := by
  rw [hilbertWienerSeriesL2_def, hilbertWienerSeriesL2_def, hilbertWienerSeriesL2_def,
    ← (summable_hilbertWienerTermL2 hβ he T hg₁).tsum_sub
      (summable_hilbertWienerTermL2 hβ he T hg₂)]
  exact tsum_congr fun j ↦ hilbertWienerTermL2_sub hβ e T g₁ g₂ j

private lemma summable_norm_finsetSum_sq {ι : Type*} {T : ℝ≥0} (s : Finset ι)
    {G : ι → ℕ → Lp ℝ 2 (timeMeasure T)}
    (hG : ∀ i ∈ s, Summable fun j : ℕ ↦ ‖G i j‖ ^ 2) :
    Summable fun j : ℕ ↦ ‖(∑ i ∈ s, G i) j‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha iht =>
    have ha_s := hG a (Finset.mem_insert_self a t)
    have ht_s := iht fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      ((ha_s.mul_left 2).add (ht_s.mul_left 2))
    simp only [Pi.add_apply]
    have htri : ‖G a j + (∑ i ∈ t, G i) j‖ ≤ ‖G a j‖ + ‖(∑ i ∈ t, G i) j‖ := norm_add_le _ _
    nlinarith [norm_nonneg (G a j + (∑ i ∈ t, G i) j),
      sq_nonneg (‖G a j‖ - ‖(∑ i ∈ t, G i) j‖)]

/-- Finite-sum linearity of `hilbertWienerSeriesL2` over step-discretization blocks. -/
theorem hilbertWienerSeriesL2_finsetSum {ι : Type*} (hβ : IsIndepBrownianFamily β P)
    {e : ℕ → X} (he : Orthonormal ℝ e) (T : ℝ≥0) (s : Finset ι)
    {G : ι → ℕ → Lp ℝ 2 (timeMeasure T)}
    (hG : ∀ i ∈ s, Summable fun j : ℕ ↦ ‖G i j‖ ^ 2) :
    hilbertWienerSeriesL2 hβ e T (∑ i ∈ s, G i) =
      ∑ i ∈ s, hilbertWienerSeriesL2 hβ e T (G i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have ha_sum := hG a (Finset.mem_insert_self a t)
    have ht_each : ∀ i ∈ t, Summable fun j : ℕ ↦ ‖G i j‖ ^ 2 :=
      fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hilbertWienerSeriesL2_add hβ he T ha_sum (summable_norm_finsetSum_sq t ht_each), ih ht_each]

private lemma summable_norm_sub_sq {T : ℝ≥0} {g₁ g₂ : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg₁ : Summable fun j : ℕ ↦ ‖g₁ j‖ ^ 2) (hg₂ : Summable fun j : ℕ ↦ ‖g₂ j‖ ^ 2) :
    Summable fun j : ℕ ↦ ‖g₁ j - g₂ j‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    ((hg₁.mul_left 2).add (hg₂.mul_left 2))
  have htri : ‖g₁ j - g₂ j‖ ≤ ‖g₁ j‖ + ‖g₂ j‖ := norm_sub_le _ _
  nlinarith [norm_nonneg (g₁ j - g₂ j), sq_nonneg (‖g₁ j‖ - ‖g₂ j‖)]

/-- **Isometric `L²(P; X)` difference identity for `hilbertWienerSeriesL2`**:
the squared `Lp` distance between two Wiener series equals `∑' j, ‖g₁ j - g₂ j‖ ^ 2`. -/
theorem norm_hilbertWienerSeriesL2_sub_sq (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g₁ g₂ : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg₁ : Summable fun j : ℕ ↦ ‖g₁ j‖ ^ 2) (hg₂ : Summable fun j : ℕ ↦ ‖g₂ j‖ ^ 2) :
    ‖hilbertWienerSeriesL2 hβ e T g₁ - hilbertWienerSeriesL2 hβ e T g₂‖ ^ 2 =
      ∑' j : ℕ, ‖g₁ j - g₂ j‖ ^ 2 := by
  have hsub_sum : Summable fun j : ℕ ↦ ‖(g₁ - g₂) j‖ ^ 2 :=
    summable_norm_sub_sq hg₁ hg₂
  rw [← hilbertWienerSeriesL2_sub hβ he T hg₁ hg₂,
    norm_hilbertWienerSeriesL2_sq hβ he T hsub_sum]
  simp only [Pi.sub_apply]

/-- Bochner mean-square difference identity for `hilbertWienerSeriesL2`. -/
theorem integral_norm_hilbertWienerSeriesL2_sub_sq (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g₁ g₂ : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg₁ : Summable fun j : ℕ ↦ ‖g₁ j‖ ^ 2) (hg₂ : Summable fun j : ℕ ↦ ‖g₂ j‖ ^ 2) :
    ∫ ω, ‖(hilbertWienerSeriesL2 hβ e T g₁) ω - (hilbertWienerSeriesL2 hβ e T g₂) ω‖ ^ 2 ∂P =
      ∑' j : ℕ, ‖g₁ j - g₂ j‖ ^ 2 := by
  rw [← norm_hilbertWienerSeriesL2_sub_sq hβ he T hg₁ hg₂, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hilbertWienerSeriesL2 hβ e T g₁)
    (hilbertWienerSeriesL2 hβ e T g₂)] with ω hω
  rw [hω, Pi.sub_apply]

/-- Pushforward of `hilbertWienerSeriesL2` through a bounded real-linear operator `A : X →L[ℝ] Y`
into another real inner product space `Y`. -/
theorem compLpL_hilbertWienerSeriesL2 {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (hβ : IsIndepBrownianFamily β P) {e : ℕ → X} (he : Orthonormal ℝ e) (T : ℝ≥0)
    {g : ℕ → Lp ℝ 2 (timeMeasure T)} (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) (A : X →L[ℝ] Y) :
    A.compLpL 2 P (hilbertWienerSeriesL2 hβ e T g) =
      hilbertWienerSeriesL2 hβ (fun j ↦ A (e j)) T g := by
  have := hβ.isProbabilityMeasure
  rw [hilbertWienerSeriesL2_def, hilbertWienerSeriesL2_def,
    (A.compLpL 2 P).map_tsum (summable_hilbertWienerTermL2 hβ he T hg)]
  refine tsum_congr fun j ↦ Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL A (hilbertWienerTermL2 hβ e T g j),
    coeFn_hilbertWienerTermL2 hβ e T g j,
    coeFn_hilbertWienerTermL2 hβ (fun k ↦ A (e k)) T g j] with ω h1 h2 h3
  rw [h1, h2, h3, map_smul]

/-- Mean-square norm of `A ((hilbertWienerSeriesL2 hβ e T g) ω)` for any bounded linear operator
`A : X →L[ℝ] Y`. -/
theorem integral_norm_clm_hilbertWienerSeriesL2_sq {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) (A : X →L[ℝ] Y) :
    ∫ ω, ‖A ((hilbertWienerSeriesL2 hβ e T g) ω)‖ ^ 2 ∂P =
      ∑' j : ℕ, ‖A (e j)‖ ^ 2 * ‖g j‖ ^ 2 := by
  have := hβ.isProbabilityMeasure
  have hgA : Summable fun j : ℕ ↦ ‖A (e j)‖ ^ 2 * ‖g j‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) (hg.mul_left (‖A‖ ^ 2))
    have hle : ‖A (e j)‖ ≤ ‖A‖ := by simpa [he.1 j] using A.le_opNorm (e j)
    have hsq : ‖A (e j)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hle)
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hae : (fun ω ↦ ‖A ((hilbertWienerSeriesL2 hβ e T g) ω)‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖(A.compLpL 2 P (hilbertWienerSeriesL2 hβ e T g)) ω‖ ^ 2 := by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL A (hilbertWienerSeriesL2 hβ e T g)]
      with ω hω
    rw [hω]
  rw [integral_congr_ae hae, Lp.integral_norm_sq_eq_norm_sq,
    compLpL_hilbertWienerSeriesL2 hβ he T hg A,
    norm_hilbertWienerSeriesL2_sq_of_norm_mul hβ (fun j ↦ A (e j)) T hgA]

/-- **Mean-square residual identity under a forward operator `A : X →L[ℝ] Y`**:
decomposes `∫ ω, ‖A (m + Z ω) - y₀‖ ^ 2 ∂P` into deterministic residual `‖A m - y₀‖ ^ 2` plus
`∑' j, ‖A (e j)‖ ^ 2 * ‖g j‖ ^ 2`. -/
theorem integral_norm_clm_const_add_sub_sq {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (hβ : IsIndepBrownianFamily β P) (A : X →L[ℝ] Y)
    (m : X) (y₀ : Y) {e : ℕ → X} (he : Orthonormal ℝ e) (T : ℝ≥0)
    {g : ℕ → Lp ℝ 2 (timeMeasure T)} (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    ∫ ω, ‖A (m + (hilbertWienerSeriesL2 hβ e T g) ω) - y₀‖ ^ 2 ∂P =
      ‖A m - y₀‖ ^ 2 + ∑' j : ℕ, ‖A (e j)‖ ^ 2 * ‖g j‖ ^ 2 := by
  have := hβ.isProbabilityMeasure
  let Z := hilbertWienerSeriesL2 hβ e T g
  let r := A m - y₀
  have hpt : (fun ω ↦ ‖A (m + Z ω) - y₀‖ ^ 2) =
      fun ω ↦ (‖r‖ ^ 2 + 2 * ⟪r, A (Z ω)⟫_ℝ) + ‖A (Z ω)‖ ^ 2 := by
    ext ω
    have hsub : A (m + Z ω) - y₀ = r + A (Z ω) := by
      rw [map_add]
      exact add_sub_right_comm (A m) (A (Z ω)) y₀
    rw [hsub, @norm_add_sq_real Y]
  have hAZ_lp : MemLp (fun ω ↦ A (Z ω)) 2 P := A.comp_memLp' (Lp.memLp Z)
  have hint_inner : Integrable (fun ω ↦ 2 * ⟪r, A (Z ω)⟫_ℝ) P :=
    (((innerSL ℝ r).comp A).integrable_comp ((Lp.memLp Z).integrable one_le_two)).const_mul 2
  have hint_left : Integrable (fun ω ↦ ‖r‖ ^ 2 + 2 * ⟪r, A (Z ω)⟫_ℝ) P :=
    (integrable_const (‖r‖ ^ 2)).add hint_inner
  have hint_sq : Integrable (fun ω ↦ ‖A (Z ω)‖ ^ 2) P :=
    hAZ_lp.integrable_norm_pow (by norm_num)
  rw [hpt, integral_add hint_left hint_sq,
    integral_add (integrable_const (‖r‖ ^ 2)) hint_inner,
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hcross : ∫ ω, ⟪r, A (Z ω)⟫_ℝ ∂P = 0 := by
    change ∫ ω, ((innerSL ℝ r).comp A) (Z ω) ∂P = 0
    rw [((innerSL ℝ r).comp A).integral_comp_comm ((Lp.memLp Z).integrable one_le_two),
      integral_hilbertWienerSeriesL2_eq_zero, map_zero]
  rw [hcross, mul_zero, add_zero, integral_norm_clm_hilbertWienerSeriesL2_sq hβ he T hg A]

/-- **Mean-square bias–variance decomposition**:
for any deterministic drift `m : X` and target `x_dag : X`, the mean-square error equals
`‖m - x_dag‖ ^ 2 + ∑' j, ‖g j‖ ^ 2`. -/
theorem integral_norm_const_add_sub_sq (hβ : IsIndepBrownianFamily β P) (m x_dag : X)
    {e : ℕ → X} (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    ∫ ω, ‖(m + (hilbertWienerSeriesL2 hβ e T g) ω) - x_dag‖ ^ 2 ∂P =
      ‖m - x_dag‖ ^ 2 + ∑' j : ℕ, ‖g j‖ ^ 2 := by
  simpa [he.1] using
    integral_norm_clm_const_add_sub_sq hβ (ContinuousLinearMap.id ℝ X) m x_dag he T hg

private lemma hasLaw_limit_gaussianReal_zero [IsProbabilityMeasure P]
    {S : ℕ → Lp ℝ 2 P} {Y : Lp ℝ 2 P} (hS_tend : Tendsto S atTop (𝓝 Y))
    (hS_gauss : ∀ n : ℕ, HasGaussianLaw (S n) P)
    (hS_mean : ∀ n : ℕ, ∫ ω, S n ω ∂P = 0)
    (hS_var : ∀ n : ℕ, Var[S n; P] = ‖S n‖ ^ 2) :
    HasLaw Y (gaussianReal 0 (‖Y‖₊ ^ 2)) P := by
  have hprob : TendstoInMeasure P (fun n ↦ ⇑(S n)) atTop ⇑Y :=
    tendstoInMeasure_of_tendsto_Lp hS_tend
  have hdist : TendstoInDistribution (fun n ↦ ⇑(S n)) atTop ⇑Y (fun _ ↦ P) P :=
    hprob.tendstoInDistribution fun n ↦ (Lp.stronglyMeasurable (S n)).aemeasurable
  refine ⟨(Lp.stronglyMeasurable Y).aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  ext u
  have hcf := hdist.tendsto_charFun u
  have hcf_n : (fun n ↦ charFun (P.map ⇑(S n)) u) =
      fun n ↦ Complex.exp (Complex.ofReal (-(‖S n‖ ^ 2 * u ^ 2 / 2))) := by
    ext n
    rw [(hS_gauss n).map_eq_gaussianReal, hS_mean n, hS_var n, charFun_gaussianReal]
    simp only [ofReal_zero, mul_zero, zero_mul, Real.coe_toNNReal _ (sq_nonneg _),
      ofReal_neg, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat, zero_sub]
  rw [hcf_n] at hcf
  have hnorm_t : Tendsto (fun n ↦ ‖S n‖) atTop (𝓝 ‖Y‖) :=
    (continuous_norm.tendsto Y).comp hS_tend
  have hcf_lim : Tendsto
      (fun n ↦ Complex.exp (Complex.ofReal (-(‖S n‖ ^ 2 * u ^ 2 / 2)))) atTop
      (𝓝 (Complex.exp (Complex.ofReal (-(‖Y‖ ^ 2 * u ^ 2 / 2))))) :=
    (Complex.continuous_exp.tendsto _).comp <|
      (Complex.continuous_ofReal.tendsto _).comp <|
        (((hnorm_t.pow 2).mul_const (u ^ 2)).div_const 2).neg
  have heq := tendsto_nhds_unique hcf hcf_lim
  change charFun (P.map ⇑Y) u = charFun (gaussianReal 0 (‖Y‖₊ ^ 2)) u
  rw [heq, charFun_gaussianReal]
  simp only [ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
    ofReal_neg, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat, zero_sub]

private lemma hasLaw_inner_hilbertWienerSeriesL2 (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) (x : X) :
    HasLaw (fun ω ↦ ⟪(hilbertWienerSeriesL2 hβ e T g) ω, x⟫_ℝ)
      (gaussianReal 0 (‖(innerSL ℝ x).compLpL 2 P (hilbertWienerSeriesL2 hβ e T g)‖₊ ^ 2)) P := by
  have := hβ.isProbabilityMeasure
  let I : ℕ → Lp ℝ 2 P := fun j ↦
    (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j)
  let u : ℕ → Lp ℝ 2 P := fun j ↦ ⟪x, e j⟫_ℝ • I j
  let Y : Lp ℝ 2 P := (innerSL ℝ x).compLpL 2 P (hilbertWienerSeriesL2 hβ e T g)
  let S : ℕ → Lp ℝ 2 P := fun N ↦ ∑ j ∈ Finset.range N, u j
  have hS_tend : Tendsto S atTop (𝓝 Y) :=
    (hasSum_innerSL_hilbertWienerSeriesL2 hβ he T hg x).tendsto_sum_nat
  have hS_gauss (N : ℕ) : HasGaussianLaw (S N) P := by
    let XN : Finset.range N → Ω → ℝ := fun j ω ↦ ⟪x, e j.1⟫_ℝ * I j.1 ω
    have hind : iIndepFun XN P :=
      ((hβ.iIndepFun_wienerIntegralL2 T g).precomp Subtype.val_injective).comp
        (fun j r ↦ ⟪x, e j.1⟫_ℝ * r) (fun _ ↦ measurable_const_mul _)
    have hgN : ∀ j : Finset.range N, HasGaussianLaw (XN j) P := fun j ↦
      ((hβ.isPreBrownian j.1).hasGaussianLaw_wienerIntegralL2 T (g j.1)).fun_smul ⟪x, e j.1⟫_ℝ
    refine (hind.hasGaussianLaw_fun_sum hgN).congr ?_
    have hcoe_sum := Lp.coeFn_finsetSum (Finset.range N) u
    have hcoe_terms : ∀ j ∈ Finset.range N, ∀ᵐ ω ∂P, u j ω = ⟪x, e j⟫_ℝ * I j ω := fun j _ ↦ by
      filter_upwards [Lp.coeFn_smul ⟪x, e j⟫_ℝ (I j)] with ω hω
      simpa using hω
    filter_upwards [hcoe_sum,
      (ae_ball_iff (Finset.range N).countable_toSet).2 hcoe_terms] with ω h1 h2
    rw [h1, Finset.sum_apply, ← Finset.sum_attach (Finset.range N)]
    exact Finset.sum_congr rfl fun j _ ↦ (h2 j.1 j.2).symm
  have hS_mean (N : ℕ) : ∫ ω, S N ω ∂P = 0 := by
    have hae : ⇑(S N) =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range N, u j ω := by
      filter_upwards [Lp.coeFn_finsetSum (Finset.range N) u] with ω hω
      rw [hω, Finset.sum_apply]
    rw [integral_congr_ae hae,
      integral_finsetSum _ fun j _ ↦ (Lp.memLp (u j)).integrable one_le_two]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have huj : ∫ ω, u j ω ∂P = ⟪x, e j⟫_ℝ * ∫ ω, I j ω ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ⟪x, e j⟫_ℝ (I j)] with ω hω
      simpa using hω
    rw [huj, (hβ.isPreBrownian j).integral_wienerIntegralL2_eq_zero, mul_zero]
  have hS_var (N : ℕ) : Var[S N; P] = ‖S N‖ ^ 2 := by
    rw [variance_eq_sub (Lp.memLp (S N)), hS_mean N, zero_pow two_ne_zero, sub_zero,
      ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  have hlawY := hasLaw_limit_gaussianReal_zero hS_tend hS_gauss hS_mean hS_var
  refine hlawY.congr ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (innerSL ℝ x)
    (hilbertWienerSeriesL2 hβ e T g)] with ω hω
  simpa [Y, innerSL_apply_apply, real_inner_comm] using hω.symm

end HilbertWienerSeriesComplete

/-! ### Gaussian law and centered covariance operator on separable real Hilbert spaces -/

section HilbertBorelCovariance

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Translation invariance of `centeredCovarianceOperator` for `hilbertWienerSeriesL2`. -/
theorem centeredCovarianceOperator_const_add_hilbertWienerSeriesL2
    (hβ : IsIndepBrownianFamily β P) (m : X) (e : ℕ → X) (T : ℝ≥0)
    (g : ℕ → Lp ℝ 2 (timeMeasure T)) :
    centeredCovarianceOperator (P.map (fun ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω)) =
      centeredCovarianceOperator (P.map (hilbertWienerSeriesL2 hβ e T g)) := by
  have := hβ.isProbabilityMeasure
  let Z := hilbertWienerSeriesL2 hβ e T g
  have hshift : AEMeasurable (fun z : X ↦ m + z) (P.map Z) :=
    (continuous_const.add continuous_id).measurable.aemeasurable
  have hmap : P.map (fun ω ↦ m + Z ω) = (P.map Z).map (fun z ↦ m + z) :=
    (AEMeasurable.map_map_of_aemeasurable hshift (Lp.stronglyMeasurable Z).aemeasurable).symm
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff (Lp.stronglyMeasurable Z).aemeasurable).mpr this
  rw [hmap, centeredCovarianceOperator_eq_iff, covarianceBilin_map_const_add]

end HilbertBorelCovariance

section HilbertGaussianLaw

variable {Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Hilbert-space Gaussian law of `m + hilbertWienerSeriesL2`**:
on a separable real Hilbert space `X`, for any `m : X`, orthonormal `e : ℕ → X`, and
`g : ℕ → Lp ℝ 2 (timeMeasure T)` with `Summable (fun j ↦ ‖g j‖ ^ 2)`,
`ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω` has `ProbabilityTheory.HasGaussianLaw` under `P`. -/
theorem hasGaussianLaw_const_add_hilbertWienerSeriesL2 (hβ : IsIndepBrownianFamily β P) (m : X)
    {e : ℕ → X} (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    HasGaussianLaw (fun ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω) P := by
  have := hβ.isProbabilityMeasure
  let Z := hilbertWienerSeriesL2 hβ e T g
  let W : Ω → X := fun ω ↦ m + Z ω
  have hW_meas : AEMeasurable W P :=
    aemeasurable_const.add (Lp.stronglyMeasurable Z).aemeasurable
  rw [hasGaussianLaw_iff_charFun_map_eq hW_meas]
  intro x
  have hlaw_shift : HasGaussianLaw (fun ω ↦ ⟪W ω, x⟫_ℝ) P := by
    have hlaw0 := gaussianReal_add_const (hasLaw_inner_hilbertWienerSeriesL2 hβ he T hg x)
      ⟪m, x⟫_ℝ
    refine hlaw0.hasGaussianLaw.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [W]
    rw [inner_add_left, add_comm]
  rw [charFun_map_eq_charFun_map_inner_one hW_meas x, hlaw_shift.charFun_map_eq 1]
  have hpt : (fun ω ↦ ⟪(1 : ℝ), ⟪W ω, x⟫_ℝ⟫_ℝ) = fun ω ↦ ⟪x, W ω⟫_ℝ := by
    ext ω
    simp [RCLike.inner_apply, real_inner_comm]
  rw [hpt]

/-- **Centered Hilbert-space Gaussian law of `hilbertWienerSeriesL2`**. -/
theorem hasGaussianLaw_hilbertWienerSeriesL2 (hβ : IsIndepBrownianFamily β P) {e : ℕ → X}
    (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) :
    HasGaussianLaw (hilbertWienerSeriesL2 hβ e T g) P := by
  simpa only [zero_add] using
    hasGaussianLaw_const_add_hilbertWienerSeriesL2 hβ (0 : X) he T hg

/-- Mean of the pushforward law `P.map (fun ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω)` equals
`m`. -/
@[simp]
theorem integral_id_map_const_add_hilbertWienerSeriesL2 (hβ : IsIndepBrownianFamily β P) (m : X)
    (e : ℕ → X) (T : ℝ≥0) (g : ℕ → Lp ℝ 2 (timeMeasure T)) :
    ∫ z, z ∂(P.map (fun ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω)) = m := by
  have := hβ.isProbabilityMeasure
  have hmeas : AEMeasurable (fun ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω) P :=
    aemeasurable_const.add (Lp.stronglyMeasurable _).aemeasurable
  change ∫ z, id z ∂(P.map (fun ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω)) = m
  rw [integral_map hmeas aestronglyMeasurable_id, Function.id_def,
    integral_const_add_hilbertWienerSeriesL2]

/-- **Centered covariance operator quadratic/bilinear expansion of `hilbertWienerSeriesL2`**. -/
theorem inner_centeredCovarianceOperator_hilbertWienerSeriesL2 (hβ : IsIndepBrownianFamily β P)
    {e : ℕ → X} (he : Orthonormal ℝ e) (T : ℝ≥0) {g : ℕ → Lp ℝ 2 (timeMeasure T)}
    (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) (x y : X) :
    ⟪centeredCovarianceOperator (P.map (hilbertWienerSeriesL2 hβ e T g)) x, y⟫_ℝ =
      ∑' j : ℕ, ‖g j‖ ^ 2 * ⟪e j, x⟫_ℝ * ⟪e j, y⟫_ℝ := by
  have := hβ.isProbabilityMeasure
  let Z := hilbertWienerSeriesL2 hβ e T g
  let μ := P.map Z
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (Lp.stronglyMeasurable Z).aemeasurable).mpr this
  have hμ_lp : MemLp (id : X → X) 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id (Lp.stronglyMeasurable Z).aemeasurable).mpr
      (Lp.memLp Z)
  rw [inner_centeredCovarianceOperator, covarianceBilin_apply_eq_cov hμ_lp,
    covariance_map (by fun_prop) (by fun_prop) (Lp.stronglyMeasurable Z).aemeasurable]
  let Yx : Lp ℝ 2 P := (innerSL ℝ x).compLpL 2 P Z
  let Yy : Lp ℝ 2 P := (innerSL ℝ y).compLpL 2 P Z
  have hmean_zero (w : X) : ∫ ω, ⟪w, Z ω⟫_ℝ ∂P = 0 := by
    change ∫ ω, innerSL ℝ w (Z ω) ∂P = 0
    rw [(innerSL ℝ w).integral_comp_comm ((Lp.memLp Z).integrable one_le_two),
      integral_hilbertWienerSeriesL2_eq_zero, map_zero]
  have hcov_inner : cov[fun ω ↦ ⟪x, Z ω⟫_ℝ, fun ω ↦ ⟪y, Z ω⟫_ℝ; P] = ⟪Yx, Yy⟫_ℝ := by
    have hZx : MemLp (fun ω ↦ ⟪x, Z ω⟫_ℝ) 2 P := (innerSL ℝ x).comp_memLp' (Lp.memLp Z)
    have hZy : MemLp (fun ω ↦ ⟪y, Z ω⟫_ℝ) 2 P := (innerSL ℝ y).comp_memLp' (Lp.memLp Z)
    rw [covariance_eq_sub hZx hZy, hmean_zero x, hmean_zero y, mul_zero, sub_zero, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (innerSL ℝ x) Z,
      ContinuousLinearMap.coeFn_compLpL (innerSL ℝ y) Z] with ω hx hy
    rw [hx, hy]
    simp [innerSL_apply_apply, RCLike.inner_apply, mul_comm]
  rw [Function.comp_def, Function.comp_def, hcov_inner]
  let I : ℕ → Lp ℝ 2 P := fun j ↦
    (hβ.isBrownian j).toIsPreBrownianReal.wienerIntegralL2 T (g j)
  have hhas_x := hasSum_innerSL_hilbertWienerSeriesL2 hβ he T hg x
  have hhas_y := hasSum_innerSL_hilbertWienerSeriesL2 hβ he T hg y
  have hIy (j : ℕ) : ⟪I j, Yy⟫_ℝ = ⟪y, e j⟫_ℝ * ‖g j‖ ^ 2 := by
    have h1 := (innerSL ℝ (I j)).hasSum hhas_y
    dsimp only [innerSL_apply_apply] at h1
    have h2 : HasSum (fun k : ℕ ↦ ⟪I j, ⟪y, e k⟫_ℝ • I k⟫_ℝ) (⟪y, e j⟫_ℝ * ‖g j‖ ^ 2) := by
      convert hasSum_single j (fun k hkj ↦ ?_)
      · rw [inner_smul_right, real_inner_self_eq_norm_sq,
          (hβ.isPreBrownian j).norm_wienerIntegralL2]
      · rw [inner_smul_right, hβ.inner_wienerIntegralL2_eq_zero_of_ne T (g j) (g k) hkj.symm,
          mul_zero]
    exact h1.unique h2
  have hpair : HasSum (fun j : ℕ ↦ ‖g j‖ ^ 2 * ⟪e j, x⟫_ℝ * ⟪e j, y⟫_ℝ) ⟪Yx, Yy⟫_ℝ := by
    have h := (innerSL ℝ Yy).hasSum hhas_x
    dsimp only [innerSL_apply_apply] at h
    rw [real_inner_comm] at h
    refine h.congr_fun fun j ↦ ?_
    change ‖g j‖ ^ 2 * ⟪e j, x⟫_ℝ * ⟪e j, y⟫_ℝ = ⟪Yy, ⟪x, e j⟫_ℝ • I j⟫_ℝ
    rw [inner_smul_right, real_inner_comm (I j) Yy, hIy j,
      real_inner_comm (e j) x, real_inner_comm (e j) y]
    ring
  exact hpair.tsum_eq.symm

/-- **Centered covariance operator expansion of `m + hilbertWienerSeriesL2`**: for `μ := P.map
(fun ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω)` and
any `x y : X`,
`⟪centeredCovarianceOperator μ x, y⟫_ℝ = ∑' j, ‖g j‖ ^ 2 * ⟪e j, x⟫_ℝ * ⟪e j, y⟫_ℝ`. -/
theorem inner_centeredCovarianceOperator_const_add_hilbertWienerSeriesL2
    (hβ : IsIndepBrownianFamily β P) (m : X) {e : ℕ → X} (he : Orthonormal ℝ e) (T : ℝ≥0)
    {g : ℕ → Lp ℝ 2 (timeMeasure T)} (hg : Summable fun j : ℕ ↦ ‖g j‖ ^ 2) (x y : X) :
    ⟪centeredCovarianceOperator
      (P.map (fun ω ↦ m + (hilbertWienerSeriesL2 hβ e T g) ω)) x, y⟫_ℝ =
      ∑' j : ℕ, ‖g j‖ ^ 2 * ⟪e j, x⟫_ℝ * ⟪e j, y⟫_ℝ := by
  rw [centeredCovarianceOperator_const_add_hilbertWienerSeriesL2,
    inner_centeredCovarianceOperator_hilbertWienerSeriesL2 hβ he T hg x y]

end HilbertGaussianLaw

end Papers.arxiv_2201_09411
