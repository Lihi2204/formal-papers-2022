module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhriti Ranjan Dolai, M. krishna,
   "Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
   disorder", arXiv:2204.08660, https://arxiv.org/abs/2204.08660. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Regularity of measures and distribution functions from Stieltjes transform bounds

This module proves regularity criteria for a finite Borel measure on `ℝ` and its density from
upper-half-plane bounds on the imaginary part of its Stieltjes (resolvent) transform
`F(z) = ∫ x, (x - z)⁻¹ ∂μ`.

Given `ε > 0` and `E : ℝ`, the Poisson-regularized density approximation is
`u ε E = π⁻¹ * (resolventTransform μ (E + ε * i)).im`. Because `resolventTransform μ` is
holomorphic on the open upper half-plane, `u ε` is smooth on `ℝ` and its `k`-th derivative in `E`
equals `π⁻¹ * (iteratedDeriv k (resolventTransform μ) (E + ε * i)).im`.

When the derivatives of `u ε` through order `m - 1` are uniformly bounded on `[a, b]` and the
`(m - 1)`-st derivatives are equicontinuous on `[a, b]`, Arzelà–Ascoli and Stieltjes inversion
yield a `C^m` cumulative distribution function `E ↦ μ.real (Set.Iic E)` on `[a, b]`. Moreover,
because `∫_a^b u ε ≤ μ(ℝ)` uniformly in `ε > 0`, a uniform bound on the `m`-th derivative alone
controls all intermediate derivatives through order `m - 1` via mean-value interpolation on
`[a, b]`. This recovers both the `m = 0` essential bound and the `m ≥ 1` higher regularity of the
density and distribution function, formalized in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2204_08660.stieltjesDensityApprox`: Poisson-regularized density approximation
  `E ↦ π⁻¹ * (resolventTransform μ (E + ε * i)).im`.
* `Papers.arxiv_2204_08660.iteratedDeriv_stieltjesDensityApprox`: compatibility of real
  differentiation along horizontal slices with complex derivatives of the resolvent transform.
* `Papers.arxiv_2204_08660.contDiffOn_cdf_of_equicontinuous_im_resolventTransform`:
  Arzelà–Ascoli criterion showing `ContDiffOn ℝ m (fun E ↦ μ.real (Set.Iic E)) (Set.Icc a b)`.
* `Papers.arxiv_2204_08660.bounded_density_of_im_resolventTransform_bounded`: essential upper
  bound `f ≤ M / π` a.e. on `[a, b]` from a uniform imaginary-part bound (`m = 0`).
* `Papers.arxiv_2204_08660.density_contDiff_and_cdf_contDiff_of_im_iteratedDeriv_bounded`:
  existence of a `C^{m-1}` representative with `(M / π)`-Lipschitz `(m - 1)`-st derivative on
  `[a, b]` and `C^m` cumulative distribution function (`m ≥ 1`).

## Source correspondence

Formalizes Lemma 2.2 of Dhriti Ranjan Dolai and M. Krishna,
*Smoothness of integrated density of states of the Anderson model on Bethe lattice in high
disorder*, `arXiv:2204.08660` (version `v1`), together with the supporting Arzelà–Ascoli
regularity theorem for Stieltjes transforms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08660

open MeasureTheory Complex Filter Set Topology
open scoped BoundedContinuousFunction ContDiff Nat NNReal

/-! ### Poisson-regularized density approximation and holomorphicity -/

/-- The Poisson-regularized density approximation of a measure `μ` on `ℝ` at height `ε` and
energy `E`, given by `π⁻¹ * (resolventTransform μ (E + ε * i)).im`. -/
def stieltjesDensityApprox (μ : Measure ℝ) (ε E : ℝ) : ℝ :=
  Real.pi⁻¹ * (resolventTransform μ ((E : ℂ) + ε * I)).im

lemma stieltjesDensityApprox_def (μ : Measure ℝ) :
    stieltjesDensityApprox μ =
      fun ε E : ℝ ↦ Real.pi⁻¹ * (resolventTransform μ ((E : ℂ) + ε * I)).im := by rfl

@[simp, grind =]
theorem stieltjesDensityApprox_apply (μ : Measure ℝ) (ε E : ℝ) :
    stieltjesDensityApprox μ ε E =
      Real.pi⁻¹ * (resolventTransform μ ((E : ℂ) + ε * I)).im := by rfl

private lemma notMem_image_algebraMap_of_im_pos (μ : Measure ℝ) {z : ℂ} (hz : 0 < z.im) :
    z ∉ algebraMap ℝ ℂ '' μ.support := by
  rintro ⟨x, _, hxz⟩
  have him : (0 : ℝ) = z.im := by
    simpa only [Complex.coe_algebraMap, Complex.ofReal_im] using congrArg Complex.im hxz
  linarith

/-- The resolvent transform of any finite measure on `ℝ` is complex-analytic on the open upper
half-plane. -/
theorem analyticOnNhd_resolventTransform_upperHalfPlane (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (resolventTransform μ) UpperHalfPlane.upperHalfPlaneSet :=
  (analyticOnNhd_iff_differentiableOn UpperHalfPlane.isOpen_upperHalfPlaneSet).2 fun z hz ↦
    (hasDerivAt_resolventTransform z
      (notMem_image_algebraMap_of_im_pos μ hz)).differentiableAt.differentiableWithinAt

/-- The resolvent transform of any finite measure on `ℝ` is complex-`C^∞` on the open upper
half-plane. -/
theorem contDiffOn_resolventTransform_upperHalfPlane (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ContDiffOn ℂ ∞ (resolventTransform μ) UpperHalfPlane.upperHalfPlaneSet :=
  (analyticOnNhd_resolventTransform_upperHalfPlane μ).differentiableOn.contDiffOn
    UpperHalfPlane.isOpen_upperHalfPlaneSet

private lemma contDiff_resolventTransform_slice (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ resolventTransform μ ((t : ℂ) + ε * I)) := by
  have hCD := (contDiffOn_resolventTransform_upperHalfPlane μ).restrict_scalars ℝ
  refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
  have ht : (t : ℂ) + ε * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((t : ℂ) + ε * I).im; simpa using hε
  exact (hCD.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds ht)).comp t
    (((Complex.ofRealCLM.contDiff).add contDiff_const).contDiffAt)

/-- For `ε > 0`, the Poisson-regularized density approximation `E ↦ stieltjesDensityApprox μ ε E`
is smooth on `ℝ`. -/
theorem contDiff_stieltjesDensityApprox (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (stieltjesDensityApprox μ ε) := by
  rw [stieltjesDensityApprox_def]
  exact (contDiff_const (c := Real.pi⁻¹)).mul
    (Complex.imCLM.contDiff.comp (contDiff_resolventTransform_slice μ hε))

private lemma iteratedDeriv_holomorphic_slice {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet) {ε : ℝ} (hε : 0 < ε) :
    ∀ k E, iteratedDeriv k (fun t : ℝ ↦ F ((t : ℂ) + ε * I)) E =
      iteratedDeriv k F ((E : ℂ) + ε * I) := by
  have hk_diff : ∀ k, DifferentiableOn ℂ (iteratedDeriv k F) UpperHalfPlane.upperHalfPlaneSet := by
    intro k; induction k with
    | zero => exact hF
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet
  intro k; induction k with
  | zero => intro E; simp
  | succ k ih =>
    intro E
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show
      iteratedDeriv k (fun t : ℝ ↦ F ((t : ℂ) + ε * I)) =
        fun t : ℝ ↦ iteratedDeriv k F ((t : ℂ) + ε * I) from funext ih]
    have hz : (E : ℂ) + ε * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < ((E : ℂ) + ε * I).im; simpa using hε
    have hhas : HasDerivAt (iteratedDeriv k F)
        (deriv (iteratedDeriv k F) ((E : ℂ) + ε * I)) ((E : ℂ) + ε * I) :=
      ((hk_diff k).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + ε * I) 1 E := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := E)).add_const ((ε : ℂ) * I)
    have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv k F ((t : ℂ) + ε * I))
        (deriv (iteratedDeriv k F) ((E : ℂ) + ε * I)) E := by
      simpa [Function.comp_def, one_smul] using
        ((hhas.hasFDerivAt.restrictScalars ℝ).comp E hline.hasFDerivAt).hasDerivAt
    exact hcomp.deriv

/-- Real iterated differentiation along horizontal lines `E ↦ resolventTransform μ (E + ε * i)`
agrees with the complex iterated derivative of `resolventTransform μ`. -/
theorem iteratedDeriv_resolventTransform_slice (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (E : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ resolventTransform μ ((t : ℂ) + ε * I)) E =
      iteratedDeriv k (resolventTransform μ) ((E : ℂ) + ε * I) :=
  iteratedDeriv_holomorphic_slice
    (analyticOnNhd_resolventTransform_upperHalfPlane μ).differentiableOn hε k E

private lemma iteratedDeriv_im_comp {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ∀ k E, iteratedDeriv k (fun t : ℝ ↦ (g t).im) E = (iteratedDeriv k g E).im := by
  intro k; induction k with
  | zero => intro E; simp
  | succ k ih =>
    intro E
    rw [iteratedDeriv_succ, iteratedDeriv_succ, show
      iteratedDeriv k (fun t : ℝ ↦ (g t).im) = fun t : ℝ ↦ (iteratedDeriv k g t).im from funext ih]
    have hk_lt : (k : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
    have hdiff : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g E) E := by
      rw [iteratedDeriv_succ]; exact (hg.differentiable_iteratedDeriv k hk_lt E).hasDerivAt
    have him : HasDerivAt (fun t : ℝ ↦ (iteratedDeriv k g t).im)
        (deriv (iteratedDeriv k g) E).im E := by
      simpa only [Complex.imCLM_apply, Function.comp_def, iteratedDeriv_succ] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt E hdiff
    exact him.deriv

/-- For `ε > 0`, the `k`-th real derivative in `E` of `stieltjesDensityApprox μ ε` equals
`π⁻¹ * (iteratedDeriv k (resolventTransform μ) (E + ε * i)).im`. -/
theorem iteratedDeriv_stieltjesDensityApprox (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (E : ℝ) :
    iteratedDeriv k (stieltjesDensityApprox μ ε) E =
      Real.pi⁻¹ * (iteratedDeriv k (resolventTransform μ) ((E : ℂ) + ε * I)).im := by
  rw [stieltjesDensityApprox_def, iteratedDeriv_const_mul_field,
    iteratedDeriv_im_comp (contDiff_resolventTransform_slice μ hε) k E,
    iteratedDeriv_resolventTransform_slice μ hε k E]

private lemma stieltjesDensityApprox_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (E : ℝ) :
    0 ≤ stieltjesDensityApprox μ ε E := by
  rw [stieltjesDensityApprox_apply, im_resolventTransform]
  exact mul_nonneg (inv_nonneg.2 Real.pi_pos.le)
    (integral_nonneg fun x ↦ div_nonneg (by simpa using hε.le) (by positivity))

private lemma intervalIntegral_stieltjesDensityApprox_le (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b ε : ℝ) :
    ∫ E in a..b, stieltjesDensityApprox μ ε E ≤ μ.real Set.univ := by
  simp_rw [stieltjesDensityApprox_apply]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_im_resolventTransform,
    ← integral_const_mul]
  have hi : Integrable (fun t ↦ Real.pi⁻¹ *
      (Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε))) μ := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos Real.pi_pos, inv_mul_le_iff₀ Real.pi_pos,
      mul_one, abs_le]
    constructor <;> linarith [Real.arctan_lt_pi_div_two ((b - t) / ε),
      Real.neg_pi_div_two_lt_arctan ((b - t) / ε),
      Real.arctan_lt_pi_div_two ((a - t) / ε), Real.neg_pi_div_two_lt_arctan ((a - t) / ε)]
  calc
    ∫ t, Real.pi⁻¹ * (Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)) ∂μ
      ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hi (integrable_const 1) fun t ↦ by
        rw [← div_eq_inv_mul, div_le_one Real.pi_pos]
        linarith [Real.arctan_lt_pi_div_two ((b - t) / ε),
          Real.neg_pi_div_two_lt_arctan ((a - t) / ε)]
    _ = μ.real Set.univ := by simp

private lemma atom_zero_of_im_resolventTransform_bounded {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b M : ℝ} (hbound : ∀ ε : ℝ, 0 < ε → ∀ E ∈ Set.Icc a b,
      |(resolventTransform μ ((E : ℂ) + ε * I)).im| ≤ M)
    {E : ℝ} (hE : E ∈ Set.Icc a b) : μ.real {E} = 0 := by
  have hmul : Tendsto (fun η : ℝ ↦ η * (resolventTransform μ ((E : ℂ) + η * I)).im)
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun η : ℝ ↦ η * M) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hid.mul_const M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hnn := stieltjesDensityApprox_nonneg μ hη E; rw [stieltjesDensityApprox_apply] at hnn
      exact mul_nonneg hη.le ((mul_nonneg_iff_of_pos_left (inv_pos.2 Real.pi_pos)).1 hnn)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact mul_le_mul_of_nonneg_left (abs_le.1 (hbound η hη E hE)).2 hη.le
  exact tendsto_nhds_unique (tendsto_mul_im_resolventTransform E) hmul

private lemma integrable_of_withDensity_ofReal {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) : Integrable f volume := by
  refine ⟨hf_meas, ?_⟩
  have hlin : ∫⁻ x, ‖f x‖ₑ ∂volume = μ Set.univ := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg x)]
  rw [hasFiniteIntegral_iff_eNorm, hlin]; exact measure_lt_top μ Set.univ

private lemma measureReal_Ioc_eq_intervalIntegral_of_withDensity {μ : Measure ℝ}
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) {c d : ℝ} (hcd : c ≤ d) :
    μ.real (Set.Ioc c d) = ∫ x in c..d, f x := by
  rw [intervalIntegral.integral_of_le hcd, hμ, withDensity_real_apply_eq_integral]
  · exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ENNReal.toReal_ofReal (hf_nonneg x)
  · exact (hf_meas.aemeasurable.ennreal_ofReal).restrict
  · exact ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top
  · exact measurableSet_Ioc.nullMeasurableSet

/-! ### Mean-value interpolation on a compact interval -/

private def interpBound (C₀ : ℝ) : ℕ → ℝ → ℝ
  | 0, δ => C₀ / δ
  | k + 1, δ => (4 / δ) * interpBound C₀ k (δ / 4)

private lemma interpBound_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∀ k {δ : ℝ}, 0 < δ → 0 ≤ interpBound C₀ k δ
  | 0, _, hδ => div_nonneg hC₀ hδ.le
  | k + 1, δ, hδ => mul_nonneg (by positivity) (interpBound_nonneg hC₀ k (by positivity))

private lemma exists_le_avg_on_Icc {g : ℝ → ℝ} {u v C₀ : ℝ} (huv : u < v)
    (hg : ContinuousOn (fun t ↦ |g t|) (Set.Icc u v)) (hint : ∫ t in u..v, |g t| ≤ C₀) :
    ∃ x₀ ∈ Set.Icc u v, |g x₀| ≤ C₀ / (v - u) := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨u, left_mem_Icc.mpr huv.le⟩ hg
  refine ⟨x₀, hx₀, (le_div_iff₀ (sub_pos.mpr huv)).2 ?_⟩
  calc |g x₀| * (v - u) = ∫ _ in u..v, |g x₀| := by simp [smul_eq_mul, mul_comm]
    _ ≤ ∫ t in u..v, |g t| := intervalIntegral.integral_mono_on huv.le intervalIntegrable_const
        (hg.intervalIntegrable_of_Icc huv.le) fun t ht ↦ hmin ht
    _ ≤ C₀ := hint

private lemma subinterval_of_mem_Icc {a b x δ : ℝ}
    (hx : x ∈ Set.Icc a b) (hδ0 : 0 < δ) (hδ : δ ≤ (b - a) / 2) :
    ∃ u v : ℝ, u < v ∧ v - u = δ ∧ x ∈ Set.Icc u v ∧ Set.Icc u v ⊆ Set.Icc a b := by
  by_cases hxb : x + δ ≤ b
  · exact ⟨x, x + δ, by linarith, by ring, ⟨le_rfl, by linarith⟩,
      fun t ht ↦ ⟨hx.1.trans ht.1, ht.2.trans hxb⟩⟩
  · exact ⟨x - δ, x, by linarith, by ring, ⟨by linarith, le_rfl⟩,
      fun t ht ↦ ⟨(by linarith : a ≤ x - δ).trans ht.1, ht.2.trans hx.2⟩⟩

private lemma abs_le_interpBound_zero {g : ℝ → ℝ} {a b C₀ δ M₁ : ℝ} (hab : a < b)
    (hδ0 : 0 < δ) (hδ : δ ≤ (b - a) / 2) (hg : ContDiff ℝ 1 g)
    (hint : ∫ x in a..b, |g x| ≤ C₀)
    (hM₁ : ∀ x ∈ Set.Icc a b, |deriv g x| ≤ M₁) (hM₁0 : 0 ≤ M₁) :
    ∀ x ∈ Set.Icc a b, |g x| ≤ interpBound C₀ 0 δ + δ * M₁ := by
  intro x hx; obtain ⟨u, v, huv, hvu, hxuv, huvab⟩ := subinterval_of_mem_Icc hx hδ0 hδ
  have hint_uv : ∫ t in u..v, |g t| ≤ C₀ := by
    have hle1 : ∫ t in u..v, |g t| ≤ ∫ t in a..b, |g t| := by
      rw [intervalIntegral.integral_of_le huv.le, intervalIntegral.integral_of_le hab.le]
      exact setIntegral_mono_set
        (hg.continuous.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun t ↦ abs_nonneg (g t))
        (Eventually.of_forall (Set.Ioc_subset_Ioc (huvab (left_mem_Icc.mpr huv.le)).1
          (huvab (right_mem_Icc.mpr huv.le)).2))
    exact hle1.trans hint
  obtain ⟨x₀, hx₀, hgx₀⟩ := exists_le_avg_on_Icc huv hg.continuous.abs.continuousOn hint_uv
  rw [hvu] at hgx₀
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ ↦ (hg.differentiable (by norm_num) y).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy ↦ by simpa [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] using hM₁ y hy)
    (huvab hx₀) hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hdist : |x - x₀| ≤ δ := by
    rw [← hvu, abs_le]; constructor <;> linarith [hxuv.1, hxuv.2, hx₀.1, hx₀.2]
  have hdiff : |g x - g x₀| ≤ δ * M₁ :=
    hmv.trans (by rw [mul_comm M₁]; exact mul_le_mul_of_nonneg_right hdist hM₁0)
  have htri : |g x| ≤ |g x₀| + |g x - g x₀| := by
    simpa [add_sub_cancel] using abs_add_le (g x₀) (g x - g x₀)
  change |g x| ≤ C₀ / δ + δ * M₁; linarith

private lemma abs_iteratedDeriv_succ_le_of_step {h : ℝ → ℝ} {a b δ M₀ M₂ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ (b - a) / 2) (hh : ContDiff ℝ 2 h)
    (hM₀ : ∀ x ∈ Set.Icc a b, |h x| ≤ M₀)
    (hM₂ : ∀ x ∈ Set.Icc a b, |iteratedDeriv 2 h x| ≤ M₂) :
    ∀ x ∈ Set.Icc a b, |deriv h x| ≤ (2 / δ) * M₀ + (δ / 2) * M₂ := by
  intro x hx
  have hstep : ∃ y ∈ Set.Icc a b, |y - x| = δ := by
    by_cases hxb : x + δ ≤ b
    · exact ⟨x + δ, ⟨by linarith [hx.1], hxb⟩, by rw [add_sub_cancel_left, abs_of_pos hδ0]⟩
    · refine ⟨x - δ, ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
  obtain ⟨y, hy, hyx⟩ := hstep
  have htay : |h y - (h x + deriv h x * (y - x))| ≤ M₂ * δ ^ 2 / 2 := by
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := h) (n := 1) (M := M₂)
      (x₀ := x) (x := y) (fun t _ ↦ hh.contDiffAt)
      (fun t ht ↦ hM₂ t (uIcc_subset_Icc hx hy (uIoo_subset_uIcc_self ht)))
    simpa [Nat.factorial, taylorWithinEval_succ, taylor_within_zero_eval, iteratedDeriv_one,
      mul_comm, hyx] using hrem
  have hmul : δ * |deriv h x| ≤ 2 * M₀ + M₂ * δ ^ 2 / 2 := by
    have hid : deriv h x * (y - x) = -(h y - (h x + deriv h x * (y - x))) + h y - h x := by ring
    have h1 : |deriv h x * (y - x)| ≤ |h y - (h x + deriv h x * (y - x))| + |h y| + |h x| := by
      calc |deriv h x * (y - x)| = |-(h y - (h x + deriv h x * (y - x))) + h y - h x| :=
            congrArg abs hid
        _ ≤ |-(h y - (h x + deriv h x * (y - x))) + h y| + |h x| := abs_sub _ _
        _ ≤ |-(h y - (h x + deriv h x * (y - x)))| + |h y| + |h x| := by
            gcongr; exact abs_add_le _ _
        _ = _ := by rw [abs_neg]
    rw [abs_mul, hyx, mul_comm _ δ] at h1; linarith [hM₀ y hy, hM₀ x hx]
  have hdiv := div_le_div_of_nonneg_right hmul hδ0.le; rw [mul_div_cancel_left₀ _ hδ0.ne'] at hdiv
  exact hdiv.trans_eq (by field_simp)

private lemma iteratedDeriv_add_eq {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (j k : ℕ) (f : 𝕜 → F) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (j + k) f := by
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private lemma abs_iteratedDeriv_le_interpBound {a b C₀ : ℝ} (hab : a < b) :
    ∀ k m : ℕ, k < m → ∀ {δ : ℝ}, 0 < δ → δ ≤ (b - a) / 2 →
      ∀ {g : ℝ → ℝ}, ContDiff ℝ m g → (∫ x in a..b, |g x| ≤ C₀) →
      ∀ {M' : ℝ}, 0 ≤ M' → (∀ x ∈ Set.Icc a b, |iteratedDeriv (k + 1) g x| ≤ M') →
      ∀ x ∈ Set.Icc a b, |iteratedDeriv k g x| ≤ interpBound C₀ k δ + δ * M' := by
  intro k; induction k with
  | zero =>
    intro m hm δ hδ0 hδ g hg hint M' hM'0 hM' x hx; rw [iteratedDeriv_zero]
    exact abs_le_interpBound_zero hab hδ0 hδ (hg.of_le (by exact_mod_cast hm)) hint
      (fun y hy ↦ by simpa [iteratedDeriv_one] using hM' y hy) hM'0 x hx
  | succ k ih =>
    intro m hm δ hδ0 hδ g hg hint M' hM'0 hM' x hx
    let S : ℝ := sSup ((fun y ↦ |iteratedDeriv (k + 1) g y|) '' Set.Icc a b)
    have hne : ((fun y ↦ |iteratedDeriv (k + 1) g y|) '' Set.Icc a b).Nonempty :=
      ⟨_, a, left_mem_Icc.mpr hab.le, rfl⟩
    have hbdd : BddAbove ((fun y ↦ |iteratedDeriv (k + 1) g y|) '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn
        (hg.continuous_iteratedDeriv (k + 1) (by exact_mod_cast hm.le)).abs.continuousOn).bddAbove
    have hS_bound : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) g y| ≤ S :=
      fun y hy ↦ le_csSup hbdd ⟨y, hy, rfl⟩
    have hk_bound := ih m (by omega) (δ := δ / 4) (by positivity) (by linarith) hg hint
      ((abs_nonneg _).trans (hS_bound a (left_mem_Icc.mpr hab.le))) hS_bound
    have hh2 : ContDiff ℝ 2 (iteratedDeriv k g) := by
      change ContDiff ℝ (2 : ℕ) (iteratedDeriv k g); rw [contDiff_nat_iff_iteratedDeriv]
      constructor <;> intro j hj <;> rw [iteratedDeriv_add_eq]
      · exact hg.continuous_iteratedDeriv _ (by exact_mod_cast (by omega : j + k ≤ m))
      · exact hg.differentiable_iteratedDeriv _ (by exact_mod_cast (by omega : j + k < m))
    have hS_le : S ≤ (2 / δ) * (interpBound C₀ k (δ / 4) + (δ / 4) * S) + (δ / 2) * M' := by
      refine csSup_le hne ?_; rintro _ ⟨y, hy, rfl⟩; rw [iteratedDeriv_succ]
      refine abs_iteratedDeriv_succ_le_of_step hδ0 hδ hh2 hk_bound (fun z hz ↦ ?_) y hy
      rw [iteratedDeriv_add_eq, show 2 + k = k + 1 + 1 by omega]; exact hM' z hz
    have hmul : (2 / δ) * ((δ / 4) * S) = S / 2 := by field_simp; ring
    have hhalf : (2 / δ) * interpBound C₀ k (δ / 4) =
        ((4 / δ) * interpBound C₀ k (δ / 4)) / 2 := by ring
    change |iteratedDeriv (k + 1) g x| ≤ (4 / δ) * interpBound C₀ k (δ / 4) + δ * M'
    have hS_final : S ≤ (4 / δ) * interpBound C₀ k (δ / 4) + δ * M' := by nlinarith
    exact (hS_bound x hx).trans hS_final

private lemma exists_uniform_bounds_iteratedDeriv_of_top_bound {a b C₀ M : ℝ} (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M) (m : ℕ) :
    ∃ B : ℕ → ℝ, (∀ k ≤ m, 0 ≤ B k) ∧ ∀ g : ℝ → ℝ, ContDiff ℝ m g →
      (∫ x in a..b, |g x| ≤ C₀) → (∀ x ∈ Set.Icc a b, |iteratedDeriv m g x| ≤ M) →
      ∀ k ≤ m, ∀ x ∈ Set.Icc a b, |iteratedDeriv k g x| ≤ B k := by
  let δ : ℝ := (b - a) / 2; have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have h_step : ∀ d : ℕ, d ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℝ → ℝ, ContDiff ℝ m g →
      (∫ x in a..b, |g x| ≤ C₀) → (∀ x ∈ Set.Icc a b, |iteratedDeriv m g x| ≤ M) →
      ∀ x ∈ Set.Icc a b, |iteratedDeriv (m - d) g x| ≤ C := by
    intro d; induction d with
    | zero => exact fun _ ↦ ⟨M, hM, fun g _ _ htop x hx ↦ by simpa using htop x hx⟩
    | succ d ih =>
      intro hd; obtain ⟨C', hC'0, hC'⟩ := ih (Nat.le_of_succ_le hd)
      refine ⟨interpBound C₀ (m - (d + 1)) δ + δ * C',
        add_nonneg (interpBound_nonneg hC₀ _ hδ0) (mul_nonneg hδ0.le hC'0),
        fun g hg hint htop x hx ↦ abs_iteratedDeriv_le_interpBound hab (m - (d + 1)) m (by omega)
          hδ0 le_rfl hg hint hC'0 (fun y hy ↦ by
            rw [show m - (d + 1) + 1 = m - d by omega]; exact hC' g hg hint htop y hy) x hx⟩
  choose C hC0 hC using h_step
  refine ⟨fun k ↦ if hk : k ≤ m then C (m - k) (Nat.sub_le m k) else 0,
    fun k hk ↦ by simp only [dite_eq_left hk]; exact hC0 _ _,
    fun g hg hint htop k hk x hx ↦ by
      simp only [dite_eq_left hk]
      have h := hC (m - k) (Nat.sub_le m k) g hg hint htop x hx; rwa [Nat.sub_sub_self hk] at h⟩

/-! ### Arzelà–Ascoli subsequence extraction and CDF smoothness -/

private lemma equicontinuous_of_deriv_bounded_Icc {a b : ℝ} {ι : Type*}
    {F : ι → ℝ → ℝ} {M : ℝ} (hF : ∀ i, Differentiable ℝ (F i))
    (hM : ∀ i, ∀ x ∈ Set.Icc a b, |deriv (F i) x| ≤ M) :
    EquicontinuousOn F (Set.Icc a b) := by
  rw [← equicontinuous_restrict_iff]
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hLip : ∀ i, LipschitzOnWith L (F i) (Set.Icc a b) := fun i ↦
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x _ ↦ hF i x) fun x hx ↦ by
      exact_mod_cast (by
        rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
        exact (hM i x hx).trans (le_max_left M 0) : ‖fderiv ℝ (F i) x‖ ≤ (L : ℝ))
  have hmod : Continuous (fun r : ℝ ↦ (L : ℝ) * r) := continuous_const.mul continuous_id
  exact Metric.equicontinuous_of_continuity_modulus (fun r ↦ (L : ℝ) * r)
    (by simpa using (hmod.continuousAt (x := (0 : ℝ))).tendsto) _ fun x y i ↦
      (hLip i).dist_le_mul x x.2 y y.2

private lemma exists_tendstoUniformlyOn_subseq_of_equicontinuous
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b)
    {m : ℕ} (hm : 1 ≤ m) {M : ℕ → ℝ}
    (hbdd : ∀ k < m, ∀ ε : ℝ, 0 < ε → ∀ E ∈ Set.Icc a b,
      |iteratedDeriv k (stieltjesDensityApprox μ ε) E| ≤ M k)
    (heq : EquicontinuousOn (fun (ε : Set.Ioi (0 : ℝ)) E ↦
      iteratedDeriv (m - 1) (stieltjesDensityApprox μ ε) E) (Set.Icc a b)) :
    ∃ (ε : ℕ → ℝ) (J : ℕ → ℝ → ℝ),
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝[>] 0) ∧
      (∀ k < m, ContinuousOn (J k) (Set.Icc a b)) ∧
      (∀ k < m, TendstoUniformlyOn
        (fun n E ↦ iteratedDeriv k (stieltjesDensityApprox μ (ε n)) E)
        (J k) atTop (Set.Icc a b)) := by
  let ε₀ : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hε₀_pos : ∀ n, 0 < ε₀ n := fun n ↦ by dsimp [ε₀]; positivity
  have hε₀_lim : Tendsto ε₀ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hε₀_pos⟩
    have h_add : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
      simpa [Function.comp_def] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    exact tendsto_inv_atTop_zero.comp h_add
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  let X := Set.Icc a b →ᵇ ℝ
  let F : ℕ → Fin m → X := fun n k ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ iteratedDeriv k.1 (stieltjesDensityApprox μ (ε₀ n)) x.1,
      ((contDiff_stieltjesDensityApprox μ (hε₀_pos n)).continuous_iteratedDeriv
        k.1 (WithTop.coe_le_coe.mpr le_top)).comp continuous_subtype_val⟩
  have hK_compact : IsCompact
      (Set.univ.pi fun k : Fin m ↦ closure (Set.range (fun n ↦ F n k))) := by
    refine isCompact_univ_pi fun k ↦ BoundedContinuousFunction.arzela_ascoli
      (Set.Icc (-|M k.1|) |M k.1|) isCompact_Icc (Set.range (fun n ↦ F n k))
      (fun _ x ⟨n, hn⟩ ↦ hn ▸ abs_le.1
        ((hbdd k.1 k.2 (ε₀ n) (hε₀_pos n) x.1 x.2).trans (le_abs_self _))) ?_
    have hF_eq : Equicontinuous (fun n (x : Set.Icc a b) ↦ F n k x) := by
      by_cases hlast : k.1 + 1 < m
      · have hk_lt : (k.1 : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k.1)
        exact (equicontinuous_restrict_iff _).2 (equicontinuous_of_deriv_bounded_Icc
          (M := M (k.1 + 1))
          (F := fun n E ↦ iteratedDeriv k.1 (stieltjesDensityApprox μ (ε₀ n)) E)
          (fun n x ↦ (contDiff_stieltjesDensityApprox μ
            (hε₀_pos n)).differentiable_iteratedDeriv k.1 hk_lt x)
          fun n x hx ↦ by rw [← iteratedDeriv_succ]; exact hbdd _ hlast _ (hε₀_pos n) x hx)
      · have hk_eq : k.1 = m - 1 := by omega
        have heq' := ((equicontinuous_restrict_iff _).2 heq).comp (fun n ↦ ⟨ε₀ n, hε₀_pos n⟩)
        intro x; rw [Metric.equicontinuousAt_iff]; intro δ hδ
        obtain ⟨η, hη, h⟩ := Metric.equicontinuousAt_iff.1 (heq' x) δ hδ
        refine ⟨η, hη, fun y hy n ↦ ?_⟩
        have hxy := h y hy n
        simp only [Function.comp_apply, Set.domRestrict_apply, ← hk_eq] at hxy; exact hxy
    intro x; rw [Metric.equicontinuousAt_iff]; intro δ hδ
    obtain ⟨η, hη, hη_sub⟩ := Metric.equicontinuousAt_iff.1 (hF_eq x) δ hδ
    exact ⟨η, hη, by rintro y hy ⟨f, ⟨n, rfl⟩⟩; exact hη_sub y hy n⟩
  obtain ⟨g, _, psi, hpsi_mono, hpsi_lim⟩ := hK_compact.tendsto_subseq
    (fun n k _ ↦ subset_closure ⟨n, rfl⟩)
  let J : ℕ → ℝ → ℝ := fun k E ↦
    if hk : k < m then g ⟨k, hk⟩ (Set.projIcc a b hab.le E) else 0
  refine ⟨fun n ↦ ε₀ (psi n), J, fun n ↦ hε₀_pos (psi n),
    hε₀_lim.comp hpsi_mono.tendsto_atTop, ?_, ?_⟩
  · intro k hk
    have hg_cont : Continuous (fun E : ℝ ↦ g ⟨k, hk⟩ (Set.projIcc a b hab.le E)) :=
      (g ⟨k, hk⟩).continuous.comp continuous_projIcc
    simpa only [J, dite_eq_left hk] using hg_cont.continuousOn
  · intro k hk
    have hunif := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      ((tendsto_pi_nhds.1 hpsi_lim) ⟨k, hk⟩)
    rw [Metric.tendstoUniformlyOn_iff]; rw [Metric.tendstoUniformly_iff] at hunif
    intro δ hδ; filter_upwards [hunif δ hδ] with n hn E hE
    simpa [J, dite_eq_left hk, F, Set.projIcc_of_mem hab.le hE] using hn ⟨E, hE⟩

private lemma cdf_contDiffOn_and_jet_of_subseq_limit
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b)
    {m : ℕ} (hm : 1 ≤ m) {M₀ : ℝ}
    (hbdd₀ : ∀ ε : ℝ, 0 < ε → ∀ E ∈ Set.Icc a b, |stieltjesDensityApprox μ ε E| ≤ M₀)
    {ε : ℕ → ℝ} {J : ℕ → ℝ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝[>] 0))
    (hJ_cont : ∀ k < m, ContinuousOn (J k) (Set.Icc a b))
    (hJ_unif : ∀ k < m, TendstoUniformlyOn
      (fun n E ↦ iteratedDeriv k (stieltjesDensityApprox μ (ε n)) E)
      (J k) atTop (Set.Icc a b)) :
    (∀ k < m - 1, ∀ x ∈ Set.Ioo a b, HasDerivAt (J k) (J (k + 1) x) x) ∧
    (∀ x ∈ Set.Icc a b, 0 ≤ J 0 x) ∧
    (∀ c d, a ≤ c → c ≤ d → d ≤ b → μ.real (Set.Ioc c d) = ∫ t in c..d, J 0 t) ∧
    ContDiffOn ℝ m (fun E : ℝ ↦ μ.real (Set.Iic E)) (Set.Icc a b) := by
  have hJ_deriv : ∀ k < m - 1, ∀ x ∈ Set.Ioo a b, HasDerivAt (J k) (J (k + 1) x) x := by
    intro k hk x hx
    refine hasDerivAt_of_tendstoUniformlyOn
      (f := fun n E ↦ iteratedDeriv k (stieltjesDensityApprox μ (ε n)) E)
      isOpen_Ioo ((hJ_unif (k + 1) (by omega)).mono Set.Ioo_subset_Icc_self)
      (Eventually.of_forall fun n y _ ↦ by
        rw [iteratedDeriv_succ]
        have hk_lt : (k : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
        exact ((contDiff_stieltjesDensityApprox μ (hε_pos n)).differentiable_iteratedDeriv
          k hk_lt y).hasDerivAt)
      (fun y hy ↦ (hJ_unif k (by omega)).tendsto_at (Set.Ioo_subset_Icc_self hy)) hx
  have hJ0_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ J 0 x := fun x hx ↦
    ge_of_tendsto ((hJ_unif 0 hm).tendsto_at hx)
      (Eventually.of_forall fun n ↦ stieltjesDensityApprox_nonneg μ (hε_pos n) x)
  have hno_atom : ∀ E ∈ Set.Icc a b, μ.real {E} = 0 := fun E hE ↦
    atom_zero_of_im_resolventTransform_bounded (μ := μ) (a := a) (b := b) (M := Real.pi * M₀)
      (fun η hη x hx ↦ by
        have hbd := hbdd₀ η hη x hx
        rwa [stieltjesDensityApprox_apply, abs_mul, abs_inv, abs_of_pos Real.pi_pos,
          inv_mul_le_iff₀ Real.pi_pos] at hbd) hE
  have hIoc_eq : ∀ c d, a ≤ c → c ≤ d → d ≤ b → μ.real (Set.Ioc c d) = ∫ t in c..d, J 0 t := by
    intro c d hac hcd hdb; rcases eq_or_lt_of_le hcd with rfl | hcd_lt
    · simp
    have hint_lim : Tendsto (fun n ↦ ∫ t in c..d, stieltjesDensityApprox μ (ε n) t)
        atTop (𝓝 (∫ t in c..d, J 0 t)) := by
      rw [Metric.tendsto_atTop]; intro δ hδ
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        (Metric.tendstoUniformlyOn_iff.1 (hJ_unif 0 hm) (δ / (d - c + 1)) (by positivity))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        ((contDiff_stieltjesDensityApprox μ (hε_pos n)).continuous.intervalIntegrable c d)
        ((hJ_cont 0 hm).mono (Set.Icc_subset_Icc hac hdb) |>.intervalIntegrable_of_Icc hcd)]
      have hnorm : ‖∫ t in c..d, (stieltjesDensityApprox μ (ε n) t - J 0 t)‖ ≤
          (δ / (d - c + 1)) * |d - c| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
          rw [Set.uIoc_of_le hcd] at ht
          have hdist := hN n hn t ⟨hac.trans ht.1.le, ht.2.trans hdb⟩
          rw [Real.dist_eq, abs_sub_comm] at hdist; exact hdist.le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hcd)] at hnorm
      exact hnorm.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith)
    have hstieltjes : Tendsto (fun n ↦ ∫ t in c..d, stieltjesDensityApprox μ (ε n) t)
        atTop (𝓝 (μ.real (Set.Ioo c d) + (μ.real {c} + μ.real {d}) / 2)) :=
      ((tendsto_intervalIntegral_im_resolventTransform (μ := μ) hcd_lt).comp hε_lim).congr
        fun n ↦ by simp [intervalIntegral.integral_const_mul]
    have heq_Ioo := tendsto_nhds_unique hint_lim hstieltjes
    have hca := hno_atom c ⟨hac, hcd.trans hdb⟩; have hda := hno_atom d ⟨hac.trans hcd, hdb⟩
    rw [(Set.Ioo_union_right hcd_lt).symm,
      measureReal_union (by simp [Set.disjoint_singleton_right]) (measurableSet_singleton d), hda]
    rw [hca, hda] at heq_Ioo; linarith
  let N : ℝ → ℝ := fun E ↦ μ.real (Set.Iic E)
  let J₀_ext : ℝ → ℝ := fun t ↦ J 0 (Set.projIcc a b hab.le t).1
  have hJ₀_cont : Continuous J₀_ext :=
    (hJ_cont 0 hm).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t ↦ (Set.projIcc a b hab.le t).2
  have hN_eq_ext : ∀ E ∈ Set.Icc a b, N E = N a + ∫ t in a..E, J₀_ext t := fun E hE ↦ by
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a E) :=
      Set.disjoint_left.2 fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    have hN_eq : N E = N a + ∫ t in a..E, J 0 t := by
      rw [← hIoc_eq a E le_rfl hE.1 hE.2]
      change μ.real (Set.Iic E) = μ.real (Set.Iic a) + μ.real (Set.Ioc a E)
      rw [(Set.Iic_union_Ioc_eq_Iic hE.1).symm, measureReal_union hdisj measurableSet_Ioc]
    rw [hN_eq]; congr 1
    exact intervalIntegral.integral_congr fun t ht ↦ by
      dsimp [J₀_ext]; rw [Set.projIcc_of_mem hab.le ((Set.uIcc_subset_Icc
        (left_mem_Icc.mpr hab.le) hE) ht)]
  have hN_deriv : ∀ E ∈ Set.Ioo a b, HasDerivAt N (J 0 E) E := fun E hE ↦ by
    have hftc : HasDerivAt (fun x ↦ N a + ∫ t in a..x, J₀_ext t) (J₀_ext E) E :=
      (intervalIntegral.integral_hasDerivAt_right (hJ₀_cont.intervalIntegrable a E)
        hJ₀_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hJ₀_cont.continuousAt).const_add (N a)
    have hE_eq : J₀_ext E = J 0 E := by
      dsimp [J₀_ext]; rw [Set.projIcc_of_mem hab.le (Set.Ioo_subset_Icc_self hE)]
    exact (hE_eq ▸ hftc).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds hE.1 hE.2) hN_eq_ext)
  refine ⟨hJ_deriv, hJ0_nonneg, hIoc_eq, ?_⟩
  let K : ℕ → ℝ → ℝ := fun j ↦ if j = 0 then N else J (j - 1)
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (n := m) (J := K)
    (fun x _ ↦ by simp [K, N]) ?_ ?_
  · intro j hj; rcases eq_or_ne j 0 with rfl | hj0
    · simp only [K, ↓reduceIte]
      exact (continuousOn_const.add ((intervalIntegral.continuousOn_primitive_interval'
        (hJ₀_cont.intervalIntegrable a b) left_mem_uIcc).mono
        (Set.uIcc_of_le hab.le ▸ Set.Subset.rfl))).congr fun E hE ↦ hN_eq_ext E hE
    · simp only [K, ite_eq_right hj0]; exact hJ_cont (j - 1) (by omega)
  · intro j hj x hx; rcases eq_or_ne j 0 with rfl | hj0
    · simp only [K, ↓reduceIte, zero_add]; exact hN_deriv x hx
    · simp only [K, ite_eq_right hj0, ite_eq_right (show j + 1 ≠ 0 by omega), Nat.add_sub_cancel]
      simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj0)] using
        hJ_deriv (j - 1) (by omega) x hx

/-- **Arzelà–Ascoli CDF smoothness criterion.** Let `μ` be a finite measure on `ℝ`, `[a, b]` a
nondegenerate compact interval, and `m ≥ 1`. If the derivatives of order `0 ≤ k ≤ m - 1` of
`E ↦ π⁻¹ * (resolventTransform μ (E + ε * i)).im` are uniformly bounded on `[a, b]` across `ε > 0`,
and the `(m - 1)`-st derivatives form an equicontinuous family on `[a, b]`, then the cumulative
distribution function `E ↦ μ.real (Set.Iic E)` is `C^m` on `[a, b]`. -/
theorem contDiffOn_cdf_of_equicontinuous_im_resolventTransform
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    (hbdd : ∀ k ≤ m - 1, ∃ M_k : ℝ, ∀ ε : ℝ, 0 < ε → ∀ E ∈ Set.Icc a b,
      |iteratedDeriv k (stieltjesDensityApprox μ ε) E| ≤ M_k)
    (heq : EquicontinuousOn (fun (ε : Set.Ioi (0 : ℝ)) E ↦
      iteratedDeriv (m - 1) (stieltjesDensityApprox μ ε) E) (Set.Icc a b)) :
    ContDiffOn ℝ m (fun E : ℝ ↦ μ.real (Set.Iic E)) (Set.Icc a b) := by
  have hbdd' : ∀ k : ℕ, ∃ M_k : ℝ, k < m → ∀ ε : ℝ, 0 < ε → ∀ E ∈ Set.Icc a b,
      |iteratedDeriv k (stieltjesDensityApprox μ ε) E| ≤ M_k := fun k ↦ by
    by_cases hk : k < m
    · obtain ⟨M_k, hM⟩ := hbdd k (Nat.le_pred_of_lt hk); exact ⟨M_k, fun _ ↦ hM⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose M hM using hbdd'
  obtain ⟨ε, J, hε_pos, hε_lim, hJ_cont, hJ_unif⟩ :=
    exists_tendstoUniformlyOn_subseq_of_equicontinuous hab hm (fun k hk ↦ hM k hk) heq
  exact (cdf_contDiffOn_and_jet_of_subseq_limit hab hm (fun ε hε E hE ↦ by
    simpa only [iteratedDeriv_zero] using hM 0 hm ε hε E hE)
    hε_pos hε_lim hJ_cont hJ_unif).2.2.2

/-- Variant of `contDiffOn_cdf_of_equicontinuous_im_resolventTransform` assuming uniform
equicontinuity on `[a, b]`. -/
theorem contDiffOn_cdf_of_uniformEquicontinuous_im_resolventTransform
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    (hbdd : ∀ k ≤ m - 1, ∃ M_k : ℝ, ∀ ε : ℝ, 0 < ε → ∀ E ∈ Set.Icc a b,
      |iteratedDeriv k (stieltjesDensityApprox μ ε) E| ≤ M_k)
    (heq : UniformEquicontinuous (fun (ε : Set.Ioi (0 : ℝ)) ↦
      Set.domRestrict (Set.Icc a b) (iteratedDeriv (m - 1) (stieltjesDensityApprox μ ε)))) :
    ContDiffOn ℝ m (fun E : ℝ ↦ μ.real (Set.Iic E)) (Set.Icc a b) :=
  contDiffOn_cdf_of_equicontinuous_im_resolventTransform hab hm hbdd
    ((equicontinuous_restrict_iff _).1 heq.equicontinuous)

/-! ### Global Taylor extension for `C^{m-1}` functions with Lipschitz `(m-1)`-st derivative -/

private def taylorJet (J : ℕ → ℝ → ℝ) (k₀ : ℕ) (x₀ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k₀ + 1 - k), (J (k + i) x₀ / (i ! : ℝ)) * (x - x₀) ^ i

private lemma taylorJet_self (J : ℕ → ℝ → ℝ) {k₀ k : ℕ} (hk : k ≤ k₀) (x₀ : ℝ) :
    taylorJet J k₀ x₀ k x₀ = J k x₀ := by
  rw [taylorJet, show k₀ + 1 - k = (k₀ - k) + 1 by omega, Finset.sum_range_succ']
  simp [Nat.factorial_zero]

private lemma taylorJet_top (J : ℕ → ℝ → ℝ) (k₀ : ℕ) (x₀ x : ℝ) :
    taylorJet J k₀ x₀ k₀ x = J k₀ x₀ := by
  simp [taylorJet, show k₀ + 1 - k₀ = 1 by omega]

private lemma hasDerivAt_taylorJet (J : ℕ → ℝ → ℝ) {k₀ k : ℕ} (hk : k < k₀) (x₀ x : ℝ) :
    HasDerivAt (taylorJet J k₀ x₀ k) (taylorJet J k₀ x₀ (k + 1) x) x := by
  have hterm : ∀ i : ℕ, HasDerivAt
      (fun t : ℝ ↦ (J (k + i) x₀ / (i ! : ℝ)) * (t - x₀) ^ i)
      (if i = 0 then 0 else
        (J ((k + 1) + (i - 1)) x₀ / ((i - 1)! : ℝ)) * (x - x₀) ^ (i - 1)) x := fun i ↦ by
    cases i with
    | zero => simpa using hasDerivAt_const x (J (k + 0) x₀ / ((0 : ℕ)! : ℝ))
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ (j + 1))
          (((j + 1 : ℕ) : ℝ) * (x - x₀) ^ j) x := by
        simpa using ((hasDerivAt_id x).sub_const x₀).fun_pow (j + 1)
      refine (hpow.const_mul (J (k + (j + 1)) x₀ / (((j + 1)! : ℕ) : ℝ))).congr_deriv ?_
      have hfac : (((j + 1)! : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (j ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, show k + (j + 1) = k + 1 + j by omega]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.range (k₀ + 1 - k)) ↦ hterm i).congr_deriv ?_
  rw [show k₀ + 1 - k = (k₀ + 1 - (k + 1)) + 1 by omega, Finset.sum_range_succ']; simp [taylorJet]

private lemma lipschitzWith_projIcc_val {a b : ℝ} (hab : a ≤ b) :
    LipschitzWith 1 (fun x : ℝ ↦ (Set.projIcc a b hab x).1) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, Set.coe_projIcc]
  rw [max_comm a (min b x), max_comm a (min b y)]
  refine (abs_max_sub_max_le_abs (min b x) (min b y) a).trans ?_
  rcases le_total x b with hxb | hbx <;> rcases le_total y b with hyb | hby
  · rw [min_eq_right hxb, min_eq_right hyb]
  · rw [min_eq_right hxb, min_eq_left hby, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxb),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hxb.trans hby))]; linarith
  · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (sub_nonneg.2 hyb),
      abs_of_nonneg (sub_nonneg.2 (hyb.trans hbx))]; linarith
  · simp [min_eq_left hbx, min_eq_left hby]

private lemma exists_global_ext_with_lipschitz_iteratedDeriv
    {a b : ℝ} (hab : a < b) (k₀ : ℕ) (K : ℝ≥0) {J : ℕ → ℝ → ℝ}
    (hJ_cont : ∀ k ≤ k₀, ContinuousOn (J k) (Set.Icc a b))
    (hJ_deriv : ∀ k < k₀, ∀ x ∈ Set.Ioo a b, HasDerivAt (J k) (J (k + 1) x) x)
    (hJ_lip : LipschitzOnWith K (J k₀) (Set.Icc a b)) :
    ∃ ftilde : ℝ → ℝ, Set.EqOn ftilde (J 0) (Set.Icc a b) ∧
      ContDiff ℝ k₀ ftilde ∧ LipschitzWith K (iteratedDeriv k₀ ftilde) ∧
      (∀ᵐ x ∂volume, DifferentiableAt ℝ (iteratedDeriv k₀ ftilde) x) ∧
      (∀ x : ℝ, |iteratedDeriv (k₀ + 1) ftilde x| ≤ (K : ℝ)) := by
  let L := taylorJet J k₀ a; let R := taylorJet J k₀ b
  let P : ℕ → ℝ → ℝ := fun k x ↦ if x ≤ a then L k x else if x ≤ b then J k x else R k x
  have hP_left : ∀ k {x : ℝ}, x ≤ a → P k x = L k x :=
    fun k {x} hx ↦ by simp only [P, ite_eq_left hx]
  have hP_mid : ∀ k ≤ k₀, ∀ {x : ℝ}, x ∈ Set.Icc a b → P k x = J k x := fun k hk {x} hx ↦ by
    by_cases hxa : x ≤ a
    · have hxa' : x = a := le_antisymm hxa hx.1
      rw [hP_left k hxa, hxa']; exact taylorJet_self J hk a
    · simp only [P, ite_eq_right hxa, ite_eq_left hx.2]
  have hP_right : ∀ k ≤ k₀, ∀ {x : ℝ}, b ≤ x → P k x = R k x := fun k hk {x} hx ↦ by
    have hxa : ¬ x ≤ a := not_le.2 (hab.trans_le hx)
    by_cases hxb : x ≤ b
    · have hxb' : x = b := le_antisymm hxb hx
      dsimp only [P]; rw [ite_eq_right hxa, ite_eq_left hxb, hxb']
      exact (taylorJet_self J hk b).symm
    · simp only [P, ite_eq_right hxa, ite_eq_right hxb]
  have hP_deriv : ∀ k < k₀, ∀ x : ℝ, HasDerivAt (P k) (P (k + 1) x) x := by
    intro k hk x
    have hL : Set.EqOn (P k) (L k) (Set.Iic a) := fun _ hx ↦ hP_left k hx
    have hC : Set.EqOn (P k) (J k) (Set.Icc a b) := fun _ hx ↦ hP_mid k hk.le hx
    have hR : Set.EqOn (P k) (R k) (Set.Ici b) := fun _ hx ↦ hP_right k hk.le hx
    rcases lt_trichotomy x a with hxa | hxa | hax
    · rw [hP_left (k + 1) hxa.le]
      exact (hasDerivAt_taylorJet J hk a x).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iic_mem_nhds hxa) hL)
    · rw [hxa]
      have hleft : HasDerivWithinAt (P k) (J (k + 1) a) (Set.Iic a) a := by
        rw [← taylorJet_self J (by omega : k + 1 ≤ k₀) a]
        exact (hasDerivAt_taylorJet J hk a a).hasDerivWithinAt.congr_of_mem hL self_mem_Iic
      have hcenter := (TauCeti.hasDerivWithinAt_Icc_of_continuousOn (hJ_cont k hk.le)
        (hJ_cont (k + 1) (by omega)) (hJ_deriv k hk) ⟨le_rfl, hab.le⟩).congr_of_mem
        hC ⟨le_rfl, hab.le⟩
      rw [hP_mid (k + 1) (by omega) ⟨le_rfl, hab.le⟩]
      exact (hleft.union hcenter).hasDerivAt (Set.Iic_union_Icc_eq_Iic hab.le ▸ Iic_mem_nhds hab)
    · rcases lt_trichotomy x b with hxb | hxb | hbx
      · rw [hP_mid (k + 1) (by omega) ⟨hax.le, hxb.le⟩]
        exact ((TauCeti.hasDerivWithinAt_Icc_of_continuousOn (hJ_cont k hk.le)
          (hJ_cont (k + 1) (by omega)) (hJ_deriv k hk) ⟨hax.le, hxb.le⟩).congr_of_mem
          hC ⟨hax.le, hxb.le⟩).hasDerivAt (Icc_mem_nhds hax hxb)
      · rw [hxb]
        have hcenter := (TauCeti.hasDerivWithinAt_Icc_of_continuousOn (hJ_cont k hk.le)
          (hJ_cont (k + 1) (by omega)) (hJ_deriv k hk) ⟨hab.le, le_rfl⟩).congr_of_mem
          hC ⟨hab.le, le_rfl⟩
        have hright : HasDerivWithinAt (P k) (J (k + 1) b) (Set.Ici b) b := by
          rw [← taylorJet_self J (by omega : k + 1 ≤ k₀) b]
          exact (hasDerivAt_taylorJet J hk b b).hasDerivWithinAt.congr_of_mem hR self_mem_Ici
        rw [hP_mid (k + 1) (by omega) ⟨hab.le, le_rfl⟩]
        exact (hcenter.union hright).hasDerivAt (Set.Icc_union_Ici_eq_Ici hab.le ▸ Ici_mem_nhds hab)
      · rw [hP_right (k + 1) (by omega) hbx.le]
        exact (hasDerivAt_taylorJet J hk b x).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ici_mem_nhds hbx) hR)
  have hiter : ∀ k ≤ k₀, iteratedDeriv k (P 0) = P k := by
    intro k; induction k with
    | zero => intro _; exact iteratedDeriv_zero
    | succ k ih =>
      intro hk; rw [iteratedDeriv_succ, ih (by omega)]; exact funext fun x ↦ (hP_deriv k hk x).deriv
  have hPk₀_eq : P k₀ = fun x ↦ J k₀ (Set.projIcc a b hab.le x).1 := by
    ext x; by_cases hxa : x ≤ a
    · rw [hP_left k₀ hxa, Set.projIcc_of_le_left hab.le hxa]; exact taylorJet_top J k₀ a x
    · by_cases hxb : x ≤ b
      · rw [hP_mid k₀ le_rfl ⟨(not_le.1 hxa).le, hxb⟩,
          Set.projIcc_of_mem hab.le ⟨(not_le.1 hxa).le, hxb⟩]
      · rw [hP_right k₀ le_rfl (not_le.1 hxb).le,
          Set.projIcc_of_right_le hab.le (not_le.1 hxb).le]; exact taylorJet_top J k₀ b x
  have hPk₀_lip : LipschitzWith K (P k₀) := by
    rw [hPk₀_eq]; refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hJ_lip.dist_le_mul _ (Set.projIcc a b hab.le x).2 _ (Set.projIcc a b hab.le y).2
    simpa using h1.trans (mul_le_mul_of_nonneg_left
      ((lipschitzWith_projIcc_val hab.le).dist_le_mul x y) K.coe_nonneg)
  have hP0_cont : ∀ k ≤ k₀, Continuous (P k) := fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hPk₀_lip.continuous
    · exact continuous_iff_continuousAt.2 fun x ↦ (hP_deriv k hlt x).continuousAt
  have hCD : ContDiff ℝ k₀ (P 0) := by
    rw [contDiff_nat_iff_iteratedDeriv]
    exact ⟨fun k hk ↦ (hiter k hk).symm ▸ hP0_cont k hk,
      fun k hk ↦ (hiter k hk.le).symm ▸ fun x ↦ (hP_deriv k hk x).differentiableAt⟩
  refine ⟨P 0, fun x hx ↦ hP_mid 0 (Nat.zero_le _) hx, hCD, ?_, ?_, fun x ↦ ?_⟩
  · rwa [hiter k₀ le_rfl]
  · rw [hiter k₀ le_rfl]; exact hPk₀_lip.ae_differentiableAt
  · rw [iteratedDeriv_succ, hiter k₀ le_rfl]
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hPk₀_lip (x₀ := x)

/-! ### Main theorems: Lemma 2.2 (`m = 0` and `m ≥ 1`) -/

/-- **Bounded density (`m = 0`) from bounded imaginary resolvent transform.** If `μ` has density
`f ≥ 0` with respect to Lebesgue measure and `|(resolventTransform μ z).im| ≤ M` whenever
`z.re ∈ [a, b]` and `0 < z.im`, then `f ≤ M / π` almost everywhere on `[a, b]`. -/
theorem bounded_density_of_im_resolventTransform_bounded
    {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {a b M : ℝ} (hab : a < b)
    (hbound : ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      |(resolventTransform μ z).im| ≤ M) :
    ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), f x ≤ M / Real.pi := by
  have hf_int := integrable_of_withDensity_ofReal hf_meas hf_nonneg hμ
  have hno_atom : ∀ E ∈ Set.Icc a b, μ.real {E} = 0 := fun E hE ↦
    atom_zero_of_im_resolventTransform_bounded (μ := μ) (a := a) (b := b)
      (fun ε hε x hx ↦ hbound ((x : ℂ) + ε * I) (by simpa using hx) (by simpa using hε)) hE
  have hIoc_le : ∀ c d, a ≤ c → c ≤ d → d ≤ b → μ.real (Set.Ioc c d) ≤ (M / Real.pi) * (d - c) := by
    intro c d hac hcd hdb; rcases eq_or_lt_of_le hcd with rfl | hcd_lt
    · simp
    have h_ub : ∀ᶠ η : ℝ in 𝓝[>] 0,
        Real.pi⁻¹ * ∫ x in c..d, (resolventTransform μ ((x : ℂ) + η * I)).im ≤
          (M / Real.pi) * (d - c) := by
      filter_upwards [self_mem_nhdsWithin] with η hη
      have h1 : ∫ x in c..d, (resolventTransform μ ((x : ℂ) + η * I)).im ≤ ∫ _ in c..d, M := by
        refine intervalIntegral.integral_mono_on hcd_lt.le
          ((Complex.imCLM.continuous.comp
            (contDiff_resolventTransform_slice μ hη).continuous).intervalIntegrable c d)
          intervalIntegrable_const fun x hx ↦ ?_
        have hz_re : ((x : ℂ) + (η : ℂ) * I).re ∈ Set.Icc a b := by
          simpa using ⟨hac.trans hx.1, hx.2.trans hdb⟩
        have hz_im : 0 < ((x : ℂ) + (η : ℂ) * I).im := by simpa using hη
        exact (abs_le.1 (hbound ((x : ℂ) + η * I) hz_re hz_im)).2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      calc Real.pi⁻¹ * ∫ x in c..d, (resolventTransform μ ((x : ℂ) + η * I)).im
          ≤ Real.pi⁻¹ * ((d - c) * M) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 Real.pi_pos.le)
        _ = (M / Real.pi) * (d - c) := by ring
    have hlim := le_of_tendsto (tendsto_intervalIntegral_im_resolventTransform (μ := μ) hcd_lt) h_ub
    have hca := hno_atom c ⟨hac, hcd_lt.le.trans hdb⟩
    have hda := hno_atom d ⟨hac.trans hcd_lt.le, hdb⟩
    rw [(Set.Ioo_union_right hcd_lt).symm,
      measureReal_union (by simp [Set.disjoint_singleton_right]) (measurableSet_singleton d), hda]
    rw [hca, hda] at hlim; linarith
  have hG_deriv := (hf_int.intervalIntegrable (a := a) (b := b)).ae_hasDerivAt_integral
  have hne_b : ∀ᵐ x ∂volume, x ≠ b := by simp [ae_iff, measure_singleton]
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [hG_deriv, hne_b] with x hx hxb hxab
  have hdx := hx (by rwa [Set.uIcc_of_le hab.le]) a left_mem_uIcc
  let t : ℕ → ℝ := fun n ↦ x + min ((b - x) / 2) ((n + 1 : ℝ)⁻¹)
  have ht_gt : ∀ n, x < t n := fun n ↦ by
    dsimp [t]; linarith [lt_min (show 0 < (b - x) / 2 by linarith [lt_of_le_of_ne hxab.2 hxb])
      (show 0 < (n + 1 : ℝ)⁻¹ by positivity)]
  have ht_le : ∀ n, t n ≤ b := fun n ↦ by
    dsimp [t]; linarith [min_le_left ((b - x) / 2) ((n + 1 : ℝ)⁻¹), lt_of_le_of_ne hxab.2 hxb]
  have ht_lim : Tendsto t atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ (ht_gt n).ne'⟩
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
      simpa [Function.comp_def] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
    have hmin : Tendsto (fun n : ℕ ↦ min ((b - x) / 2) ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h0 : min ((b - x) / 2) 0 = 0 := min_eq_right (by linarith [lt_of_le_of_ne hxab.2 hxb])
      simpa [h0] using
        (tendsto_const_nhds (x := (b - x) / 2)).min (tendsto_inv_atTop_zero.comp hadd)
    simpa [t] using tendsto_const_nhds.add hmin
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hdx).comp ht_lim)
    (Eventually.of_forall fun n ↦ ?_)
  have hint_diff : (∫ s in a..t n, f s) - ∫ s in a..x, f s = ∫ s in x..t n, f s :=
    sub_eq_iff_eq_add'.2 (intervalIntegral.integral_add_adjacent_intervals
      (hf_int.intervalIntegrable (a := a) (b := x))
      (hf_int.intervalIntegrable (a := x) (b := t n))).symm
  rw [Function.comp_apply, slope_def_field, hint_diff,
    ← measureReal_Ioc_eq_intervalIntegral_of_withDensity hf_meas hf_nonneg hμ (ht_gt n).le,
    div_le_iff₀ (sub_pos.2 (ht_gt n))]
  linarith [hIoc_le x (t n) hxab.1 (ht_gt n).le (ht_le n)]

private lemma exists_smooth_rep_and_cdf_of_im_iteratedDeriv_bounded
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b M : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    (hbound : ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      |(iteratedDeriv m (resolventTransform μ) z).im| ≤ M) :
    ∃ ftilde : ℝ → ℝ, ContDiff ℝ (m - 1) ftilde ∧
      LipschitzOnWith (Real.toNNReal (M / Real.pi)) (iteratedDeriv (m - 1) ftilde) (Set.Icc a b) ∧
      (∀ᵐ x ∂volume, DifferentiableAt ℝ (iteratedDeriv (m - 1) ftilde) x) ∧
      (∀ x : ℝ, |iteratedDeriv m ftilde x| ≤ M / Real.pi) ∧
      (∀ E ∈ Set.Icc a b, μ.real (Set.Ioc a E) = ∫ t in a..E, ftilde t) ∧
      ContDiffOn ℝ m (fun E : ℝ ↦ μ.real (Set.Iic E)) (Set.Icc a b) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hbound ((a : ℂ) + I) (by simpa using left_mem_Icc.mpr hab.le) (by simp))
  have hm_bound : ∀ ε : ℝ, 0 < ε → ∀ E ∈ Set.Icc a b,
      |iteratedDeriv m (stieltjesDensityApprox μ ε) E| ≤ M / Real.pi := fun ε hε E hE ↦ by
    rw [iteratedDeriv_stieltjesDensityApprox μ hε m E, abs_mul, abs_inv, abs_of_pos Real.pi_pos,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (hbound ((E : ℂ) + ε * I) (by simpa using hE) (by simpa using hε)) Real.pi_pos.le
  obtain ⟨B, _, hB⟩ := exists_uniform_bounds_iteratedDeriv_of_top_bound hab
    (measureReal_nonneg : 0 ≤ μ.real Set.univ) (div_nonneg hM0 Real.pi_pos.le) m
  have hB_eps : ∀ ε : ℝ, 0 < ε → ∀ k ≤ m, ∀ E ∈ Set.Icc a b,
      |iteratedDeriv k (stieltjesDensityApprox μ ε) E| ≤ B k := fun ε hε k hk E hE ↦ by
    have hint : ∫ x in a..b, |stieltjesDensityApprox μ ε x| ≤ μ.real Set.univ := by
      rw [intervalIntegral.integral_congr fun x _ ↦
        abs_of_nonneg (stieltjesDensityApprox_nonneg μ hε x)]
      exact intervalIntegral_stieltjesDensityApprox_le μ a b ε
    exact hB (stieltjesDensityApprox μ ε)
      ((contDiff_stieltjesDensityApprox μ hε).of_le (WithTop.coe_le_coe.mpr le_top))
      hint (hm_bound ε hε) k hk E hE
  have hm_lt : ((m - 1 : ℕ) : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (m - 1))
  have heq : EquicontinuousOn (fun (ε : Set.Ioi (0 : ℝ)) E ↦
      iteratedDeriv (m - 1) (stieltjesDensityApprox μ ε) E) (Set.Icc a b) :=
    equicontinuous_of_deriv_bounded_Icc (M := B m)
      (fun ε x ↦ (contDiff_stieltjesDensityApprox μ ε.2).differentiable_iteratedDeriv _ hm_lt x)
      fun ε x hx ↦ by
        rw [← iteratedDeriv_succ, show m - 1 + 1 = m by omega]; exact hB_eps ε.1 ε.2 m le_rfl x hx
  obtain ⟨ε, J, hε_pos, hε_lim, hJ_cont, hJ_unif⟩ :=
    exists_tendstoUniformlyOn_subseq_of_equicontinuous hab hm (fun k hk ε hε E hE ↦
      hB_eps ε hε k hk.le E hE) heq
  obtain ⟨hJ_deriv, _, hIoc_eq, hN_smooth⟩ := cdf_contDiffOn_and_jet_of_subseq_limit hab hm
    (fun ε hε E hE ↦ by simpa [iteratedDeriv_zero] using hB_eps ε hε 0 (Nat.zero_le m) E hE)
    hε_pos hε_lim hJ_cont hJ_unif
  let K : ℝ≥0 := Real.toNNReal (M / Real.pi)
  have hK_coe : (K : ℝ) = M / Real.pi := Real.coe_toNNReal _ (div_nonneg hM0 Real.pi_pos.le)
  have hJ_lip : LipschitzOnWith K (J (m - 1)) (Set.Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ le_of_tendsto
      (((hJ_unif (m - 1) (by omega)).tendsto_at hx).dist
        ((hJ_unif (m - 1) (by omega)).tendsto_at hy)) (Eventually.of_forall fun n ↦ ?_)
    refine ((convex_Icc a b).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun z _ ↦ (contDiff_stieltjesDensityApprox μ
        (hε_pos n)).differentiable_iteratedDeriv (m - 1) hm_lt z)
      fun z hz ↦ by exact_mod_cast (by
        rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, ← iteratedDeriv_succ,
          show m - 1 + 1 = m by omega, hK_coe]
        exact hm_bound (ε n) (hε_pos n) z hz :
        ‖fderiv ℝ (iteratedDeriv (m - 1) (stieltjesDensityApprox μ (ε n))) z‖ ≤
          (K : ℝ))).dist_le_mul x hx y hy
  obtain ⟨ftilde, hft_eq, hft_cd, hft_lip, hft_aediff, hft_deriv_le⟩ :=
    exists_global_ext_with_lipschitz_iteratedDeriv hab (m - 1) K
      (fun k hk ↦ hJ_cont k (by omega)) (fun k hk ↦ hJ_deriv k (by omega)) hJ_lip
  refine ⟨ftilde, hft_cd, hft_lip.lipschitzOnWith, hft_aediff, fun x ↦ ?_, fun E hE ↦ ?_, hN_smooth⟩
  · have hdx := hft_deriv_le x; rwa [show m - 1 + 1 = m by omega, hK_coe] at hdx
  · rw [hIoc_eq a E le_rfl hE.1 hE.2]
    exact intervalIntegral.integral_congr fun t ht ↦
      (hft_eq ((Set.uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hE) ht)).symm

/-- Smoothness of the cumulative distribution function (`C^m` on `[a, b]`, `m ≥ 1`) for any finite
measure `μ` satisfying `|(iteratedDeriv m (resolventTransform μ) z).im| ≤ M` on `{Re z ∈ [a, b],
Im z > 0}`. -/
theorem cdf_contDiffOn_of_im_iteratedDeriv_bounded
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b M : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    (hbound : ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      |(iteratedDeriv m (resolventTransform μ) z).im| ≤ M) :
    ContDiffOn ℝ m (fun E : ℝ ↦ μ.real (Set.Iic E)) (Set.Icc a b) :=
  (exists_smooth_rep_and_cdf_of_im_iteratedDeriv_bounded hab hm hbound).elim fun _ h ↦ h.2.2.2.2.2

/-- **Higher-order density and distribution smoothness (`m ≥ 1`) from Stieltjes derivative
bounds.** Let `μ = f dx` be a finite measure on `ℝ` with `f ≥ 0`, `[a, b]` a nondegenerate
compact interval, and `m ≥ 1`. If `|(iteratedDeriv m (resolventTransform μ) z).im| ≤ M` whenever
`z.re ∈ [a, b]` and `0 < z.im`, then:
1. There exists `ftilde : ℝ → ℝ` agreeing with `f` almost everywhere on `[a, b]` such that
   `ContDiffOn ℝ (m - 1) ftilde (Set.Icc a b)`, `iteratedDeriv (m - 1) ftilde` is
   `(M / π)`-Lipschitz on `[a, b]`, differentiable almost everywhere on `[a, b]`, and satisfies
   `|iteratedDeriv m ftilde x| ≤ M / π` almost everywhere on `[a, b]`;
2. `ContDiffOn ℝ m (fun E ↦ μ.real (Set.Iic E)) (Set.Icc a b)`. -/
theorem density_contDiff_and_cdf_contDiff_of_im_iteratedDeriv_bounded
    {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {a b M : ℝ} (hab : a < b) {m : ℕ} (hm : 1 ≤ m)
    (hbound : ∀ z : ℂ, z.re ∈ Set.Icc a b → 0 < z.im →
      |(iteratedDeriv m (resolventTransform μ) z).im| ≤ M) :
    (∃ ftilde : ℝ → ℝ, ftilde =ᵐ[volume.restrict (Set.Icc a b)] f ∧
      ContDiffOn ℝ (m - 1) ftilde (Set.Icc a b) ∧
      LipschitzOnWith (Real.toNNReal (M / Real.pi)) (iteratedDeriv (m - 1) ftilde) (Set.Icc a b) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
        DifferentiableAt ℝ (iteratedDeriv (m - 1) ftilde) x) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
        |iteratedDeriv m ftilde x| ≤ M / Real.pi)) ∧
    ContDiffOn ℝ m (fun E : ℝ ↦ μ.real (Set.Iic E)) (Set.Icc a b) := by
  obtain ⟨ftilde, hft_cd, hft_lip, hft_aediff, hft_deriv_le, hIoc_ft, hN_smooth⟩ :=
    exists_smooth_rep_and_cdf_of_im_iteratedDeriv_bounded hab hm hbound
  have hf_int := integrable_of_withDensity_ofReal hf_meas hf_nonneg hμ
  have hft_ae_eq : ftilde =ᵐ[volume.restrict (Set.Icc a b)] f := by
    have hint_eq : ∀ E ∈ Set.Icc a b, ∫ t in a..E, ftilde t = ∫ t in a..E, f t := fun E hE ↦ by
      rw [← hIoc_ft E hE,
        measureReal_Ioc_eq_intervalIntegral_of_withDensity hf_meas hf_nonneg hμ hE.1]
    have hf_d := (hf_int.intervalIntegrable (a := a) (b := b)).ae_hasDerivAt_integral
    have hft_d := (hft_cd.continuous.intervalIntegrable a b).ae_hasDerivAt_integral
    have hne_a : ∀ᵐ x ∂volume, x ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ x ∂volume, x ≠ b := by simp [ae_iff, measure_singleton]
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hf_d, hft_d, hne_a, hne_b] with x hfx hftx hxa hxb hxab
    have hx_uIcc : x ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab.le]
    have hx_oo : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hxab.1 hxa.symm, lt_of_le_of_ne hxab.2 hxb⟩
    exact ((hftx hx_uIcc a left_mem_uIcc).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds hx_oo.1 hx_oo.2) fun t ht ↦
        (hint_eq t ht).symm)).unique (hfx hx_uIcc a left_mem_uIcc)
  exact ⟨⟨ftilde, hft_ae_eq, hft_cd.contDiffOn, hft_lip, ae_restrict_of_ae hft_aediff,
    ae_restrict_of_ae (ae_of_all _ hft_deriv_le)⟩, hN_smooth⟩

end Papers.arxiv_2204_08660
