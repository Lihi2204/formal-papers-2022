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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2201_09411.SingularShowalter

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

/-!
# Green's Integral Operator on `L²[0, 1]` and Spectral Decomposition

Formalizes the Dirichlet Green's integral operator on `L²[0, 1]`, its orthonormal sine basis and
singular system, and Nashed type-II ill-posedness under standard Lean axioms (the Section 4.1
polynomial benchmark and covariance witness live in `Papers.arxiv_2201_09411.GreenBenchmark`):

1. **Unit-interval `L²` carrier and Green's kernel**: `unitIccMeasure` on `[0, 1]` and
   `greenKernel (s, t) = min s t - s t`, with symmetry, continuity, and `[0, 1/4]` bounds.
2. **Fredholm integral operator and Dirichlet BVP inversion**: pointwise integral transform
   `greenIntegralFun`, `C²` boundary-value inversion `∫₀¹ K(s, t) (-y''(t)) dt = y(s)` for
   `y(0) = y(1) = 0`, and bounded linear lift `greenOp` on `Lp ℝ 2 unitIccMeasure`.
3. **Sine Hilbert basis, singular system, and ill-posedness**: completeness of
   `√2 sin((j + 1) π t)` in `L²[0, 1]` via odd periodic extension on `AddCircle 2`, diagonal
   expansion, self-adjointness, injectivity, compactness, infinite-dimensional non-closed range,
   `IsSingularBasis` instantiation, and consecutive singular-value ratio bound `≤ 16`.

## Main declarations

* `Papers.arxiv_2201_09411.unitIccMeasure`, `Papers.arxiv_2201_09411.greenKernel`,
  `Papers.arxiv_2201_09411.greenIntegralFun`, `Papers.arxiv_2201_09411.greenOp`
* `Papers.arxiv_2201_09411.greenIntegralFun_neg_deriv_deriv_of_contDiffOn`,
  `Papers.arxiv_2201_09411.greenIntegralFun_neg_deriv_deriv`
* `Papers.arxiv_2201_09411.greenSineFun`, `Papers.arxiv_2201_09411.greenSineLp`,
  `Papers.arxiv_2201_09411.greenSingularVal`, `Papers.arxiv_2201_09411.greenSineBasis`,
  `Papers.arxiv_2201_09411.greenKerPerpBasis`, `Papers.arxiv_2201_09411.isSingularBasis_greenOp`
* `Papers.arxiv_2201_09411.isSelfAdjoint_greenOp`, `Papers.arxiv_2201_09411.ker_greenOp_eq_bot`,
  `Papers.arxiv_2201_09411.isCompactOperator_greenOp`,
  `Papers.arxiv_2201_09411.not_finite_range_greenOp`,
  `Papers.arxiv_2201_09411.not_isClosed_range_greenOp`,
  `Papers.arxiv_2201_09411.greenSingularVal_sq_ratio_le`

## Source correspondence

Formalizes Section 4.1 (Eq. (71), lines 953–965) of
`arXiv:2201.09411v1` (`ChenZhang.tex`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2201_09411
open scoped Papers.arxiv_2201_09411

/-! ### 1. Unit-Interval `L²` Carrier and Dirichlet Green's Kernel -/

/-- Lebesgue measure restricted to the closed unit interval `[0, 1]`. -/
noncomputable def unitIccMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIccMeasure_def :
    unitIccMeasure = MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

theorem unitIccMeasure_eq_restrict_Ioc :
    unitIccMeasure = MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [unitIccMeasure_def]
  exact Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm

scoped instance instIsFiniteMeasureUnitIccMeasure :
    MeasureTheory.IsFiniteMeasure unitIccMeasure := by
  rw [unitIccMeasure_def]
  exact isFiniteMeasure_restrict.mpr (by simp)

@[simp]
theorem unitIccMeasure_univ : unitIccMeasure Set.univ = 1 := by
  rw [unitIccMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma ae_mem_Icc_unitIccMeasure : ∀ᵐ t ∂unitIccMeasure, t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitIccMeasure_def]
  exact ae_restrict_mem measurableSet_Icc

/-- Integration against `unitIccMeasure` coincides with the interval integral on `0..1`. -/
theorem integral_unitIccMeasure (f : ℝ → ℝ) :
    ∫ t, f t ∂unitIccMeasure = ∫ t in (0 : ℝ)..1, f t := by
  rw [unitIccMeasure_eq_restrict_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Integrability against `unitIccMeasure` is equivalent to `IntervalIntegrable` on `0..1`. -/
theorem integrable_unitIccMeasure_iff (f : ℝ → ℝ) :
    Integrable f unitIccMeasure ↔ IntervalIntegrable f MeasureTheory.volume 0 1 := by
  rw [unitIccMeasure_eq_restrict_Ioc, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  rfl

/-- Every function continuous on `[0, 1]` belongs to `MemLp f 2 unitIccMeasure`. -/
theorem memLp_unitIccMeasure_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    MemLp f 2 unitIccMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f unitIccMeasure := by
    rw [unitIccMeasure_def]; exact hf.aestronglyMeasurable measurableSet_Icc
  refine MeasureTheory.memLp_of_bounded (a := -C) (b := C) ?_ hmeas 2
  filter_upwards [ae_mem_Icc_unitIccMeasure] with x hx
  exact abs_le.mp (by simpa [Real.norm_eq_abs] using hC x hx)

/-- The real `L²[0, 1]` inner product equals the interval integral `∫ t in 0..1, x t * y t`. -/
theorem inner_lp_unitIccMeasure (x y : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
    ⟪x, y⟫_ℝ = ∫ t in (0 : ℝ)..1, x t * y t := by
  rw [MeasureTheory.L2.inner_def, integral_unitIccMeasure]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp [mul_comm]

/-- Squared `L²[0, 1]` norm expressed as an interval integral on `0..1`. -/
theorem norm_sq_lp_unitIccMeasure (x : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
    ‖x‖ ^ 2 = ∫ t in (0 : ℝ)..1, (x t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lp_unitIccMeasure]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- The symmetric one-dimensional Dirichlet Green's kernel
`K(s, t) = s(1 - t)` for `s ≤ t` and `t(1 - s)` for `s > t`. -/
noncomputable def greenKernel (s t : ℝ) : ℝ :=
  if s ≤ t then s * (1 - t) else t * (1 - s)

theorem greenKernel_def :
    greenKernel = fun s t ↦ if s ≤ t then s * (1 - t) else t * (1 - s) := by rfl

@[simp]
theorem greenKernel_apply (s t : ℝ) :
    greenKernel s t = if s ≤ t then s * (1 - t) else t * (1 - s) := by rfl

theorem greenKernel_of_le {s t : ℝ} (h : s ≤ t) : greenKernel s t = s * (1 - t) := by
  rw [greenKernel_apply]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

theorem greenKernel_of_ge {s t : ℝ} (h : t ≤ s) : greenKernel s t = t * (1 - s) := by
  rw [greenKernel_apply]
  rcases h.eq_or_lt with rfl | hlt
  · simp
  · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hlt)

/-- Closed-form representation `greenKernel s t = min s t - s * t` on all of `ℝ²`. -/
theorem greenKernel_eq_min_sub_mul (s t : ℝ) : greenKernel s t = min s t - s * t := by
  by_cases h : s ≤ t
  · rw [greenKernel_of_le h, min_eq_left h]; ring
  · have hle : t ≤ s := le_of_not_ge h
    rw [greenKernel_of_ge hle, min_eq_right hle]; ring

/-- Symmetry `K(s, t) = K(t, s)` of the Dirichlet Green's kernel. -/
theorem greenKernel_symm (s t : ℝ) : greenKernel s t = greenKernel t s := by
  rw [greenKernel_eq_min_sub_mul, greenKernel_eq_min_sub_mul, min_comm, mul_comm]

/-- Joint continuity of `greenKernel` on `ℝ × ℝ`. -/
theorem continuous_greenKernel : Continuous (fun p : ℝ × ℝ ↦ greenKernel p.1 p.2) := by
  have hfn : (fun p : ℝ × ℝ ↦ greenKernel p.1 p.2) = fun p ↦ min p.1 p.2 - p.1 * p.2 := by
    ext p; exact greenKernel_eq_min_sub_mul p.1 p.2
  rw [hfn]
  exact (continuous_fst.min continuous_snd).sub (continuous_fst.mul continuous_snd)

theorem continuous_greenKernel_right (s : ℝ) : Continuous (greenKernel s) :=
  continuous_greenKernel.comp (continuous_const.prodMk continuous_id)

theorem continuous_greenKernel_left (t : ℝ) : Continuous (fun s ↦ greenKernel s t) :=
  continuous_greenKernel.comp (continuous_id.prodMk continuous_const)

theorem greenKernel_zero_left_of_nonneg {t : ℝ} (ht : 0 ≤ t) : greenKernel 0 t = 0 := by
  rw [greenKernel_of_le ht, zero_mul]

theorem greenKernel_one_left_of_le_one {t : ℝ} (ht : t ≤ 1) : greenKernel 1 t = 0 := by
  rw [greenKernel_of_ge ht, sub_self, mul_zero]

/-- Non-negativity of `greenKernel` on `[0, 1] × [0, 1]`. -/
theorem greenKernel_nonneg {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ greenKernel s t := by
  by_cases h : s ≤ t
  · rw [greenKernel_of_le h]; exact mul_nonneg hs.1 (sub_nonneg.mpr ht.2)
  · rw [greenKernel_of_ge (le_of_not_ge h)]; exact mul_nonneg ht.1 (sub_nonneg.mpr hs.2)

/-- Uniform upper bound `greenKernel s t ≤ 1 / 4` on `[0, 1] × [0, 1]`. -/
theorem greenKernel_le_quarter {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : greenKernel s t ≤ 1 / 4 := by
  by_cases h : s ≤ t
  · rw [greenKernel_of_le h]
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) hs.1
    nlinarith [sq_nonneg (s - 1 / 2)]
  · have hle : t ≤ s := le_of_not_ge h
    rw [greenKernel_of_ge hle]
    have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_left hle 1) ht.1
    nlinarith [sq_nonneg (t - 1 / 2)]

/-- Combined non-negativity and `1 / 4` bound on `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem greenKernel_bounds_on_prod {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    0 ≤ greenKernel p.1 p.2 ∧ greenKernel p.1 p.2 ≤ 1 / 4 :=
  ⟨greenKernel_nonneg hp.1 hp.2, greenKernel_le_quarter hp.1 hp.2⟩

/-! ### 2. Fredholm Integral Operator and Boundary-Value ODE Inversion -/

/-- Pointwise Dirichlet Green integral transform `(Kf)(s) = ∫₀¹ K(s, t) f(t) dt`. -/
noncomputable def greenIntegralFun (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, greenKernel s t * f t

theorem greenIntegralFun_def (f : ℝ → ℝ) :
    greenIntegralFun f = fun s ↦ ∫ t in (0 : ℝ)..1, greenKernel s t * f t := by rfl

@[simp]
theorem greenIntegralFun_apply (f : ℝ → ℝ) (s : ℝ) :
    greenIntegralFun f s = ∫ t in (0 : ℝ)..1, greenKernel s t * f t := by rfl

/-- Agreement of `greenIntegralFun` with Bochner integration against `unitIccMeasure`. -/
theorem greenIntegralFun_eq_integral_unitIccMeasure (f : ℝ → ℝ) (s : ℝ) :
    greenIntegralFun f s = ∫ t, greenKernel s t * f t ∂unitIccMeasure := by
  rw [greenIntegralFun_apply, integral_unitIccMeasure]

/-- Splitting `(Kf)(s)` at `s ∈ [0, 1]` into smooth left and right interval integrals. -/
theorem greenIntegralFun_split {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    greenIntegralFun f s =
      (1 - s) * (∫ t in (0 : ℝ)..s, t * f t) + s * (∫ t in s..1, (1 - t) * f t) := by
  have hk_int : IntervalIntegrable (fun t ↦ greenKernel s t * f t) MeasureTheory.volume 0 1 :=
    hf.continuousOn_mul (continuous_greenKernel_right s).continuousOn
  have h1 := hk_int.mono_set (Set.uIcc_subset_uIcc_left (by rwa [Set.uIcc_of_le zero_le_one]))
  have h2 := hk_int.mono_set (Set.uIcc_subset_uIcc_right (by rwa [Set.uIcc_of_le zero_le_one]))
  rw [greenIntegralFun_apply, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hL : (∫ t in (0 : ℝ)..s, greenKernel s t * f t) =
      (1 - s) * ∫ t in (0 : ℝ)..s, t * f t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hs.1] at ht; rw [greenKernel_of_ge ht.2]; ring
  have hR : (∫ t in s..1, greenKernel s t * f t) =
      s * ∫ t in s..1, (1 - t) * f t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hs.2] at ht; rw [greenKernel_of_le ht.1]; ring
  rw [hL, hR]

/-- Continuity of `greenIntegralFun f` on `[0, 1]` for every `f` integrable on `0..1`. -/
theorem continuousOn_greenIntegralFun {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1) :
    ContinuousOn (greenIntegralFun f) (Set.Icc 0 1) := by
  have htf : IntegrableOn (fun t ↦ t * f t) (Set.uIcc 0 1) MeasureTheory.volume := by
    rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hf.continuousOn_mul continuous_id'.continuousOn)
  have h1tf : IntegrableOn (fun t ↦ (1 - t) * f t) (Set.uIcc 0 1) MeasureTheory.volume := by
    rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hf.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn)
  have hc1 : ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..s, t * f t) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval htf
  have hc2 : ContinuousOn (fun s ↦ ∫ t in s..1, (1 - t) * f t) (Set.Icc 0 1) := by
    simpa [Set.uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval_left h1tf
  exact (((continuousOn_const.sub continuousOn_id).mul hc1).add
    (continuousOn_id.mul hc2)).congr fun s hs ↦ greenIntegralFun_split hf hs

/-- Dirichlet boundary-value ODE inversion under `ContDiffOn ℝ 2 y (Set.Icc 0 1)`: if `y(0) = 0`
and `y(1) = 0`, then `∫₀¹ K(s, t) (-y''(t)) dt = y(s)` for all `s ∈ [0, 1]`. -/
theorem greenIntegralFun_neg_deriv_deriv_of_contDiffOn {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 1)) (hy0 : y 0 = 0) (hy1 : y 1 = 0)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, greenKernel s t * (-deriv (deriv y) t)) = y s := by
  let dy : ℝ → ℝ := derivWithin y (Set.Icc 0 1)
  let d2y : ℝ → ℝ := derivWithin dy (Set.Icc 0 1)
  have hdy_cd : ContDiffOn ℝ 1 dy (Set.Icc 0 1) :=
    hy.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
  have hdy_cont : ContinuousOn dy (Set.Icc 0 1) := hdy_cd.continuousOn
  have hd2y_cont : ContinuousOn d2y (Set.Icc 0 1) :=
    hdy_cd.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  have hy_open : ContDiffOn ℝ 2 y (Set.Ioo 0 1) := hy.mono Set.Ioo_subset_Icc_self
  have hdy_open : ContDiffOn ℝ 1 (deriv y) (Set.Ioo 0 1) :=
    hy_open.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdy_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, dy t = deriv y t := fun t ht ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hd2y_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, d2y t = deriv (deriv y) t := fun t ht ↦ by
    have hev : dy =ᶠ[𝓝 t] deriv y := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hdy_eq u hu
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).trans hev.deriv_eq
  have hd_pair : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt y (dy t) t ∧ HasDerivAt dy (deriv (deriv y) t) t := fun t ht ↦ by
    have hy_d : HasDerivAt y (dy t) t := by
      rw [hdy_eq t ht]
      exact (hy_open.differentiableOn (by norm_num) t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht) |>.hasDerivAt
    have hdy_d : HasDerivAt dy (deriv (deriv y) t) t :=
      (((hdy_open.differentiableOn one_ne_zero t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht)).hasDerivAt).congr_of_eventuallyEq <| by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hdy_eq u hu
    exact ⟨hy_d, hdy_d⟩
  have hd2y_int : IntervalIntegrable (fun t ↦ -deriv (deriv y) t) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    change Integrable (fun t ↦ -deriv (deriv y) t) (MeasureTheory.volume.restrict (Set.Ioc 0 1))
    rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact (hd2y_cont.neg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun t ht ↦ neg_inj.mpr (hd2y_eq t ht)) measurableSet_Ioo
  rcases hs.1.eq_or_lt with rfl | hs0
  · rw [hy0]
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [greenKernel_zero_left_of_nonneg ht.1, zero_mul]
  rcases hs.2.eq_or_lt with rfl | hs1
  · rw [hy1]
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [greenKernel_one_left_of_le_one ht.2, zero_mul]
  rw [← greenIntegralFun_apply, greenIntegralFun_split hd2y_int hs]
  let F₁ : ℝ → ℝ := fun t ↦ y t - t * dy t
  have hF₁_cont : ContinuousOn F₁ (Set.Icc 0 s) :=
    (hy.continuousOn.mono (Set.Icc_subset_Icc_right hs.2)).sub
      (continuousOn_id.mul (hdy_cont.mono (Set.Icc_subset_Icc_right hs.2)))
  have hF₁_deriv : ∀ t ∈ Set.Ioo 0 s, HasDerivAt F₁ (t * -deriv (deriv y) t) t := fun t ht ↦ by
    obtain ⟨hy_d, hdy_d⟩ := hd_pair t ⟨ht.1, ht.2.trans hs1⟩
    exact (hy_d.sub ((hasDerivAt_id' t).mul hdy_d)).congr_deriv (by ring)
  have hF₁_int : IntervalIntegrable (fun t ↦ t * -deriv (deriv y) t) MeasureTheory.volume 0 s :=
    (hd2y_int.mono_set (Set.uIcc_subset_uIcc_left
      (by rwa [Set.uIcc_of_le zero_le_one]))).continuousOn_mul continuous_id'.continuousOn
  have hint1 : (∫ t in (0 : ℝ)..s, t * -deriv (deriv y) t) = y s - s * dy s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0.le hF₁_cont hF₁_deriv hF₁_int]
    simp [F₁, hy0]
  let F₂ : ℝ → ℝ := fun t ↦ -y t - (1 - t) * dy t
  have hF₂_cont : ContinuousOn F₂ (Set.Icc s 1) :=
    (hy.continuousOn.neg.mono (Set.Icc_subset_Icc_left hs.1)).sub
      ((continuousOn_const.sub continuousOn_id).mul (hdy_cont.mono (Set.Icc_subset_Icc_left hs.1)))
  have hF₂_deriv : ∀ t ∈ Set.Ioo s 1, HasDerivAt F₂ ((1 - t) * -deriv (deriv y) t) t :=
    fun t ht ↦ by
      obtain ⟨hy_d, hdy_d⟩ := hd_pair t ⟨hs0.trans ht.1, ht.2⟩
      have h1mt : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
        norm_num
      exact (hy_d.neg.sub (h1mt.mul hdy_d)).congr_deriv (by ring)
  have hF₂_int :
      IntervalIntegrable (fun t ↦ (1 - t) * -deriv (deriv y) t) MeasureTheory.volume s 1 :=
    (hd2y_int.mono_set (Set.uIcc_subset_uIcc_right
      (by rwa [Set.uIcc_of_le zero_le_one]))).continuousOn_mul
      (by fun_prop : Continuous fun t : ℝ ↦ 1 - t).continuousOn
  have hint2 : (∫ t in s..1, (1 - t) * -deriv (deriv y) t) = y s + (1 - s) * dy s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs1.le hF₂_cont hF₂_deriv hF₂_int]
    simp [F₂, hy1]; ring
  rw [hint1, hint2]; ring

/-- Global `C²` corollary of Dirichlet boundary-value ODE inversion on `[0, 1]`. -/
theorem greenIntegralFun_neg_deriv_deriv {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (hy0 : y 0 = 0) (hy1 : y 1 = 0) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, greenKernel s t * (-deriv (deriv y) t)) = y s :=
  greenIntegralFun_neg_deriv_deriv_of_contDiffOn hy.contDiffOn hy0 hy1 hs

private lemma integral_abs_le_lp_norm (x : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
    (∫ t, |x t| ∂unitIccMeasure) ≤ ‖x‖ := by
  have hx_int : Integrable (fun t ↦ |x t|) unitIccMeasure :=
    ((Lp.memLp x).integrable one_le_two).abs
  have hx2_int : Integrable (fun t ↦ (x t) ^ 2) unitIccMeasure := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp x).integrable_norm_pow' (p := 2)
  set M : ℝ := ∫ t, |x t| ∂unitIccMeasure
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hsq_nn : 0 ≤ ∫ t, (|x t| - M) ^ 2 ∂unitIccMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun t ↦ (x t) ^ 2 - 2 * M * |x t|) unitIccMeasure :=
    hx2_int.sub (hx_int.const_mul (2 * M))
  have hexp : (fun t ↦ (|x t| - M) ^ 2) =
      fun t ↦ ((x t) ^ 2 - 2 * M * |x t|) + M ^ 2 := by
    ext t
    linarith [sq_abs (x t), sq (|x t| - M)]
  rw [hexp, integral_add hsub_int (integrable_const _)] at hsq_nn
  have hsub_eq : (∫ t, (x t) ^ 2 - 2 * M * |x t| ∂unitIccMeasure) =
      (∫ t, (x t) ^ 2 ∂unitIccMeasure) - 2 * M * M := by
    rw [integral_sub hx2_int (hx_int.const_mul (2 * M)), integral_const_mul]
  rw [hsub_eq, integral_const] at hsq_nn
  have huniv : unitIccMeasure.real Set.univ = 1 := by simp [Measure.real]
  rw [huniv, one_smul, integral_unitIccMeasure (fun t ↦ (x t) ^ 2),
    ← norm_sq_lp_unitIccMeasure x] at hsq_nn
  exact (sq_le_sq₀ hM_nn (norm_nonneg x)).mp (by nlinarith)

private lemma integrable_greenKernel_mul (x : MeasureTheory.Lp ℝ 2 unitIccMeasure) (s : ℝ) :
    Integrable (fun t ↦ greenKernel s t * x t) unitIccMeasure := by
  rw [integrable_unitIccMeasure_iff]
  exact ((integrable_unitIccMeasure_iff x).mp
    ((Lp.memLp x).integrable one_le_two)).continuousOn_mul
    (continuous_greenKernel_right s).continuousOn

private lemma abs_greenIntegralFun_le_quarter_norm (x : MeasureTheory.Lp ℝ 2 unitIccMeasure)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |greenIntegralFun x s| ≤ (1 / 4 : ℝ) * ‖x‖ := by
  have hx_int : Integrable (fun t ↦ |x t|) unitIccMeasure :=
    ((Lp.memLp x).integrable one_le_two).abs
  rw [greenIntegralFun_eq_integral_unitIccMeasure, ← Real.norm_eq_abs]
  calc ‖∫ t, greenKernel s t * x t ∂unitIccMeasure‖
      ≤ ∫ t, ‖greenKernel s t * x t‖ ∂unitIccMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (1 / 4 : ℝ) * |x t| ∂unitIccMeasure := by
        refine integral_mono_ae (integrable_greenKernel_mul x s).norm
          (hx_int.const_mul (1 / 4)) ?_
        filter_upwards [ae_mem_Icc_unitIccMeasure] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenKernel_nonneg hs ht)]
        exact mul_le_mul_of_nonneg_right (greenKernel_le_quarter hs ht) (abs_nonneg _)
    _ = (1 / 4 : ℝ) * ∫ t, |x t| ∂unitIccMeasure := integral_const_mul _ _
    _ ≤ (1 / 4 : ℝ) * ‖x‖ :=
        mul_le_mul_of_nonneg_left (integral_abs_le_lp_norm x) (by norm_num)

private lemma memLp_greenIntegralFun (x : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
    MemLp (greenIntegralFun x) 2 unitIccMeasure :=
  memLp_unitIccMeasure_of_continuousOn <|
    continuousOn_greenIntegralFun
      ((integrable_unitIccMeasure_iff x).mp ((Lp.memLp x).integrable one_le_two))

private lemma greenIntegralFun_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[unitIccMeasure] g) (s : ℝ) :
    greenIntegralFun f s = greenIntegralFun g s := by
  rw [greenIntegralFun_eq_integral_unitIccMeasure, greenIntegralFun_eq_integral_unitIccMeasure]
  exact integral_congr_ae (hfg.mono fun t ht ↦ by dsimp only; rw [ht])

private noncomputable def greenLinearMap :
    MeasureTheory.Lp ℝ 2 unitIccMeasure →ₗ[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure where
  toFun x := (memLp_greenIntegralFun x).toLp (greenIntegralFun x)
  map_add' x y := by
    rw [Lp.ext_iff]
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.symm <| (Lp.coeFn_add _ _).trans ?_)
    refine ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).trans
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Pi.add_apply, greenIntegralFun_congr_ae (Lp.coeFn_add x y) s,
      greenIntegralFun_eq_integral_unitIccMeasure, greenIntegralFun_eq_integral_unitIccMeasure,
      greenIntegralFun_eq_integral_unitIccMeasure,
      ← integral_add (integrable_greenKernel_mul x s) (integrable_greenKernel_mul y s)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp [Pi.add_apply]; ring)
  map_smul' c x := by
    rw [RingHom.id_apply, Lp.ext_iff]
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.symm <| (Lp.coeFn_smul _ _).trans ?_)
    refine ((MemLp.coeFn_toLp _).const_smul c).trans (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, greenIntegralFun_congr_ae (Lp.coeFn_smul c x) s,
      greenIntegralFun_eq_integral_unitIccMeasure, greenIntegralFun_eq_integral_unitIccMeasure,
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by dsimp [Pi.smul_apply]; ring)

/-- The bounded Fredholm integral operator `(Ax)(s) = ∫₀¹ K(s, t) x(t) dt` on
`Lp ℝ 2 unitIccMeasure`. -/
noncomputable def greenOp :
    MeasureTheory.Lp ℝ 2 unitIccMeasure →L[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure :=
  greenLinearMap.mkContinuous (1 / 4) fun x ↦ by
    have hsq : ‖greenLinearMap x‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖x‖) ^ 2 := by
      rw [norm_sq_lp_unitIccMeasure, ← integral_unitIccMeasure]
      have hae : (fun t ↦ (greenLinearMap x t) ^ 2) =ᵐ[unitIccMeasure]
          fun t ↦ (greenIntegralFun x t) ^ 2 :=
        (MemLp.coeFn_toLp (memLp_greenIntegralFun x)).mono fun t ht ↦ by
          dsimp only [greenLinearMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [ht]
      rw [integral_congr_ae hae]
      have hint : Integrable (fun t ↦ (greenIntegralFun x t) ^ 2) unitIccMeasure := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_greenIntegralFun x).integrable_norm_pow' (p := 2)
      calc (∫ t, (greenIntegralFun x t) ^ 2 ∂unitIccMeasure)
          ≤ ∫ _, ((1 / 4 : ℝ) * ‖x‖) ^ 2 ∂unitIccMeasure := by
            refine integral_mono_ae hint (integrable_const _) ?_
            filter_upwards [ae_mem_Icc_unitIccMeasure] with s hs
            rw [← sq_abs (greenIntegralFun x s)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_greenIntegralFun_le_quarter_norm x hs) 2
        _ = ((1 / 4 : ℝ) * ‖x‖) ^ 2 := by
            rw [integral_const]
            have huniv : unitIccMeasure.real Set.univ = 1 := by simp [Measure.real]
            rw [huniv, one_smul]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Almost-everywhere pointwise integral representation of `greenOp x` on `[0, 1]`. -/
theorem coeFn_greenOp (x : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
    (greenOp x : ℝ → ℝ) =ᵐ[unitIccMeasure] fun s ↦ ∫ t in (0 : ℝ)..1, greenKernel s t * x t :=
  MemLp.coeFn_toLp (memLp_greenIntegralFun x)

theorem coeFn_greenOp_eq_greenIntegralFun (x : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
    (greenOp x : ℝ → ℝ) =ᵐ[unitIccMeasure] greenIntegralFun x :=
  MemLp.coeFn_toLp (memLp_greenIntegralFun x)

/-! ### 3. Dirichlet Sine Basis, Spectral Expansion, and Ill-Posedness of `greenOp` -/

/-- Normalized Dirichlet sine eigenfunctions `u_j(t) = √2 sin((j + 1) π t)` on `[0, 1]`. -/
noncomputable def greenSineFun (j : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * t)

theorem greenSineFun_def (j : ℕ) :
    greenSineFun j = fun t ↦ Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * t) := by rfl

@[simp]
theorem greenSineFun_apply (j : ℕ) (t : ℝ) :
    greenSineFun j t = Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * t) := by rfl

theorem contDiff_greenSineFun (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (greenSineFun j) := by
  rw [greenSineFun_def]
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

theorem continuous_greenSineFun (j : ℕ) : Continuous (greenSineFun j) :=
  (contDiff_greenSineFun j).continuous

theorem greenSineFun_zero (j : ℕ) : greenSineFun j 0 = 0 := by simp [greenSineFun_apply]

theorem greenSineFun_one (j : ℕ) : greenSineFun j 1 = 0 := by
  rw [greenSineFun_apply, mul_one]
  have hcast : ((j : ℝ) + 1) * Real.pi = ((j + 1 : ℕ) : ℝ) * Real.pi := by push_cast; rfl
  rw [hcast, Real.sin_nat_mul_pi, mul_zero]

private lemma hasDerivAt_greenSineFun (j : ℕ) (t : ℝ) :
    HasDerivAt (greenSineFun j)
      (Real.sqrt 2 * (((j : ℝ) + 1) * Real.pi) * Real.cos (((j : ℝ) + 1) * Real.pi * t)) t := by
  rw [greenSineFun_def]
  have hlin : HasDerivAt (fun u : ℝ ↦ ((j : ℝ) + 1) * Real.pi * u)
      (((j : ℝ) + 1) * Real.pi) t := by
    simpa using (hasDerivAt_id' t).const_mul (((j : ℝ) + 1) * Real.pi)
  exact ((Real.hasDerivAt_sin _).comp t hlin |>.const_mul (Real.sqrt 2)).congr_deriv (by ring)

theorem deriv_greenSineFun (j : ℕ) (t : ℝ) :
    deriv (greenSineFun j) t =
      Real.sqrt 2 * (((j : ℝ) + 1) * Real.pi) * Real.cos (((j : ℝ) + 1) * Real.pi * t) :=
  (hasDerivAt_greenSineFun j t).deriv

theorem deriv_deriv_greenSineFun (j : ℕ) (t : ℝ) :
    deriv (deriv (greenSineFun j)) t =
      -(((j : ℝ) + 1) * Real.pi) ^ 2 * greenSineFun j t := by
  have hfn : deriv (greenSineFun j) =
      fun u ↦ Real.sqrt 2 * (((j : ℝ) + 1) * Real.pi) * Real.cos (((j : ℝ) + 1) * Real.pi * u) :=
    funext (deriv_greenSineFun j)
  have hlin : HasDerivAt (fun u : ℝ ↦ ((j : ℝ) + 1) * Real.pi * u)
      (((j : ℝ) + 1) * Real.pi) t := by
    simpa using (hasDerivAt_id' t).const_mul (((j : ℝ) + 1) * Real.pi)
  have hd : HasDerivAt (deriv (greenSineFun j))
      (-(((j : ℝ) + 1) * Real.pi) ^ 2 * greenSineFun j t) t := by
    rw [hfn]
    refine ((Real.hasDerivAt_cos _).comp t hlin |>.const_mul
      (Real.sqrt 2 * (((j : ℝ) + 1) * Real.pi))).congr_deriv ?_
    rw [greenSineFun_apply]; ring
  exact hd.deriv

theorem memLp_greenSineFun (j : ℕ) : MemLp (greenSineFun j) 2 unitIccMeasure :=
  memLp_unitIccMeasure_of_continuousOn (continuous_greenSineFun j).continuousOn

/-- Lift of `greenSineFun j` into `Lp ℝ 2 unitIccMeasure`. -/
noncomputable def greenSineLp (j : ℕ) : MeasureTheory.Lp ℝ 2 unitIccMeasure :=
  (memLp_greenSineFun j).toLp (greenSineFun j)

theorem greenSineLp_def (j : ℕ) :
    greenSineLp j = (memLp_greenSineFun j).toLp (greenSineFun j) := by rfl

theorem coeFn_greenSineLp (j : ℕ) :
    (greenSineLp j : ℝ → ℝ) =ᵐ[unitIccMeasure] greenSineFun j :=
  MemLp.coeFn_toLp (memLp_greenSineFun j)

theorem inner_greenSineLp_eq_integral (x : MeasureTheory.Lp ℝ 2 unitIccMeasure) (j : ℕ) :
    ⟪x, greenSineLp j⟫_ℝ = ∫ t in (0 : ℝ)..1, x t * greenSineFun j t := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t ↦ ⟪x t, greenSineLp j t⟫_ℝ) =ᵐ[unitIccMeasure]
      fun t ↦ x t * greenSineFun j t :=
    (coeFn_greenSineLp j).mono fun t ht ↦ by
      dsimp only; rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_unitIccMeasure]

/-- Singular values `λ_j = 1 / ((j + 1) π)²` of `greenOp`. -/
noncomputable def greenSingularVal (j : ℕ) : ℝ :=
  1 / (((j : ℝ) + 1) * Real.pi) ^ 2

theorem greenSingularVal_def :
    greenSingularVal = fun j : ℕ ↦ 1 / (((j : ℝ) + 1) * Real.pi) ^ 2 := by rfl

@[simp]
theorem greenSingularVal_apply (j : ℕ) :
    greenSingularVal j = 1 / (((j : ℝ) + 1) * Real.pi) ^ 2 := by rfl

theorem greenSingularVal_pos (j : ℕ) : 0 < greenSingularVal j := by
  rw [greenSingularVal_apply]
  have hj : 0 < ((j : ℝ) + 1) * Real.pi := mul_pos (by positivity) Real.pi_pos
  positivity

theorem greenSingularVal_ne_zero (j : ℕ) : greenSingularVal j ≠ 0 :=
  (greenSingularVal_pos j).ne'

theorem antitone_greenSingularVal : Antitone greenSingularVal := by
  intro i j hij
  rw [greenSingularVal_apply, greenSingularVal_apply]
  have hi : 0 < ((i : ℝ) + 1) * Real.pi := mul_pos (by positivity) Real.pi_pos
  have hle : ((i : ℝ) + 1) * Real.pi ≤ ((j : ℝ) + 1) * Real.pi :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 1) Real.pi_pos.le
  exact one_div_le_one_div_of_le (sq_pos_of_pos hi) (pow_le_pow_left₀ hi.le hle 2)

theorem tendsto_greenSingularVal : Filter.Tendsto greenSingularVal Filter.atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1) * Real.pi) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
  have h2 : Tendsto (fun j : ℕ ↦ (((j : ℝ) + 1) * Real.pi) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  exact (tendsto_inv_atTop_zero.comp h2).congr fun j ↦ by simp [greenSingularVal_apply]

/-- Consecutive singular-value ratio bound `(λ_j)² ≤ 16 (λ_{j+1})²` for all `j : ℕ`. -/
theorem greenSingularVal_sq_ratio_le (j : ℕ) :
    (greenSingularVal j) ^ 2 ≤ 16 * (greenSingularVal (j + 1)) ^ 2 := by
  rw [greenSingularVal_apply, greenSingularVal_apply]
  push_cast
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hj2 : 0 < (j : ℝ) + 1 + 1 := by positivity
  rw [div_pow, div_pow, one_pow, ← pow_mul, ← pow_mul, mul_div_assoc', mul_one,
    div_le_div_iff₀ (pow_pos (mul_pos hj1 hpi) 4) (pow_pos (mul_pos hj2 hpi) 4), one_mul]
  have hle : ((j : ℝ) + 1 + 1) * Real.pi ≤ 2 * (((j : ℝ) + 1) * Real.pi) := by nlinarith
  calc (((j : ℝ) + 1 + 1) * Real.pi) ^ 4
      ≤ (2 * (((j : ℝ) + 1) * Real.pi)) ^ 4 := pow_le_pow_left₀ (mul_pos hj2 hpi).le hle 4
    _ = 16 * (((j : ℝ) + 1) * Real.pi) ^ 4 := by ring

/-- Eigenvalue equation `greenOp (greenSineLp j) = greenSingularVal j • greenSineLp j` deduced
from Dirichlet boundary-value ODE inversion. -/
theorem greenOp_greenSineLp (j : ℕ) :
    greenOp (greenSineLp j) = greenSingularVal j • greenSineLp j := by
  set w : ℝ := ((j : ℝ) + 1) * Real.pi
  have hw_pos : 0 < w := mul_pos (by positivity) Real.pi_pos
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      greenIntegralFun (greenSineFun j) s = greenSingularVal j * greenSineFun j s := by
    intro s hs
    have hinv := greenIntegralFun_neg_deriv_deriv
      ((contDiff_greenSineFun j).of_le (by simp)) (greenSineFun_zero j) (greenSineFun_one j) hs
    have hcongr : (∫ t in (0 : ℝ)..1, greenKernel s t * (-deriv (deriv (greenSineFun j)) t)) =
        w ^ 2 * greenIntegralFun (greenSineFun j) s := by
      rw [greenIntegralFun_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [deriv_deriv_greenSineFun j t]; dsimp only [w]; ring
    rw [hcongr] at hinv
    rw [greenSingularVal_apply, ← hinv]; dsimp only [w]
    have hne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
    field_simp [hne]
  rw [Lp.ext_iff]
  have h1 : (greenOp (greenSineLp j) : ℝ → ℝ) =ᵐ[unitIccMeasure]
      greenIntegralFun (greenSineFun j) :=
    (coeFn_greenOp_eq_greenIntegralFun _).trans
      (Filter.Eventually.of_forall fun s ↦ greenIntegralFun_congr_ae (coeFn_greenSineLp j) s)
  have h2 : ((greenSingularVal j • greenSineLp j : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
      ℝ → ℝ) =ᵐ[unitIccMeasure] fun s ↦ greenSingularVal j * greenSineFun j s :=
    (Lp.coeFn_smul _ _).trans ((coeFn_greenSineLp j).const_smul (greenSingularVal j))
  refine h1.trans (EventuallyEq.trans ?_ h2.symm)
  filter_upwards [ae_mem_Icc_unitIccMeasure] with s hs using hpt s hs

private lemma integral_cos_int_mul_pi {m : ℤ} (hm : m ≠ 0) :
    (∫ t in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t)) = 0 := by
  set c : ℝ := (m : ℝ) * Real.pi
  have hc_ne : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_pos.ne'
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ Real.sin (c * u) / c) (Real.cos (c * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c t := by simpa using (hasDerivAt_id' t).const_mul c
    exact ((Real.hasDerivAt_sin _).comp t hlin |>.div_const c).congr_deriv (by field_simp [hc_ne])
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (c * t)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (c * t)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [c, mul_zero, mul_one, Real.sin_zero, Real.sin_int_mul_pi, zero_div, sub_self]

/-- Orthonormality of `{greenSineLp j}_{j : ℕ}` in `Lp ℝ 2 unitIccMeasure`. -/
theorem orthonormal_greenSineLp : Orthonormal ℝ greenSineLp := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [inner_greenSineLp_eq_integral]
  have hae : (fun t ↦ greenSineLp j t * greenSineFun k t) =ᵐ[unitIccMeasure]
      fun t ↦ greenSineFun j t * greenSineFun k t :=
    (coeFn_greenSineLp j).mono fun t ht ↦ by dsimp only; rw [ht]
  rw [← integral_unitIccMeasure, integral_congr_ae hae, integral_unitIccMeasure]
  have hprod : (fun t : ℝ ↦ greenSineFun j t * greenSineFun k t) =
      fun t : ℝ ↦ Real.cos ((↑((j : ℤ) - (k : ℤ)) : ℝ) * Real.pi * t) -
        Real.cos ((↑((j : ℤ) + (k : ℤ) + 2) : ℝ) * Real.pi * t) := by
    ext t; rw [greenSineFun_apply, greenSineFun_apply]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have htrig := Real.two_mul_sin_mul_sin (((j : ℝ) + 1) * Real.pi * t)
      (((k : ℝ) + 1) * Real.pi * t)
    have hsub : ((j : ℝ) + 1) * Real.pi * t - ((k : ℝ) + 1) * Real.pi * t =
        (↑((j : ℤ) - (k : ℤ)) : ℝ) * Real.pi * t := by push_cast; ring
    have hadd : ((j : ℝ) + 1) * Real.pi * t + ((k : ℝ) + 1) * Real.pi * t =
        (↑((j : ℤ) + (k : ℤ) + 2) : ℝ) * Real.pi * t := by push_cast; ring
    calc Real.sqrt 2 * Real.sin (((j : ℝ) + 1) * Real.pi * t) *
            (Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * t))
        = (Real.sqrt 2 * Real.sqrt 2) * Real.sin (((j : ℝ) + 1) * Real.pi * t) *
            Real.sin (((k : ℝ) + 1) * Real.pi * t) := by ring
      _ = _ := by rw [hsq, htrig, hsub, hadd]
  have hc1 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((↑((j : ℤ) - (k : ℤ)) : ℝ) * Real.pi * t))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hc2 : IntervalIntegrable
      (fun t : ℝ ↦ Real.cos ((↑((j : ℤ) + (k : ℤ) + 2) : ℝ) * Real.pi * t))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [hprod, intervalIntegral.integral_sub hc1 hc2,
    integral_cos_int_mul_pi (m := (j : ℤ) + (k : ℤ) + 2) (by omega), sub_zero]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [hjk, ↓reduceIte]
    exact integral_cos_int_mul_pi (m := (j : ℤ) - (k : ℤ)) (by omega)

private noncomputable def oddExtUnit (g : ℝ → ℝ) : ℝ → ℂ := by
  classical
  exact (Set.Ioi (0 : ℝ)).piecewise (fun x ↦ (g x : ℂ)) fun x ↦ -(g (-x) : ℂ)

private lemma oddExtUnit_of_pos {g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    oddExtUnit g x = (g x : ℂ) := by
  classical exact Set.piecewise_eq_of_mem _ _ _ hx

private lemma oddExtUnit_of_nonpos {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    oddExtUnit g x = -(g (-x) : ℂ) := by
  classical exact Set.piecewise_eq_of_notMem _ _ _ (not_lt.mpr hx)

private lemma memLp_oddExtUnit (g : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
    MemLp (oddExtUnit g) 2 (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
  classical
  have hg_Ioc : MemLp g 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [← unitIccMeasure_eq_restrict_Ioc]; exact Lp.memLp g
  have hset1 : Set.Ioi (0 : ℝ) ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.1], hx.2⟩⟩
  have hset2 : (Set.Ioi (0 : ℝ))ᶜ ∩ Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioi, not_lt, Set.mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
  refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Ioi, hset1]; exact hg_Ioc.ofReal
  · rw [Measure.restrict_restrict measurableSet_Ioi.compl, hset2]
    have hpre : Neg.neg ⁻¹' Set.Ico (0 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      exact ⟨fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
    have hmp : MeasurePreserving Neg.neg (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 0))
        (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      have h := ((MeasureTheory.volume : Measure ℝ).measurePreserving_neg).restrict_preimage
        (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
      rwa [hpre] at h
    have hg_Ico : MemLp g 2 (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rwa [Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Ioc]
    exact (hg_Ico.ofReal.comp_measurePreserving hmp).neg

private lemma fourier_sub_fourier_neg_two (n : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle ((1 : ℝ) - -1)) -
        fourier (-n) ((-x : ℝ) : AddCircle ((1 : ℝ) - -1)) =
      -2 * Complex.I * (Real.sin ((n : ℝ) * Real.pi * x) : ℂ) := by
  set Y : ℂ := (((n : ℝ) * Real.pi * x : ℝ) : ℂ)
  have hrhs : -2 * Complex.I *
      ((Complex.exp (-Y * Complex.I) - Complex.exp (Y * Complex.I)) * Complex.I / 2) =
      Complex.exp (-Y * Complex.I) - Complex.exp (Y * Complex.I) := by
    linear_combination -(Complex.exp (-Y * Complex.I) - Complex.exp (Y * Complex.I)) * Complex.I_sq
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_sin, Complex.sin, hrhs]
  have he1 : 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑((1 : ℝ) - -1) = -Y * Complex.I := by
    simp only [Y]; push_cast; rw [show (1 : ℂ) - -1 = 2 by ring]; field_simp
  have he2 : 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑(-x) / ↑((1 : ℝ) - -1) = Y * Complex.I := by
    simp only [Y]; push_cast; rw [show (1 : ℂ) - -1 = 2 by ring]; field_simp
  rw [he1, he2]

/-- Completeness of the Dirichlet sine functions `{greenSineLp j}` in `Lp ℝ 2 unitIccMeasure`. -/
theorem orthogonal_span_greenSineLp_eq_bot :
    (Submodule.span ℝ (Set.range greenSineLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hsin_zero : ∀ j : ℕ,
      (∫ x in (0 : ℝ)..1, g x * Real.sin (((j : ℝ) + 1) * Real.pi * x)) = 0 := fun j ↦ by
    have h0 : ⟪g, greenSineLp j⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [inner_greenSineLp_eq_integral] at h0
    have hpull : (∫ x in (0 : ℝ)..1, g x * greenSineFun j x) =
        Real.sqrt 2 * ∫ x in (0 : ℝ)..1, g x * Real.sin (((j : ℝ) + 1) * Real.pi * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [greenSineFun_apply]; ring
    rw [hpull] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hG_mem : MemLp (oddExtUnit g) 2 (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    memLp_oddExtUnit g
  have hG_ii : IntervalIntegrable (oddExtUnit g) MeasureTheory.volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hG_mem.integrable one_le_two)
  have hgi : IntervalIntegrable (fun x : ℝ ↦ (g x : ℂ)) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    change Integrable (fun x : ℝ ↦ (g x : ℂ)) (MeasureTheory.volume.restrict (Set.Ioc 0 1))
    rw [← unitIccMeasure_eq_restrict_Ioc]
    exact (Lp.memLp g).ofReal.integrable one_le_two
  have hfc_zero : ∀ n : ℤ, fourierCoeffOn hab (oddExtUnit g) n = 0 := fun n ↦ by
    set F : ℝ → ℂ := fun x ↦ fourier (-n) (x : AddCircle ((1 : ℝ) - -1))
    have hFc : Continuous F := (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
    have hFG_ii : IntervalIntegrable (fun x ↦ F x * oddExtUnit g x) MeasureTheory.volume (-1) 1 :=
      hG_ii.continuousOn_mul hFc.continuousOn
    have hintL : IntervalIntegrable (fun x ↦ F x * oddExtUnit g x) MeasureTheory.volume (-1) 0 :=
      hFG_ii.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hab.le]; norm_num))
    have hintR : IntervalIntegrable (fun x ↦ F x * oddExtUnit g x) MeasureTheory.volume 0 1 :=
      hFG_ii.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hab.le]; norm_num))
    have hint1 : IntervalIntegrable (fun x ↦ F x * (g x : ℂ)) MeasureTheory.volume 0 1 :=
      hgi.continuousOn_mul hFc.continuousOn
    have hint2 : IntervalIntegrable (fun x ↦ F (-x) * -(g x : ℂ)) MeasureTheory.volume 0 1 :=
      hgi.neg.continuousOn_mul (hFc.comp continuous_neg).continuousOn
    have hleft : (∫ x in (-1 : ℝ)..0, F x * oddExtUnit g x) =
        ∫ x in (0 : ℝ)..1, F (-x) * -(g x : ℂ) := by
      have hcongr : (∫ x in (-1 : ℝ)..0, F x * oddExtUnit g x) =
          ∫ x in (-1 : ℝ)..0, F x * -(g (-x) : ℂ) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hx; rw [oddExtUnit_of_nonpos hx.2]
      have hsub := intervalIntegral.integral_comp_neg (fun x ↦ F (-x) * -(g x : ℂ))
        (a := (-1 : ℝ)) (b := 0)
      simp only [neg_zero, neg_neg] at hsub
      exact hcongr.trans hsub
    have hright : (∫ x in (0 : ℝ)..1, F x * oddExtUnit g x) =
        ∫ x in (0 : ℝ)..1, F x * (g x : ℂ) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hx; exact congrArg (F x * ·) (oddExtUnit_of_pos hx.1))
    rw [fourierCoeffOn_eq_integral]
    simp_rw [smul_eq_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hleft, hright,
      ← intervalIntegral.integral_add hint2 hint1]
    have hpt : (fun x : ℝ ↦ F (-x) * -(g x : ℂ) + F x * (g x : ℂ)) =
        fun x : ℝ ↦ (-2 * Complex.I) * ((g x * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
      ext x
      have hdiff : F (-x) * -(g x : ℂ) + F x * (g x : ℂ) = (F x - F (-x)) * (g x : ℂ) := by ring
      rw [hdiff, fourier_sub_fourier_neg_two n x, Complex.ofReal_mul]; ring
    rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hreal_zero : (∫ x in (0 : ℝ)..1, g x * Real.sin ((n : ℝ) * Real.pi * x)) = 0 := by
      cases n with
      | ofNat k =>
        cases k with
        | zero => simp
        | succ j =>
          have hcast : ((Int.ofNat (j + 1) : ℤ) : ℝ) = (j : ℝ) + 1 := by simp
          rw [hcast]; exact hsin_zero j
      | negSucc j =>
        have hfn : (fun x : ℝ ↦ g x * Real.sin (((Int.negSucc j : ℤ) : ℝ) * Real.pi * x)) =
            fun x : ℝ ↦ -(g x * Real.sin (((j : ℝ) + 1) * Real.pi * x)) := by
          ext x; rw [Int.cast_negSucc, Nat.cast_succ]
          rw [show -((j : ℝ) + 1) * Real.pi * x = -(((j : ℝ) + 1) * Real.pi * x) by ring,
            Real.sin_neg, mul_neg]
        rw [hfn, intervalIntegral.integral_neg, hsin_zero j, neg_zero]
    rw [hreal_zero, Complex.ofReal_zero, mul_zero, smul_zero]
  have hparseval := tsum_sq_fourierCoeffOn hab hG_mem
  simp only [hfc_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero, smul_eq_mul] at hparseval
  have hint_all : (∫ x in (-1 : ℝ)..1, ‖oddExtUnit g x‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hparseval.symm).resolve_left (by norm_num)
  have hG2_ii : IntervalIntegrable (fun x ↦ ‖oddExtUnit g x‖ ^ 2) MeasureTheory.volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hG_mem.integrable_norm_pow' (p := 2))
  have hG2_L : IntervalIntegrable (fun x ↦ ‖oddExtUnit g x‖ ^ 2) MeasureTheory.volume (-1) 0 :=
    hG2_ii.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hab.le]; norm_num))
  have hG2_R : IntervalIntegrable (fun x ↦ ‖oddExtUnit g x‖ ^ 2) MeasureTheory.volume 0 1 :=
    hG2_ii.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le hab.le]; norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hG2_L hG2_R] at hint_all
  have hL_nn : 0 ≤ ∫ x in (-1 : ℝ)..0, ‖oddExtUnit g x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hR_eq : (∫ x in (0 : ℝ)..1, ‖oddExtUnit g x‖ ^ 2) = ‖g‖ ^ 2 := by
    rw [norm_sq_lp_unitIccMeasure]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    show ‖oddExtUnit g x‖ ^ 2 = (g x) ^ 2
    rw [oddExtUnit_of_pos hx.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hR_eq] at hint_all
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Complete orthonormal sine basis `{√2 sin((j + 1) π t)}_{j : ℕ}` of `Lp ℝ 2 unitIccMeasure`. -/
noncomputable def greenSineBasis : HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 unitIccMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_greenSineLp orthogonal_span_greenSineLp_eq_bot

theorem greenSineBasis_def :
    greenSineBasis =
      HilbertBasis.mkOfOrthogonalEqBot orthonormal_greenSineLp orthogonal_span_greenSineLp_eq_bot :=
  by rfl

@[simp]
theorem coe_greenSineBasis :
    (greenSineBasis : ℕ → MeasureTheory.Lp ℝ 2 unitIccMeasure) = greenSineLp := by
  rw [greenSineBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]

@[simp]
theorem greenSineBasis_apply (j : ℕ) : greenSineBasis j = greenSineLp j :=
  congrFun coe_greenSineBasis j

scoped instance instSecondCountableTopologyLpUnitIccMeasure :
    SecondCountableTopology (MeasureTheory.Lp ℝ 2 unitIccMeasure) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  exact greenSineBasis.repr.toHomeomorph.secondCountableTopology

theorem secondCountableTopology_lp_unitIccMeasure :
    SecondCountableTopology (MeasureTheory.Lp ℝ 2 unitIccMeasure) :=
  inferInstance

/-- Diagonal expansion `greenOp x = ∑' j, λ_j • ⟪x, u_j⟫ • u_j` in `L²[0, 1]`. -/
theorem hasSum_greenOp_apply (x : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
    HasSum (fun j : ℕ ↦ greenSingularVal j • ⟪x, greenSineLp j⟫_ℝ • greenSineLp j) (greenOp x) := by
  refine (greenSineBasis.hasSum_inner_smul_apply greenOp x).congr_fun fun j ↦ ?_
  rw [greenSineBasis_apply, greenOp_greenSineLp j, real_inner_comm, smul_comm]

theorem greenOp_apply_eq_tsum (x : MeasureTheory.Lp ℝ 2 unitIccMeasure) :
    greenOp x = ∑' j : ℕ, greenSingularVal j • ⟪x, greenSineLp j⟫_ℝ • greenSineLp j :=
  (hasSum_greenOp_apply x).tsum_eq.symm

theorem memℓp_greenSingularVal : Memℓp greenSingularVal ∞ := by
  rw [memℓp_infty_iff]
  refine ⟨greenSingularVal 0, ?_⟩
  rintro _ ⟨j, rfl⟩
  simpa only [Real.norm_of_nonneg (greenSingularVal_pos j).le] using
    antitone_greenSingularVal (Nat.zero_le j)

/-- Identification of `greenOp` with the bounded diagonal operator on `greenSineBasis`. -/
theorem greenOp_eq_hilbertBasisDiagCLM :
    greenOp = ProbabilityTheory.hilbertBasisDiagCLM greenSineBasis greenSingularVal := by
  ext1 x
  have hs1 := greenSineBasis.hasSum_inner_smul_apply greenOp x
  have hs2 := greenSineBasis.hasSum_inner_smul_apply
    (ProbabilityTheory.hilbertBasisDiagCLM greenSineBasis greenSingularVal) x
  have hcongr : (fun j ↦ ⟪greenSineBasis j, x⟫_ℝ • greenOp (greenSineBasis j)) =
      fun j ↦ ⟪greenSineBasis j, x⟫_ℝ •
        ProbabilityTheory.hilbertBasisDiagCLM greenSineBasis greenSingularVal
          (greenSineBasis j) := by
    ext j
    rw [ProbabilityTheory.hilbertBasisDiagCLM_apply_basis greenSineBasis memℓp_greenSingularVal j,
      greenSineBasis_apply, greenOp_greenSineLp]
  rw [hcongr] at hs1
  exact hs1.unique hs2

/-- Self-adjointness of `greenOp` on `Lp ℝ 2 unitIccMeasure`. -/
theorem isSelfAdjoint_greenOp : IsSelfAdjoint greenOp := by
  rw [greenOp_eq_hilbertBasisDiagCLM]
  exact ProbabilityTheory.isSelfAdjoint_hilbertBasisDiagCLM _ _

/-- Trivial kernel (`ker greenOp = ⊥`) of `greenOp`. -/
theorem ker_greenOp_eq_bot :
    LinearMap.ker
      (greenOp : MeasureTheory.Lp ℝ 2 unitIccMeasure →ₗ[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure) =
      ⊥ := by
  rw [greenOp_eq_hilbertBasisDiagCLM,
    ProbabilityTheory.ker_hilbertBasisDiagCLM_eq_bot_iff _ memℓp_greenSingularVal]
  exact greenSingularVal_ne_zero

/-- Injectivity of `greenOp`. -/
theorem injective_greenOp : Function.Injective greenOp :=
  LinearMap.ker_eq_bot.mp ker_greenOp_eq_bot

private noncomputable def greenFiniteRankApprox (N : ℕ) :
    MeasureTheory.Lp ℝ 2 unitIccMeasure →L[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure :=
  ∑ j ∈ Finset.range N,
    greenSingularVal j •
      (((1 : ℝ →L[ℝ] ℝ).smulRight (greenSineLp j)) ∘L innerSL ℝ (greenSineLp j))

private lemma isCompactOperator_greenFiniteRankApprox (N : ℕ) :
    IsCompactOperator (greenFiniteRankApprox N) := by
  induction N with
  | zero =>
    simpa [greenFiniteRankApprox] using
      (isCompactOperator_zero : IsCompactOperator
        (0 : MeasureTheory.Lp ℝ 2 unitIccMeasure →L[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure))
  | succ n ih =>
    simp only [greenFiniteRankApprox, Finset.sum_range_succ]
    have h1 : IsCompactOperator
        (((1 : ℝ →L[ℝ] ℝ).smulRight (greenSineLp n)) ∘L innerSL ℝ (greenSineLp n)) :=
      (isCompactOperator_of_locallyCompactSpace_rng
        ((1 : ℝ →L[ℝ] ℝ).smulRight (greenSineLp n))).comp_clm (innerSL ℝ (greenSineLp n))
    exact ih.add (h1.smul (greenSingularVal n))

/-- Compactness of `greenOp` as the operator-norm limit of finite-rank spectral truncations. -/
theorem isCompactOperator_greenOp : IsCompactOperator greenOp := by
  have hnorm : ∀ N : ℕ, ‖greenFiniteRankApprox N - greenOp‖ ≤ greenSingularVal N := fun N ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (greenSingularVal_pos N).le fun x ↦ ?_
    set T := greenFiniteRankApprox N - greenOp
    have hcoord : ∀ k : ℕ, ⟪greenSineBasis k, T x⟫_ℝ =
        (if k < N then 0 else -greenSingularVal k) * ⟪greenSineBasis k, x⟫_ℝ := fun k ↦ by
      have hsum_inner : ⟪greenSineBasis k, greenFiniteRankApprox N x⟫_ℝ =
          if k < N then greenSingularVal k * ⟪greenSineBasis k, x⟫_ℝ else 0 := by
        simp only [greenFiniteRankApprox, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, innerSL_apply_apply,
          smul_smul, inner_sum, real_inner_smul_right]
        have horth : ∀ j : ℕ, ⟪greenSineBasis k, greenSineLp j⟫_ℝ = if k = j then 1 else 0 :=
          fun j ↦ by
            rw [greenSineBasis_apply]
            exact orthonormal_iff_ite.mp orthonormal_greenSineLp k j
        simp_rw [horth]
        by_cases hk : k < N
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k]
          · simp [greenSineBasis_apply]
          · intro j _ hjk; simp [Ne.symm hjk]
          · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hkj : k ≠ j := by have := Finset.mem_range.mp hj; omega
          simp [hkj]
      have hg_inner : ⟪greenSineBasis k, greenOp x⟫_ℝ =
          greenSingularVal k * ⟪greenSineBasis k, x⟫_ℝ := by
        rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_greenOp.star_eq,
          greenSineBasis_apply, greenOp_greenSineLp, real_inner_smul_right, real_inner_comm]
      rw [sub_apply, inner_sub_right, hsum_inner, hg_inner]
      split_ifs <;> ring
    have hsq : ‖T x‖ ^ 2 ≤ (greenSingularVal N * ‖x‖) ^ 2 := by
      have hsT := greenSineBasis.hasSum_norm_sq_inner (T x)
      have hsX := (greenSineBasis.hasSum_norm_sq_inner x).mul_left ((greenSingularVal N) ^ 2)
      rw [← hsT.tsum_eq, mul_pow, ← hsX.tsum_eq]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) hsT.summable hsX.summable
      simp only [Real.norm_eq_abs, sq_abs]; rw [hcoord k, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      split_ifs with hk
      · rw [zero_pow (by norm_num)]; exact sq_nonneg _
      · rw [neg_sq]
        exact pow_le_pow_left₀ (greenSingularVal_pos k).le
          (antitone_greenSingularVal (not_lt.mp hk)) 2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (greenSingularVal_pos N).le (norm_nonneg x))).mp
      hsq
  have htend : Tendsto greenFiniteRankApprox atTop (𝓝 greenOp) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hnorm tendsto_greenSingularVal
  exact isCompactOperator_of_tendsto htend
    (Filter.Eventually.of_forall isCompactOperator_greenFiniteRankApprox)

/-- Infinite-dimensionality of the algebraic range of `greenOp`. -/
theorem not_finite_range_greenOp :
    ¬ Module.Finite ℝ (LinearMap.range
      (greenOp :
        MeasureTheory.Lp ℝ 2 unitIccMeasure →ₗ[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure)) := by
  intro hfin
  let e := LinearEquiv.ofInjective
    (greenOp : MeasureTheory.Lp ℝ 2 unitIccMeasure →ₗ[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure)
    injective_greenOp
  have : Module.Finite ℝ (MeasureTheory.Lp ℝ 2 unitIccMeasure) := Module.Finite.equiv e.symm
  exact Infinite.not_finite orthonormal_greenSineLp.linearIndependent.finite

/-- Non-closedness of `Set.range greenOp` (Nashed type-II ill-posedness). -/
theorem not_isClosed_range_greenOp : ¬ IsClosed (Set.range greenOp) :=
  not_isClosed_range_of_isCompactOperator isCompactOperator_greenOp not_finite_range_greenOp

private noncomputable def greenKerPerpEquiv :
    MeasureTheory.Lp ℝ 2 unitIccMeasure ≃ₗᵢ[ℝ]
      (LinearMap.ker
        (greenOp :
          MeasureTheory.Lp ℝ 2 unitIccMeasure →ₗ[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure))ᗮ where
  toFun x := ⟨x, by simp [ker_greenOp_eq_bot]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := y.1
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- Lift of `greenSineBasis` to a Hilbert basis of `(ker greenOp)ᗮ`. -/
noncomputable def greenKerPerpBasis :
    HilbertBasis ℕ ℝ (LinearMap.ker
      (greenOp :
        MeasureTheory.Lp ℝ 2 unitIccMeasure →ₗ[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure))ᗮ :=
  greenSineBasis.mapₗᵢ greenKerPerpEquiv

@[simp]
theorem coe_greenKerPerpBasis_apply (j : ℕ) :
    ((greenKerPerpBasis j : _) : MeasureTheory.Lp ℝ 2 unitIccMeasure) = greenSineLp j := by
  change ((greenSineBasis.mapₗᵢ greenKerPerpEquiv j : _) : _) = greenSineLp j
  rw [HilbertBasis.mapₗᵢ_apply, greenSineBasis_apply]; rfl

/-- Canonical ordered singular system `(greenKerPerpBasis, greenSineLp, greenSingularVal)` for
`greenOp`. -/
theorem isSingularBasis_greenOp :
    IsSingularBasis greenOp greenKerPerpBasis greenSineLp greenSingularVal where
  orthonormal_v := orthonormal_greenSineLp
  lam_pos := greenSingularVal_pos
  lam_antitone := antitone_greenSingularVal
  lam_tendsto := tendsto_greenSingularVal
  apply_u j := by rw [coe_greenKerPerpBasis_apply, greenOp_greenSineLp]
  adjoint_apply_v j := by
    rw [← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_greenOp.star_eq,
      coe_greenKerPerpBasis_apply, greenOp_greenSineLp]

/-- Exact operator norm `‖greenOp‖ = 1 / π²`. -/
theorem opNorm_greenOp : ‖greenOp‖ = 1 / Real.pi ^ 2 := by
  rw [← lam_zero_eq_opNorm isSingularBasis_greenOp, greenSingularVal_apply]; simp

end Papers.arxiv_2201_09411
