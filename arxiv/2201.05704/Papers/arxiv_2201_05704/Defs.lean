module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Overlap Carriers, Symmetries, and Sine-Cosine Fourier Coefficients

This module formalizes the continuous functional formulation of Erdős' minimum overlap problem
(`arXiv:2201.05704v1`) under standard Lean axioms, including admissible density functions on
`[-1, 1]`, zero-extension and complementary densities, the continuous overlap cross-correlation
`M(x) = ∫_{-1}^1 f(t) g(x + t) dt`, global continuity of `M`, equality of the pointwise supremum
and the `L^∞` essential supremum on `[-2, 2]`, the minimum overlap constant `μ`, the unit-mass
identity `∫_{-2}^2 M(x) dx = 1`, the elementary averaging bound `1 / 4 ≤ μ`, reflection and
complementation symmetries, and the real sine-cosine Fourier coefficient definitions on `[-1, 1]`
and `[-2, 2]`.

## Main declarations

* `Papers.arxiv_2201_05704.IsAdmissibleDensity`: measurable `f : ℝ → ℝ` mapping `[-1, 1]` into
  `[0, 1]` with `∫_{-1}^1 f = 1`.
* `Papers.arxiv_2201_05704.zeroExtendIcc`: zero-extension of a density from `[-1, 1]` to `ℝ`.
* `Papers.arxiv_2201_05704.complementaryDensity`: zero-extended complementary density `1 - f` on
  `[-1, 1]`.
* `Papers.arxiv_2201_05704.overlapFunction`: cross-correlation `M(x) = ∫_{-1}^1 f(t) g(x + t) dt`.
* `Papers.arxiv_2201_05704.continuous_overlapFunction`: continuity of `overlapFunction f` on `ℝ`.
* `Papers.arxiv_2201_05704.overlapSupNorm`: supremum of `overlapFunction f` on `[-2, 2]`, proved
  equal to the `L^∞` essential supremum norm on `[-2, 2]`.
* `Papers.arxiv_2201_05704.minOverlapConstant`: continuous minimum overlap constant `μ`.
* `Papers.arxiv_2201_05704.integral_overlapFunction_eq_one`: unit-mass identity `∫_{-2}^2 M = 1`.
* `Papers.arxiv_2201_05704.quarter_le_minOverlapConstant`: averaging bound `1 / 4 ≤ μ`.
* `Papers.arxiv_2201_05704.reflectDensity`: reflection `(reflectDensity f)(x) = f(-x)`.
* `Papers.arxiv_2201_05704.cosCoeff1`, `Papers.arxiv_2201_05704.sinCoeff1`: real sine-cosine
  Fourier coefficients `(c_k, d_k)` on `[-1, 1]`.
* `Papers.arxiv_2201_05704.cosCoeff2`, `Papers.arxiv_2201_05704.sinCoeff2`: real sine-cosine
  Fourier coefficients `(a_m, b_m)` and `(A_m, B_m)` on `[-2, 2]`.

## Source correspondence

* Section 1 (`minimum_overlap_7.tex`, lines 88–91, ): continuous overlap constant.
* Section 2 (`minimum_overlap_7.tex`, lines 107–114, , ): admissible
  pairs `(f, g)`, overlap function `M`, unit-mass property, and `0.25 ≤ μ`.
* Section 3.1 (`minimum_overlap_7.tex`, lines 157–162, 183, 187, , ):
  real sine-cosine Fourier coefficient definitions on `[-1, 1]` and `[-2, 2]`.
* Section 5 (`minimum_overlap_7.tex`, lines 508–511): reflection and complementation symmetries.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05704

open MeasureTheory

/-! ### Continuous admissible pairs, overlap function, and minimum overlap constant -/

/-- A function `f : ℝ → ℝ` is an admissible density on `[-1, 1]` if `f` is measurable, takes values
in `[0, 1]` on `[-1, 1]`, and has unit integral `∫_{-1}^1 f(x) dx = 1`. -/
def IsAdmissibleDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∫ x in (-1 : ℝ)..1, f x = 1

theorem isAdmissibleDensity_def (f : ℝ → ℝ) :
    IsAdmissibleDensity f ↔
      Measurable f ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∫ x in (-1 : ℝ)..1, f x = 1 := by rfl

@[simp, grind =]
theorem isAdmissibleDensity_iff (f : ℝ → ℝ) :
    IsAdmissibleDensity f ↔
      Measurable f ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∫ x in (-1 : ℝ)..1, f x = 1 := by rfl

/-- Measurability projection for `IsAdmissibleDensity`. -/
theorem IsAdmissibleDensity.measurable {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    Measurable f := hf.1

/-- Range projection `f x ∈ [0, 1]` on `[-1, 1]` for `IsAdmissibleDensity`. -/
theorem IsAdmissibleDensity.mem_Icc {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : f x ∈ Set.Icc (0 : ℝ) 1 := hf.2.1 x hx

/-- Unit-integral projection `∫_{-1}^1 f = 1` for `IsAdmissibleDensity`. -/
theorem IsAdmissibleDensity.integral_eq_one {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    ∫ x in (-1 : ℝ)..1, f x = 1 := hf.2.2

/-- Zero-extension of `f : ℝ → ℝ` from `[-1, 1]` to all of `ℝ`. -/
noncomputable def zeroExtendIcc (f : ℝ → ℝ) : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) f

theorem zeroExtendIcc_def (f : ℝ → ℝ) :
    zeroExtendIcc f = Set.indicator (Set.Icc (-1 : ℝ) 1) f := by rfl

@[simp]
theorem zeroExtendIcc_of_mem (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    zeroExtendIcc f x = f x := Set.indicator_of_mem hx f

@[simp]
theorem zeroExtendIcc_of_notMem (f : ℝ → ℝ) {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    zeroExtendIcc f x = 0 := Set.indicator_of_notMem hx f

/-- Complementary density `g` on `[-1, 1]`, equal to `1 - f(x)` for `x ∈ [-1, 1]` and `0`
for `x ∉ [-1, 1]`. -/
noncomputable def complementaryDensity (f : ℝ → ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (-1 : ℝ) 1) (fun x ↦ 1 - f x)

theorem complementaryDensity_def (f : ℝ → ℝ) :
    complementaryDensity f = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun x ↦ 1 - f x) := by rfl

@[simp]
theorem complementaryDensity_of_mem (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    complementaryDensity f x = 1 - f x := Set.indicator_of_mem hx (fun y ↦ 1 - f y)

@[simp]
theorem complementaryDensity_of_notMem (f : ℝ → ℝ) {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    complementaryDensity f x = 0 := Set.indicator_of_notMem hx (fun y ↦ 1 - f y)

/-- On all of `ℝ`, `zeroExtendIcc f + complementaryDensity f` is the indicator of `[-1, 1]`. -/
theorem zeroExtendIcc_add_complementaryDensity (f : ℝ → ℝ) (x : ℝ) :
    zeroExtendIcc f x + complementaryDensity f x =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]

/-- Measurability of `zeroExtendIcc f` for measurable `f`. -/
theorem measurable_zeroExtendIcc {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (zeroExtendIcc f) := hf.indicator measurableSet_Icc

/-- Measurability of `complementaryDensity f` for measurable `f`. -/
theorem measurable_complementaryDensity {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (complementaryDensity f) := (measurable_const.sub hf).indicator measurableSet_Icc

/-- Pointwise `[0, 1]` range bounds on `zeroExtendIcc f` for any admissible density `f`. -/
theorem zeroExtendIcc_bounds {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (x : ℝ) :
    0 ≤ zeroExtendIcc f x ∧ zeroExtendIcc f x ≤ 1 := by
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1; · simpa [hx] using hf.2.1 x hx
  · simp [hx]

/-- Pointwise `[0, 1]` range bounds on `complementaryDensity f` for any admissible density `f`. -/
theorem complementaryDensity_bounds {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (x : ℝ) :
    0 ≤ complementaryDensity f x ∧ complementaryDensity f x ≤ 1 := by
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · obtain ⟨h0, h1⟩ := hf.2.1 x hx; simp only [complementaryDensity_of_mem f hx]
    exact ⟨by linarith, by linarith⟩
  · simp [hx]

/-- Every admissible density is integrable on `[-1, 1]`. -/
theorem IsAdmissibleDensity.intervalIntegrable {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    IntervalIntegrable f volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  refine IntegrableOn.of_bound measure_Icc_lt_top hf.1.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (hf.2.1 x hx).1]; exact (hf.2.1 x hx).2

/-- `zeroExtendIcc f` is integrable on all of `ℝ` for every admissible density `f`. -/
theorem IsAdmissibleDensity.integrable_zeroExtendIcc {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    Integrable (zeroExtendIcc f) volume :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hf.intervalIntegrable)

/-- `complementaryDensity f` is integrable on all of `ℝ` for every admissible density `f`. -/
theorem IsAdmissibleDensity.integrable_complementaryDensity {f : ℝ → ℝ}
    (hf : IsAdmissibleDensity f) : Integrable (complementaryDensity f) volume := by
  rw [complementaryDensity_def, integrable_indicator_iff measurableSet_Icc]
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (measurable_const.sub hf.1).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  obtain ⟨h0, h1⟩ := hf.2.1 x hx; rw [Real.norm_of_nonneg (by linarith)]; linarith

/-- The integral of `complementaryDensity f` on `[-1, 1]` is `1`. -/
theorem integral_complementaryDensity_eq_one {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    ∫ x in (-1 : ℝ)..1, complementaryDensity f x = 1 := by
  rw [intervalIntegral.integral_congr fun x hx ↦
      complementaryDensity_of_mem f (by rwa [Set.uIcc_of_le (by norm_num)] at hx),
    intervalIntegral.integral_sub intervalIntegrable_const hf.intervalIntegrable,
    intervalIntegral.integral_const, hf.2.2]; norm_num

/-- If `f` is an admissible density, then `complementaryDensity f` is also an admissible density. -/
theorem IsAdmissibleDensity.complementaryDensity {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    IsAdmissibleDensity (Papers.arxiv_2201_05704.complementaryDensity f) :=
  ⟨measurable_complementaryDensity hf.1, fun x _ ↦ complementaryDensity_bounds hf x,
    integral_complementaryDensity_eq_one hf⟩

/-- If `f` is an admissible density, then `zeroExtendIcc f` is also an admissible density. -/
theorem IsAdmissibleDensity.zeroExtendIcc {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    IsAdmissibleDensity (Papers.arxiv_2201_05704.zeroExtendIcc f) :=
  ⟨measurable_zeroExtendIcc hf.1, fun x hx ↦ by simpa [hx] using hf.2.1 x hx,
    (intervalIntegral.integral_congr fun x hx ↦
      zeroExtendIcc_of_mem f (by rwa [Set.uIcc_of_le (by norm_num)] at hx)).trans hf.2.2⟩

/-- Integral over `ℝ` of `zeroExtendIcc f` equals `∫_{-1}^1 f(x) dx`. -/
theorem integral_zeroExtendIcc {f : ℝ → ℝ} :
    ∫ x, zeroExtendIcc f x = ∫ x in (-1 : ℝ)..1, f x := by
  rw [zeroExtendIcc_def, integral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Integral over `ℝ` of `complementaryDensity f` equals `1` for any admissible density `f`. -/
theorem integral_univ_complementaryDensity_eq_one {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    ∫ x, complementaryDensity f x = 1 := by
  rw [complementaryDensity_def, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    (intervalIntegral.integral_congr fun x hx ↦
      complementaryDensity_of_mem f (by rwa [Set.uIcc_of_le (by norm_num)] at hx)).symm,
    integral_complementaryDensity_eq_one hf]

/-- Continuous overlap function `M(x) = ∫_{-1}^1 f(t) g(x + t) dt`, where `g` is the
zero-extended complementary density `complementaryDensity f`. -/
noncomputable def overlapFunction (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, f t * complementaryDensity f (x + t)

theorem overlapFunction_def (f : ℝ → ℝ) :
    overlapFunction f = fun x ↦ ∫ t in (-1 : ℝ)..1, f t * complementaryDensity f (x + t) := by rfl

@[simp]
theorem overlapFunction_apply (f : ℝ → ℝ) (x : ℝ) :
    overlapFunction f x = ∫ t in (-1 : ℝ)..1, f t * complementaryDensity f (x + t) := by rfl

/-- Whole-line integral representation of `overlapFunction f x`. -/
theorem overlapFunction_eq_integral_univ (f : ℝ → ℝ) (x : ℝ) :
    overlapFunction f x = ∫ t, zeroExtendIcc f t * complementaryDensity f (x + t) := by
  rw [show (fun t ↦ zeroExtendIcc f t * complementaryDensity f (x + t)) =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun t ↦ f t * complementaryDensity f (x + t)) by
        ext t; by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht],
    integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), overlapFunction_apply]

private lemma integrable_overlap_integrand {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (x : ℝ) :
    IntervalIntegrable (fun t ↦ f t * complementaryDensity f (x + t)) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (hf.1.mul ((measurable_complementaryDensity hf.1).comp
      (measurable_const.add measurable_id))).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  obtain ⟨hf0, hf1⟩ := hf.2.1 t ht
  obtain ⟨hg0, hg1⟩ := complementaryDensity_bounds hf (x + t)
  rw [Real.norm_of_nonneg (mul_nonneg hf0 hg0)]; nlinarith

/-- Nonnegativity of `overlapFunction f x` for every `x : ℝ`. -/
theorem overlapFunction_nonneg {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (x : ℝ) :
    0 ≤ overlapFunction f x :=
  intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
    mul_nonneg (hf.2.1 t ht).1 (complementaryDensity_bounds hf (x + t)).1

/-- Upper bound `overlapFunction f x ≤ 1` for every `x : ℝ`. -/
theorem overlapFunction_le_one {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (x : ℝ) :
    overlapFunction f x ≤ 1 := by
  have hle := intervalIntegral.integral_mono_on (by norm_num)
    (integrable_overlap_integrand hf x) hf.intervalIntegrable fun t ht ↦ by
      nlinarith [(hf.2.1 t ht).1, (complementaryDensity_bounds hf (x + t)).2]
  rw [overlapFunction_apply]; linarith [hf.2.2]

/-- Outside `(-2, 2)` (including at `x = ±2`), `overlapFunction f x = 0`. -/
theorem overlapFunction_eq_zero_of_abs_ge_two (f : ℝ → ℝ) {x : ℝ} (hx : 2 ≤ |x|) :
    overlapFunction f x = 0 := by
  rw [overlapFunction_apply, intervalIntegral.integral_of_le (by norm_num)]
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-1 : ℝ) 1)),
      f t * complementaryDensity f (x + t) = 0 := by
    rw [ae_restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [complementaryDensity_of_notMem f (fun hxt ↦ by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx; linarith [ht.1, hxt.2]
      · rw [abs_of_neg hx0] at hx; linarith [ht.2, hxt.1]), mul_zero]
  exact integral_eq_zero_of_ae hae

/-- Outside `[-2, 2]`, `overlapFunction f x = 0`. -/
theorem overlapFunction_eq_zero_of_notMem (f : ℝ → ℝ) {x : ℝ} (hx : x ∉ Set.Icc (-2 : ℝ) 2) :
    overlapFunction f x = 0 := by
  apply overlapFunction_eq_zero_of_abs_ge_two
  rw [Set.mem_Icc, not_and_or] at hx
  rcases hx with hx | hx <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
    linarith

/-- Continuity of `overlapFunction f` on all of `ℝ` for every admissible density `f`. -/
theorem continuous_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    Continuous (overlapFunction f) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨φ, hφ_supp, hφ_approx, hφ_cont, hφ_int⟩ :=
    hf.integrable_complementaryDensity.exists_hasCompactSupport_integral_sub_le hε4
  obtain ⟨δ, hδ, hφ_δ⟩ := Metric.uniformContinuous_iff.mp
    (hφ_supp.uniformContinuous_of_continuous hφ_cont) (ε / 4) hε4
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rw [Real.dist_eq, overlapFunction_eq_integral_univ, overlapFunction_eq_integral_univ]
  set F := zeroExtendIcc f
  set G := complementaryDensity f
  have hIntG (y : ℝ) : Integrable (fun t ↦ F t * G (y + t)) volume :=
    hf.integrable_zeroExtendIcc.mul_bdd
      ((measurable_complementaryDensity hf.1).comp
        (measurable_const.add measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        obtain ⟨h0, h1⟩ := complementaryDensity_bounds hf (y + t)
        rw [Real.norm_of_nonneg h0]; exact h1)
  have hIntPhi (y : ℝ) : Integrable (fun t ↦ F t * φ (y + t)) volume := by
    obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
    exact hf.integrable_zeroExtendIcc.mul_bdd
      (hφ_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ hC (y + t))
  have hstep1 (y : ℝ) : |(∫ t, F t * G (y + t)) - ∫ t, F t * φ (y + t)| ≤ ε / 4 := by
    rw [← integral_sub (hIntG y) (hIntPhi y), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hf.integrable_complementaryDensity.sub hφ_int).norm.comp_add_left y) ?_).trans ?_
    · filter_upwards with t
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (zeroExtendIcc_bounds hf t).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (zeroExtendIcc_bounds hf t).2
    · simpa only [Pi.sub_apply] using
        (integral_add_left_eq_self (fun u ↦ ‖(G - φ) u‖) y).trans_le hφ_approx
  have hstep2 : |(∫ t, F t * φ (x + t)) - ∫ t, F t * φ (x₀ + t)| ≤ ε / 4 := by
    rw [← integral_sub (hIntPhi x) (hIntPhi x₀), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hf.integrable_zeroExtendIcc.mul_const (ε / 4)) ?_).trans ?_
    · filter_upwards with t
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (zeroExtendIcc_bounds hf t).1]
      exact mul_le_mul_of_nonneg_left (hφ_δ (by simpa [Real.dist_eq] using hx)).le
        (zeroExtendIcc_bounds hf t).1
    · rw [integral_mul_const, integral_zeroExtendIcc, hf.2.2, one_mul]
  have h1 := hstep1 x
  have h2 := hstep1 x₀
  have htri : |(∫ t, F t * G (x + t)) - ∫ t, F t * G (x₀ + t)| ≤
      |(∫ t, F t * G (x + t)) - ∫ t, F t * φ (x + t)| +
        |(∫ t, F t * φ (x + t)) - ∫ t, F t * φ (x₀ + t)| +
        |(∫ t, F t * G (x₀ + t)) - ∫ t, F t * φ (x₀ + t)| := by
    rw [show (∫ t, F t * G (x + t)) - ∫ t, F t * G (x₀ + t) =
        ((∫ t, F t * G (x + t)) - ∫ t, F t * φ (x + t)) +
          ((∫ t, F t * φ (x + t)) - ∫ t, F t * φ (x₀ + t)) -
          ((∫ t, F t * G (x₀ + t)) - ∫ t, F t * φ (x₀ + t)) by ring]
    exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
  linarith

/-- Every overlap function of an admissible density is interval-integrable on every `[a, b]`. -/
theorem intervalIntegrable_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (a b : ℝ) :
    IntervalIntegrable (overlapFunction f) volume a b :=
  (continuous_overlapFunction hf).intervalIntegrable a b

/-- Supremum norm `‖M‖_∞ = sup_{x ∈ [-2, 2]} M(x)` of `overlapFunction f` on `[-2, 2]`. -/
noncomputable def overlapSupNorm (f : ℝ → ℝ) : ℝ :=
  sSup (overlapFunction f '' Set.Icc (-2 : ℝ) 2)

theorem overlapSupNorm_def (f : ℝ → ℝ) :
    overlapSupNorm f = sSup (overlapFunction f '' Set.Icc (-2 : ℝ) 2) := by rfl

private lemma bddAbove_image_overlapFunction {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    BddAbove (overlapFunction f '' Set.Icc (-2 : ℝ) 2) :=
  (isCompact_Icc.image (continuous_overlapFunction hf)).bddAbove

private lemma nonempty_image_overlapFunction (f : ℝ → ℝ) :
    (overlapFunction f '' Set.Icc (-2 : ℝ) 2).Nonempty :=
  ⟨overlapFunction f 0, 0, by norm_num, rfl⟩

/-- Pointwise bound `overlapFunction f x ≤ overlapSupNorm f` on `[-2, 2]`. -/
theorem overlapFunction_le_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    overlapFunction f x ≤ overlapSupNorm f :=
  le_csSup (bddAbove_image_overlapFunction hf) ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `overlapSupNorm f`. -/
theorem overlapSupNorm_le_iff {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) {c : ℝ} :
    overlapSupNorm f ≤ c ↔ ∀ x ∈ Set.Icc (-2 : ℝ) 2, overlapFunction f x ≤ c := by
  rw [overlapSupNorm_def, csSup_le_iff (bddAbove_image_overlapFunction hf)
    (nonempty_image_overlapFunction f), Set.forall_mem_image]

/-- Nonnegativity of `overlapSupNorm f` for any admissible density `f`. -/
theorem overlapSupNorm_nonneg {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    0 ≤ overlapSupNorm f :=
  (overlapFunction_nonneg hf 0).trans (overlapFunction_le_overlapSupNorm hf (by norm_num))

/-- Global pointwise bound `overlapFunction f x ≤ overlapSupNorm f` on all of `ℝ`. -/
theorem overlapFunction_le_overlapSupNorm_univ {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (x : ℝ) :
    overlapFunction f x ≤ overlapSupNorm f := by
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · exact overlapFunction_le_overlapSupNorm hf hx
  · rw [overlapFunction_eq_zero_of_notMem f hx]; exact overlapSupNorm_nonneg hf

/-- Upper bound `overlapSupNorm f ≤ 1` for any admissible density `f`. -/
theorem overlapSupNorm_le_one {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    overlapSupNorm f ≤ 1 :=
  (overlapSupNorm_le_iff hf).mpr fun x _ ↦ overlapFunction_le_one hf x

/-- Attainment of `overlapSupNorm f` at a point of `[-2, 2]` by continuity and compactness. -/
theorem exists_mem_Icc_overlapFunction_eq_overlapSupNorm {f : ℝ → ℝ}
    (hf : IsAdmissibleDensity f) :
    ∃ x ∈ Set.Icc (-2 : ℝ) 2, overlapFunction f x = overlapSupNorm f :=
  (isCompact_Icc.image (continuous_overlapFunction hf)).sSup_mem
    (nonempty_image_overlapFunction f)

/-- Equality of `overlapSupNorm f` with the global supremum over all `x : ℝ`. -/
theorem overlapSupNorm_eq_sSup_range {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    overlapSupNorm f = sSup (Set.range (overlapFunction f)) := by
  have hbdd : BddAbove (Set.range (overlapFunction f)) :=
    ⟨overlapSupNorm f, by rintro _ ⟨x, rfl⟩; exact overlapFunction_le_overlapSupNorm_univ hf x⟩
  refine le_antisymm ((overlapSupNorm_le_iff hf).mpr fun x _ ↦ le_csSup hbdd ⟨x, rfl⟩) ?_
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; exact overlapFunction_le_overlapSupNorm_univ hf x

/-- Equality of `overlapSupNorm f` with the `L^∞` essential supremum norm of `overlapFunction f`
on `[-2, 2]`: continuity ensures zero discrepancy between pointwise and essential suprema. -/
theorem eLpNorm_top_overlapFunction_toReal_eq_overlapSupNorm {f : ℝ → ℝ}
    (hf : IsAdmissibleDensity f) :
    (eLpNorm (overlapFunction f) ⊤ (volume.restrict (Set.Icc (-2 : ℝ) 2))).toReal =
      overlapSupNorm f := by
  set μ := volume.restrict (Set.Icc (-2 : ℝ) 2)
  have hcont := continuous_overlapFunction hf
  have haesm : AEStronglyMeasurable (overlapFunction f) μ := hcont.aestronglyMeasurable
  have hle_enn : eLpNorm (overlapFunction f) ⊤ μ ≤ ENNReal.ofReal (overlapSupNorm f) := by
    rw [eLpNorm_exponent_top haesm]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (overlapFunction_nonneg hf x)]
    exact overlapFunction_le_overlapSupNorm hf hx
  have hlt_top : eLpNorm (overlapFunction f) ⊤ μ < ⊤ := hle_enn.trans_lt ENNReal.ofReal_lt_top
  refine le_antisymm (ENNReal.toReal_le_of_le_ofReal (overlapSupNorm_nonneg hf) hle_enn) ?_
  obtain ⟨x₀, hx₀, hmax⟩ := exists_mem_Icc_overlapFunction_eq_overlapSupNorm hf
  rw [← hmax]
  by_contra! hlt
  set c := (eLpNorm (overlapFunction f) ⊤ μ).toReal
  let mid := (c + overlapFunction f x₀) / 2
  have hopen : IsOpen {y : ℝ | mid < overlapFunction f y} := isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ (by
    change mid < overlapFunction f x₀; dsimp [mid]; linarith)
  let a := max (-2 : ℝ) (x₀ - δ / 2)
  let b := min (2 : ℝ) (x₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hsub_Icc : Set.Ioo a b ⊆ Set.Icc (-2 : ℝ) 2 := fun y hy ↦ by
    simp only [Set.mem_Ioo, Set.mem_Icc, a, b, max_lt_iff, lt_min_iff] at hy ⊢
    exact ⟨hy.1.1.le, hy.2.1.le⟩
  have hae_le : ∀ᵐ y ∂μ, ‖overlapFunction f y‖ ≤ c := by
    have hae_enn := ae_le_eLpNormEssSup (f := overlapFunction f) (μ := μ)
    rw [← eLpNorm_exponent_top haesm] at hae_enn
    filter_upwards [hae_enn] with y hy
    simpa [c, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hlt_top.ne hy
  have hnull : μ {y : ℝ | c < ‖overlapFunction f y‖} = 0 := by
    rw [ae_iff] at hae_le; simpa [not_le] using hae_le
  have hpos_meas : 0 < μ (Set.Ioo a b) := by
    rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Icc, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hsub_null : Set.Ioo a b ⊆ {y : ℝ | c < ‖overlapFunction f y‖} := fun y hy ↦ by
    have hy_ball : y ∈ Metric.ball x₀ δ := by
      simp only [Set.mem_Ioo, a, b, max_lt_iff, lt_min_iff] at hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have hy_gt : mid < overlapFunction f y := hball hy_ball
    change c < ‖overlapFunction f y‖
    rw [Real.norm_of_nonneg (overlapFunction_nonneg hf y)]; dsimp [mid] at hy_gt; linarith
  exact (ne_of_gt hpos_meas (measure_mono_null hsub_null hnull)).elim

/-- Continuous minimum overlap constant `μ = inf_f sup_{x ∈ [-2, 2]} M(x)` over all admissible
densities `f`. -/
noncomputable def minOverlapConstant : ℝ :=
  sInf {μ : ℝ | ∃ f : ℝ → ℝ, IsAdmissibleDensity f ∧ overlapSupNorm f = μ}

theorem minOverlapConstant_def :
    minOverlapConstant =
      sInf {μ : ℝ | ∃ f : ℝ → ℝ, IsAdmissibleDensity f ∧ overlapSupNorm f = μ} := by rfl

/-- Constant density `1 / 2` on `[-1, 1]` (zero outside `[-1, 1]`). -/
noncomputable def constHalfDensity : ℝ → ℝ :=
  Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ))

theorem constHalfDensity_def :
    constHalfDensity = Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ)) := by rfl

/-- `constHalfDensity` is an admissible density on `[-1, 1]`. -/
theorem isAdmissibleDensity_constHalfDensity : IsAdmissibleDensity constHalfDensity := by
  refine ⟨measurable_const.indicator measurableSet_Icc, fun x hx ↦ ?_, ?_⟩
  · simp only [constHalfDensity, Set.indicator_of_mem hx, Set.mem_Icc]; constructor <;> norm_num
  · have hcongr : ∫ x in (-1 : ℝ)..1, constHalfDensity x = ∫ _ in (-1 : ℝ)..1, (1 / 2 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hx; simp [constHalfDensity, hx]
    rw [hcongr, intervalIntegral.integral_const]; norm_num

/-- Nonemptiness of the set of achievable overlap sup-norms. -/
theorem nonempty_overlapSupNorm_set :
    {μ : ℝ | ∃ f : ℝ → ℝ, IsAdmissibleDensity f ∧ overlapSupNorm f = μ}.Nonempty :=
  ⟨overlapSupNorm constHalfDensity, constHalfDensity, isAdmissibleDensity_constHalfDensity, rfl⟩

/-- `0` is a lower bound for the set of achievable overlap sup-norms. -/
theorem bddBelow_overlapSupNorm_set :
    BddBelow {μ : ℝ | ∃ f : ℝ → ℝ, IsAdmissibleDensity f ∧ overlapSupNorm f = μ} :=
  ⟨0, by rintro _ ⟨f, hf, rfl⟩; exact overlapSupNorm_nonneg hf⟩

/-- For every admissible density `f`, `minOverlapConstant ≤ overlapSupNorm f`. -/
theorem minOverlapConstant_le_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    minOverlapConstant ≤ overlapSupNorm f :=
  csInf_le bddBelow_overlapSupNorm_set ⟨f, hf, rfl⟩

/-- Universal lower-bound characterization of `minOverlapConstant`. -/
theorem le_minOverlapConstant_iff {c : ℝ} :
    c ≤ minOverlapConstant ↔
      ∀ f : ℝ → ℝ, IsAdmissibleDensity f → c ≤ overlapSupNorm f := by
  rw [minOverlapConstant_def, le_csInf_iff bddBelow_overlapSupNorm_set nonempty_overlapSupNorm_set]
  exact ⟨fun h f hf ↦ h (overlapSupNorm f) ⟨f, hf, rfl⟩,
    by rintro h _ ⟨f, hf, rfl⟩; exact h f hf⟩

/-! ### Unit-mass identity and elementary `1 / 4` lower bound -/

/-- Product-measure integrability on `(-2, 2] × (-1, 1]` of `φ(x) f(t) g(x + t)` for any
admissible density `f` and continuous weight `φ : ℝ → ℝ` (enabling Fubini swaps). -/
theorem integrableOn_prod_overlap {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    IntegrableOn (Function.uncurry fun x t ↦ φ x * (f t * complementaryDensity f (x + t)))
      (Set.uIoc (-2 : ℝ) 2 ×ˢ Set.uIoc (-1 : ℝ) 1) := by
  let S := Set.uIoc (-2 : ℝ) 2 ×ˢ Set.uIoc (-1 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_uIoc.prod measurableSet_uIoc
  have hS_fin : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg (φ 0)).trans (hMφ 0 (by norm_num))
  let G : ℝ × ℝ → ℝ := fun p ↦
    φ p.1 * (zeroExtendIcc f p.2 * complementaryDensity f (p.1 + p.2))
  have hG_meas : Measurable G :=
    (hφ.measurable.comp measurable_fst).mul
      (((measurable_zeroExtendIcc hf.1).comp measurable_snd).mul
        ((measurable_complementaryDensity hf.1).comp (measurable_fst.add measurable_snd)))
  refine (IntegrableOn.of_bound hS_fin hG_meas.aestronglyMeasurable Mφ ?_).congr_fun ?_ hS_meas
  · filter_upwards [ae_restrict_mem hS_meas] with ⟨x, t⟩ hxt
    simp only [S, Set.mem_prod, Set.uIoc_of_le (by norm_num : (-2 : ℝ) ≤ 2),
      Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hxt
    obtain ⟨hf0, hf1⟩ := zeroExtendIcc_bounds hf t
    obtain ⟨hg0, hg1⟩ := complementaryDensity_bounds hf (x + t)
    have hprod_le : ‖zeroExtendIcc f t * complementaryDensity f (x + t)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg hf0 hg0)]; nlinarith
    exact (norm_mul _ _).trans_le
      ((mul_le_mul (hMφ x (Set.Ioc_subset_Icc_self hxt.1)) hprod_le
        (norm_nonneg _) hMφ0).trans_eq (mul_one Mφ))
  · rintro ⟨x, t⟩ hxt
    simp only [S, Set.mem_prod, Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hxt
    simp [G, Function.uncurry, Set.Ioc_subset_Icc_self hxt.2]

/-- Translation invariance on `[-2, 2]` of integrals against `complementaryDensity f (x + t)`
whenever `t ∈ [-1, 1]`, since `[-1, 1] ⊆ [-2 + t, 2 + t]`. -/
theorem integral_shifted_complementary_window {f : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (ψ : ℝ → ℝ) :
    ∫ x in (-2 : ℝ)..2, ψ (x + t) * complementaryDensity f (x + t) =
      ∫ u in (-1 : ℝ)..1, ψ u * complementaryDensity f u := by
  rw [intervalIntegral.integral_comp_add_right (fun u ↦ ψ u * complementaryDensity f u) t,
    intervalIntegral.integral_of_le (by linarith [ht.1, ht.2] : -2 + t ≤ 2 + t),
    intervalIntegral.integral_of_le (by norm_num)]
  have hsub : Set.Ioc (-1 : ℝ) 1 ⊆ Set.Ioc (-2 + t) (2 + t) := fun u hu ↦
    ⟨by linarith [hu.1, ht.2], by linarith [hu.2, ht.1]⟩
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-1 : ℝ))] with u hu ⟨_, hunot⟩
  have hu_ne : u ≠ -1 := hu
  have hunotIcc : u ∉ Set.Icc (-1 : ℝ) 1 := fun ⟨h1, h2⟩ ↦
    hunot ⟨lt_of_le_of_ne h1 (Ne.symm hu_ne), h2⟩
  change ψ u * complementaryDensity f u = 0
  rw [complementaryDensity_of_notMem f hunotIcc, mul_zero]

/-- Total mass of `overlapFunction f` on `[-2, 2]` equals `1` for every admissible density `f`. -/
theorem integral_overlapFunction_eq_one {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    ∫ x in (-2 : ℝ)..2, overlapFunction f x = 1 := by
  have hswap : ∫ x in (-2 : ℝ)..2, ∫ t in (-1 : ℝ)..1, f t * complementaryDensity f (x + t) =
      ∫ t in (-1 : ℝ)..1, ∫ x in (-2 : ℝ)..2, f t * complementaryDensity f (x + t) := by
    simpa [one_mul] using intervalIntegral_intervalIntegral_swap
      (integrableOn_prod_overlap hf (fun _ ↦ 1) continuous_const)
  simp_rw [overlapFunction_apply]; rw [hswap]
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans hf.2.2
  rw [Set.uIcc_of_le (by norm_num)] at ht; rw [intervalIntegral.integral_const_mul]
  have h1 := integral_shifted_complementary_window (f := f) ht (fun _ ↦ 1)
  simp only [one_mul] at h1; rw [h1, integral_complementaryDensity_eq_one hf, mul_one]

/-- Elementary averaging lower bound `(1 / 4 : ℝ) ≤ overlapSupNorm f` for any admissible `f`. -/
theorem quarter_le_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    (1 / 4 : ℝ) ≤ overlapSupNorm f := by
  have hle := intervalIntegral.integral_mono_on (by norm_num)
    (intervalIntegrable_overlapFunction hf (-2) 2)
    (intervalIntegrable_const (c := overlapSupNorm f))
    fun _ hx ↦ overlapFunction_le_overlapSupNorm hf hx
  rw [integral_overlapFunction_eq_one hf, intervalIntegral.integral_const] at hle
  simp only [smul_eq_mul] at hle; linarith

/-- Elementary averaging lower bound `(1 / 4 : ℝ) ≤ minOverlapConstant`. -/
theorem quarter_le_minOverlapConstant : (1 / 4 : ℝ) ≤ minOverlapConstant :=
  le_minOverlapConstant_iff.mpr fun _ hf ↦ quarter_le_overlapSupNorm hf

/-! ### Reflection and complementation symmetries -/

/-- Reflection `(reflectDensity f)(x) = f(-x)` of a density on `[-1, 1]`. -/
def reflectDensity (f : ℝ → ℝ) (x : ℝ) : ℝ := f (-x)

theorem reflectDensity_def (f : ℝ → ℝ) : reflectDensity f = fun x ↦ f (-x) := by rfl

@[simp]
theorem reflectDensity_apply (f : ℝ → ℝ) (x : ℝ) : reflectDensity f x = f (-x) := by rfl

@[simp]
theorem complementaryDensity_reflectDensity (f : ℝ → ℝ) (x : ℝ) :
    complementaryDensity (reflectDensity f) x = complementaryDensity f (-x) := by
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · rw [complementaryDensity_of_mem _ hx,
      complementaryDensity_of_mem _ ⟨by linarith [hx.2], by linarith [hx.1]⟩, reflectDensity_apply]
  · rw [complementaryDensity_of_notMem _ hx,
      complementaryDensity_of_notMem _ (fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩)]

/-- Reflection preserves `IsAdmissibleDensity`. -/
theorem IsAdmissibleDensity.reflectDensity {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    IsAdmissibleDensity (Papers.arxiv_2201_05704.reflectDensity f) :=
  ⟨hf.1.comp measurable_neg, fun x hx ↦ hf.2.1 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, by
    simp only [reflectDensity_apply]; rw [intervalIntegral.integral_comp_neg]; simpa using hf.2.2⟩

/-- Reflecting `f` reflects `overlapFunction f`. -/
theorem overlapFunction_reflectDensity (f : ℝ → ℝ) (x : ℝ) :
    overlapFunction (reflectDensity f) x = overlapFunction f (-x) := by
  simp only [overlapFunction_apply, complementaryDensity_reflectDensity, reflectDensity_apply]
  rw [intervalIntegral.integral_congr fun t _ ↦ by
    rw [show -(x + t) = -x + -t by ring]]
  simpa using intervalIntegral.integral_comp_neg
    (fun u ↦ f u * complementaryDensity f (-x + u)) (a := -1) (b := 1)

/-- Reflecting `f` preserves `overlapSupNorm`. -/
theorem overlapSupNorm_reflectDensity {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    overlapSupNorm (reflectDensity f) = overlapSupNorm f := by
  refine le_antisymm ((overlapSupNorm_le_iff hf.reflectDensity).mpr fun x hx ↦ ?_)
    ((overlapSupNorm_le_iff hf).mpr fun x hx ↦ ?_)
  · rw [overlapFunction_reflectDensity]
    exact overlapFunction_le_overlapSupNorm hf ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · have h := overlapFunction_le_overlapSupNorm hf.reflectDensity (x := -x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rwa [overlapFunction_reflectDensity, neg_neg] at h

/-- Double complement on `[-1, 1]` equals `zeroExtendIcc f`. -/
theorem complementaryDensity_complementaryDensity (f : ℝ → ℝ) (x : ℝ) :
    complementaryDensity (complementaryDensity f) x = zeroExtendIcc f x := by
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]

/-- Taking `complementaryDensity f` reflects `overlapFunction f`. -/
theorem overlapFunction_complementaryDensity (f : ℝ → ℝ) (x : ℝ) :
    overlapFunction (complementaryDensity f) x = overlapFunction f (-x) := by
  rw [overlapFunction_eq_integral_univ, overlapFunction_eq_integral_univ,
    show (fun t ↦ zeroExtendIcc (complementaryDensity f) t *
        complementaryDensity (complementaryDensity f) (x + t)) =
      fun t ↦ complementaryDensity f t * zeroExtendIcc f (x + t) by
        ext t
        rw [show zeroExtendIcc (complementaryDensity f) t = complementaryDensity f t by
          by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [ht],
          complementaryDensity_complementaryDensity],
    ← integral_add_left_eq_self (fun t ↦ complementaryDensity f t * zeroExtendIcc f (x + t)) (-x)]
  congr 1 with u; rw [show x + (-x + u) = u by ring, mul_comm]

/-- Taking `complementaryDensity f` preserves `overlapSupNorm`. -/
theorem overlapSupNorm_complementaryDensity {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    overlapSupNorm (complementaryDensity f) = overlapSupNorm f := by
  refine le_antisymm ((overlapSupNorm_le_iff hf.complementaryDensity).mpr fun x hx ↦ ?_)
    ((overlapSupNorm_le_iff hf).mpr fun x hx ↦ ?_)
  · rw [overlapFunction_complementaryDensity]
    exact overlapFunction_le_overlapSupNorm hf ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · have h := overlapFunction_le_overlapSupNorm hf.complementaryDensity (x := -x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rwa [overlapFunction_complementaryDensity, neg_neg] at h

/-- Reflecting the complementary density `complementaryDensity f` leaves `overlapFunction f`
invariant at every `x : ℝ`. -/
theorem overlapFunction_reflect_complementaryDensity (f : ℝ → ℝ) (x : ℝ) :
    overlapFunction (reflectDensity (complementaryDensity f)) x = overlapFunction f x := by
  rw [overlapFunction_reflectDensity, overlapFunction_complementaryDensity, neg_neg]

/-- If `f` is even on `[-1, 1]`, then `overlapFunction f` is an even function on `ℝ`. -/
theorem overlapFunction_even_of_even {f : ℝ → ℝ}
    (heven : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f (-x) = f x) (x : ℝ) :
    overlapFunction f (-x) = overlapFunction f x := by
  rw [← overlapFunction_reflectDensity]; unfold overlapFunction
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at ht
  rw [show reflectDensity f t = f t from heven t ht, complementaryDensity_reflectDensity]
  by_cases hxt : x + t ∈ Set.Icc (-1 : ℝ) 1
  · rw [complementaryDensity_of_mem _ ⟨by linarith [hxt.2], by linarith [hxt.1]⟩,
      complementaryDensity_of_mem _ hxt, heven (x + t) hxt]
  · rw [complementaryDensity_of_notMem _ (fun h ↦ hxt ⟨by linarith [h.2], by linarith [h.1]⟩),
      complementaryDensity_of_notMem _ hxt]

/-! ### Real sine-cosine Fourier coefficient definitions on `[-1, 1]` and `[-2, 2]` -/

/-- Real cosine Fourier coefficient `c_k` of `f` on `[-1, 1]`, adopting the paper's convention
`c_0 = 1 / 2` (for unit-mass densities) and `c_k = ∫_{-1}^1 cos(k π x) f(x) dx` for `k ≥ 1`. -/
noncomputable def cosCoeff1 (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x
  else ∫ x in (-1 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) * f x

theorem cosCoeff1_def (f : ℝ → ℝ) :
    cosCoeff1 f = fun k : ℕ ↦
      if k = 0 then (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x
      else ∫ x in (-1 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) * f x := by rfl

@[simp]
theorem cosCoeff1_zero (f : ℝ → ℝ) :
    cosCoeff1 f 0 = (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x := by simp [cosCoeff1]

/-- For any admissible density `f`, `cosCoeff1 f 0 = 1 / 2`. -/
theorem cosCoeff1_zero_of_admissible {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    cosCoeff1 f 0 = 1 / 2 := by simp [cosCoeff1, hf.2.2]

/-- For `k ≥ 1`, `cosCoeff1 f k = ∫_{-1}^1 cos(k π x) f(x) dx`. -/
theorem cosCoeff1_of_pos (f : ℝ → ℝ) {k : ℕ} (hk : 0 < k) :
    cosCoeff1 f k = ∫ x in (-1 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) * f x := by
  simp [cosCoeff1, hk.ne']

/-- Real sine Fourier coefficient `d_k = ∫_{-1}^1 sin(k π x) f(x) dx` of `f` on `[-1, 1]`. -/
noncomputable def sinCoeff1 (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * x) * f x

theorem sinCoeff1_def (f : ℝ → ℝ) :
    sinCoeff1 f = fun k : ℕ ↦ ∫ x in (-1 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * x) * f x := by rfl

@[simp]
theorem sinCoeff1_apply (f : ℝ → ℝ) (k : ℕ) :
    sinCoeff1 f k = ∫ x in (-1 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * x) * f x := by rfl

/-- At `k = 0`, `sinCoeff1 f 0 = 0`. -/
theorem sinCoeff1_zero (f : ℝ → ℝ) : sinCoeff1 f 0 = 0 := by simp

/-- Real cosine Fourier coefficient `(1 / 2) ∫_{-2}^2 cos(m π x / 2) h(x) dx` of `h` on `[-2, 2]`
(giving `a_m` for `h = zeroExtendIcc f` and `A_m` for `h = overlapFunction f` when `m ≥ 1`). -/
noncomputable def cosCoeff2 (h : ℝ → ℝ) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, Real.cos ((m : ℝ) * Real.pi * x / 2) * h x

theorem cosCoeff2_def (h : ℝ → ℝ) :
    cosCoeff2 h = fun m : ℕ ↦
      (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, Real.cos ((m : ℝ) * Real.pi * x / 2) * h x := by rfl

@[simp]
theorem cosCoeff2_apply (h : ℝ → ℝ) (m : ℕ) :
    cosCoeff2 h m =
      (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, Real.cos ((m : ℝ) * Real.pi * x / 2) * h x := by rfl

/-- Real sine Fourier coefficient `(1 / 2) ∫_{-2}^2 sin(m π x / 2) h(x) dx` of `h` on `[-2, 2]`
(giving `b_m` for `h = zeroExtendIcc f` and `B_m` for `h = overlapFunction f` when `m ≥ 1`). -/
noncomputable def sinCoeff2 (h : ℝ → ℝ) (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, Real.sin ((m : ℝ) * Real.pi * x / 2) * h x

theorem sinCoeff2_def (h : ℝ → ℝ) :
    sinCoeff2 h = fun m : ℕ ↦
      (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, Real.sin ((m : ℝ) * Real.pi * x / 2) * h x := by rfl

@[simp]
theorem sinCoeff2_apply (h : ℝ → ℝ) (m : ℕ) :
    sinCoeff2 h m =
      (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, Real.sin ((m : ℝ) * Real.pi * x / 2) * h x := by rfl

/-- At `m = 0`, `sinCoeff2 h 0 = 0`. -/
theorem sinCoeff2_zero (h : ℝ → ℝ) : sinCoeff2 h 0 = 0 := by simp

end Papers.arxiv_2201_05704
