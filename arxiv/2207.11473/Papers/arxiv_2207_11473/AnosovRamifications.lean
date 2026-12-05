module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwo Dong Lin, Jordan M. Stoyanov, "New
   Characterizations of the Gamma Distribution via Independence of Two Statistics by Using
   Anosov's Theorem", arXiv:2207.11473, https://arxiv.org/abs/2207.11473v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GammaConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Anosov's Theorem, Its Normal and Gamma Ramifications, and Smooth ODE Specialization

This module formalizes in Lean with standard axioms the analytic characterization machinery of
Gwo Dong Lin and Jordan M. Stoyanov, *New Characterizations of the Gamma Distribution via
Independence of Two Statistics by Using Anosov's Theorem* (`arXiv:2207.11473`), covering
shape--scale Gamma and Gaussian density predicates, the Anosov torus and Studentized parameter
domain, Anosov's theorem, its normal and Gamma ramifications, and the smooth ODE specialization.

## Main declarations
* `Papers.arxiv_2207_11473.gammaDensity`, `Papers.arxiv_2207_11473.IsGammaDensity`,
  `Papers.arxiv_2207_11473.IsGammaDensityOnIoi`,
  `Papers.arxiv_2207_11473.HasPosContDensityOnIoi`, `Papers.arxiv_2207_11473.IsNormalDensity`,
  `Papers.arxiv_2207_11473.HasPosContDensityOnUniv`.
* `Papers.arxiv_2207_11473.anosovTorus`, `Papers.arxiv_2207_11473.sphereResidual`,
  `Papers.arxiv_2207_11473.studentizedDomain`.
* `Papers.arxiv_2207_11473.anosov_theorem`, `Papers.arxiv_2207_11473.theorem_A`,
  `Papers.arxiv_2207_11473.theorem_B`, `Papers.arxiv_2207_11473.theorem_B_subtype`.
* `Papers.arxiv_2207_11473.remark3_ode_of_contDiffOn`,
  `Papers.arxiv_2207_11473.remark3_isGammaDensityOnIoi_of_ode`.

## Source correspondence
`main.tex`:
* Section 1, lines 60--65: `gammaDensity`, `IsGammaDensity`, `IsGammaDensityOnIoi`,
  `HasPosContDensityOnIoi`, `withDensity_gammaDensity_eq_gammaScaleMeasure`,
  `hasPosContDensityOnIoi_gammaScaleMeasure`.
* Section 4, Anosov's Theorem and Eq. (9)--(10), lines 327--350: `IsNormalDensity`,
  `HasPosContDensityOnUniv`, `anosovTorus`, `isCompact_anosovTorus`, `anosov_theorem`.
* Section 4, Eq. (11), lines 352--375: `sphereResidual`, `studentizedDomain`,
  `mem_Icc_neg_one_zero_of_mem_studentizedDomain`, `sphereResidual_nonneg_of_mem_studentizedDomain`,
  `isClosed_studentizedDomain`, `isCompact_studentizedDomain`, `nonempty_studentizedDomain`.
* Section 4, Theorem A, Theorem B, Eq. (12), and Remark 3, lines 381--431: `theorem_A`,
  `theorem_B`, `theorem_B_subtype`, `remark3_ode_of_contDiffOn`,
  `remark3_isGammaDensityOnIoi_of_ode`.

## Formalization Notes
None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2207_11473

/-! ### Gamma and Normal Density Predicates -/

/-- The shape--scale Gamma probability density function on `ℝ` with shape `a` and scale `b`. -/
def gammaDensity (a b x : ℝ) : ℝ :=
  if 0 < x then 1 / (Real.Gamma a * b ^ a) * x ^ (a - 1) * Real.exp (-x / b) else 0

/-- Definitional unfolding of `gammaDensity`. -/
theorem gammaDensity_def (a b x : ℝ) :
    gammaDensity a b x =
      if 0 < x then 1 / (Real.Gamma a * b ^ a) * x ^ (a - 1) * Real.exp (-x / b) else 0 := by
  unfold gammaDensity; rfl

/-- Evaluation of `gammaDensity` at a positive real argument. -/
@[simp, grind =]
theorem gammaDensity_of_pos {a b x : ℝ} (hx : 0 < x) :
    gammaDensity a b x = 1 / (Real.Gamma a * b ^ a) * x ^ (a - 1) * Real.exp (-x / b) := by
  rw [gammaDensity_def, ite_eq_left hx]

/-- Evaluation of `gammaDensity` at a nonpositive real argument. -/
@[simp, grind =]
theorem gammaDensity_of_nonpos {a b x : ℝ} (hx : x ≤ 0) : gammaDensity a b x = 0 := by
  rw [gammaDensity_def, ite_eq_right (not_lt.mpr hx)]

/-- On `(0, ∞)`, `gammaDensity a b` agrees with Mathlib's `ProbabilityTheory.gammaPDFReal a b⁻¹`. -/
theorem gammaDensity_eq_gammaPDFReal_of_pos {a b x : ℝ} (hb : 0 ≤ b) (hx : 0 < x) :
    gammaDensity a b x = ProbabilityTheory.gammaPDFReal a b⁻¹ x := by
  rw [gammaDensity_of_pos hx, ProbabilityTheory.gammaPDFReal, ite_eq_left hx.le,
    Real.inv_rpow hb, show -x / b = -(b⁻¹ * x) by ring]
  ring

/-- The shape--scale Gamma density is continuous on `(0, ∞)` for all `a, b : ℝ`. -/
theorem continuousOn_gammaDensity_Ioi (a b : ℝ) : ContinuousOn (gammaDensity a b) (Ioi 0) := by
  refine ContinuousOn.congr
    (f := fun x ↦ 1 / (Real.Gamma a * b ^ a) * x ^ (a - 1) * Real.exp (-x / b)) ?_
    fun x hx ↦ gammaDensity_of_pos hx
  exact (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx))).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_id.neg.div_const b))

/-- For `0 < a`, `0 < b`, and `0 < x`, `gammaDensity a b x` is strictly positive. -/
theorem gammaDensity_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    0 < gammaDensity a b x := by
  rw [gammaDensity_eq_gammaPDFReal_of_pos hb.le hx]
  exact ProbabilityTheory.gammaPDFReal_pos ha (inv_pos.mpr hb) hx

/-- For `0 < a` and `0 < b`, `gammaDensity a b` is nonnegative everywhere. -/
theorem gammaDensity_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ gammaDensity a b x := by
  by_cases hx : 0 < x
  · exact (gammaDensity_pos ha hb hx).le
  · rw [gammaDensity_of_nonpos (not_lt.mp hx)]

private theorem gammaDensity_ae_eq_gammaPDFReal {a b : ℝ} (hb : 0 ≤ b) :
    gammaDensity a b =ᵐ[volume] ProbabilityTheory.gammaPDFReal a b⁻¹ := by
  have hzero : ({0} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) :=
    mem_ae_iff.mpr (by simpa only [compl_compl] using measure_singleton (0 : ℝ))
  filter_upwards [hzero] with x hx
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [gammaDensity_of_nonpos hneg.le, ProbabilityTheory.gammaPDFReal,
      ite_eq_right (not_le.mpr hneg)]
  · exact (hx rfl).elim
  · exact gammaDensity_eq_gammaPDFReal_of_pos hb hpos

/-- For `0 < a` and `0 < b`, `gammaDensity a b` is integrable on `(0, ∞)`. -/
theorem integrableOn_gammaDensity_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (gammaDensity a b) (Ioi 0) :=
  (TauCeti.Probability.integrable_gammaPDFReal ha (inv_pos.mpr hb)).integrableOn.congr_fun
    (fun _ hx ↦ (gammaDensity_eq_gammaPDFReal_of_pos hb.le hx).symm) measurableSet_Ioi

/-- For `0 < a` and `0 < b`, `gammaDensity a b` integrates to `1` over `(0, ∞)`. -/
@[simp]
theorem integral_gammaDensity_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi 0, gammaDensity a b x = 1 := by
  have hae : gammaDensity a b =ᵐ[volume.restrict (Ioi 0)] ProbabilityTheory.gammaPDFReal a b⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact gammaDensity_eq_gammaPDFReal_of_pos hb.le hx
  rw [integral_congr_ae hae, ← integral_Ici_eq_integral_Ioi]
  have hint := TauCeti.Probability.integrable_gammaPDFReal ha (inv_pos.mpr hb)
  have hnn := ProbabilityTheory.gammaPDFReal_nonneg ha (inv_pos.mpr hb)
  have hfull : ∫ x, ProbabilityTheory.gammaPDFReal a b⁻¹ x = 1 := by
    have h1 := ProbabilityTheory.lintegral_gammaPDF_eq_one ha (inv_pos.mpr hb)
    unfold ProbabilityTheory.gammaPDF at h1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).mp h1
  have hcompl : ∫ x in Iio 0, ProbabilityTheory.gammaPDFReal a b⁻¹ x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x < 0) ↦ by
      rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hx)]
  have hsplit := integral_add_compl (s := Ici (0 : ℝ)) measurableSet_Ici hint
  rw [compl_Ici, hcompl, add_zero] at hsplit
  exact hsplit.trans hfull

/-- Weighting Lebesgue measure by `gammaDensity a b` yields
`ProbabilityTheory.gammaScaleMeasure a b`. -/
theorem withDensity_gammaDensity_eq_gammaScaleMeasure {a b : ℝ} (hb : 0 ≤ b) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (gammaDensity a b x)) =
      ProbabilityTheory.gammaScaleMeasure a b := by
  rw [ProbabilityTheory.gammaScaleMeasure_def, ProbabilityTheory.gammaMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [gammaDensity_ae_eq_gammaPDFReal hb] with x hx
  rw [ProbabilityTheory.gammaPDF, hx]

/-- Predicate asserting that `f` equals `gammaDensity a b` on `ℝ` for some `a, b > 0`. -/
def IsGammaDensity (f : ℝ → ℝ) : Prop :=
  ∃ a > 0, ∃ b > 0, ∀ x : ℝ, f x = gammaDensity a b x

/-- Definitional unfolding of `IsGammaDensity`. -/
theorem isGammaDensity_def (f : ℝ → ℝ) :
    IsGammaDensity f ↔ ∃ a > 0, ∃ b > 0, ∀ x : ℝ, f x = gammaDensity a b x := Iff.rfl

/-- Every `gammaDensity a b` with `0 < a` and `0 < b` satisfies `IsGammaDensity`. -/
theorem isGammaDensity_gammaDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsGammaDensity (gammaDensity a b) :=
  ⟨a, ha, b, hb, fun _ ↦ rfl⟩

/-- Predicate asserting that `f : ℝ → ℝ` agrees on `(0, ∞)` with `gammaDensity a b` (`a, b > 0`). -/
def IsGammaDensityOnIoi (f : ℝ → ℝ) : Prop :=
  ∃ a > 0, ∃ b > 0, ∀ x > 0, f x = gammaDensity a b x

/-- Definitional unfolding of `IsGammaDensityOnIoi`. -/
theorem isGammaDensityOnIoi_def (f : ℝ → ℝ) :
    IsGammaDensityOnIoi f ↔ ∃ a > 0, ∃ b > 0, ∀ x > 0, f x = gammaDensity a b x := Iff.rfl

/-- Every global Gamma density restricts to a Gamma density on `(0, ∞)`. -/
theorem IsGammaDensity.isGammaDensityOnIoi {f : ℝ → ℝ} (hf : IsGammaDensity f) :
    IsGammaDensityOnIoi f :=
  let ⟨a, ha, b, hb, hfx⟩ := hf; ⟨a, ha, b, hb, fun x _ ↦ hfx x⟩

/-- Predicate asserting that `F` is a probability measure on `(0, ∞)` with positive continuous
density `f` on `(0, ∞)`. -/
def HasPosContDensityOnIoi (F : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi 0) ∧ (∀ x > 0, 0 < f x) ∧
    F = volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then f x else 0)) ∧
    IsProbabilityMeasure F

/-- Definitional unfolding of `HasPosContDensityOnIoi`. -/
theorem hasPosContDensityOnIoi_def (F : Measure ℝ) (f : ℝ → ℝ) :
    HasPosContDensityOnIoi F f ↔ ContinuousOn f (Ioi 0) ∧ (∀ x > 0, 0 < f x) ∧
      F = volume.withDensity (fun x ↦ ENNReal.ofReal (if 0 < x then f x else 0)) ∧
      IsProbabilityMeasure F := Iff.rfl

private lemma HasPosContDensityOnIoi.indicator_props {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) :
    (∀ x, 0 ≤ (Ioi 0).indicator f x) ∧ ∫⁻ x, ENNReal.ofReal ((Ioi 0).indicator f x) = 1 := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx]; exact (hF.2.1 x hx).le
    · rw [Set.indicator_of_notMem hx]
  · rcases hF with ⟨_, _, hF_eq, hprob⟩; have huniv : F univ = 1 := hprob.measure_univ
    rwa [hF_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv

/-- A positive continuous probability density on `(0, ∞)` is integrable on `(0, ∞)`. -/
theorem HasPosContDensityOnIoi.integrableOn_Ioi {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) : IntegrableOn f (Ioi 0) := by
  refine (integrable_indicator_iff measurableSet_Ioi).mp
    ⟨(aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      (hF.1.aestronglyMeasurable measurableSet_Ioi), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF.indicator_props.1), hF.indicator_props.2]
  exact ENNReal.one_lt_top

/-- A positive continuous probability density on `(0, ∞)` integrates to `1` over `(0, ∞)`. -/
theorem HasPosContDensityOnIoi.integral_Ioi_eq_one {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) : ∫ x in Ioi 0, f x = 1 := by
  have hind_int := (integrable_indicator_iff measurableSet_Ioi).mpr hF.integrableOn_Ioi
  have hlint := hF.indicator_props.2
  rw [← ofReal_integral_eq_lintegral_ofReal hind_int (ae_of_all _ hF.indicator_props.1),
    integral_indicator measurableSet_Ioi, ← ENNReal.ofReal_one] at hlint
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun x hx ↦ (hF.2.1 x hx).le) zero_le_one).mp hlint

/-- Any measure satisfying `HasPosContDensityOnIoi` assigns zero mass to `(-∞, 0]`. -/
theorem HasPosContDensityOnIoi.measure_Iic_zero {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) : F (Iic 0) = 0 := by
  rw [hF.2.2.1, withDensity_apply _ measurableSet_Iic, setLIntegral_congr_fun measurableSet_Iic
    fun x hx ↦ by rw [ite_eq_right (not_lt.mpr hx), ENNReal.ofReal_zero], lintegral_zero]

/-- Any measure satisfying `HasPosContDensityOnIoi` is atomless (`NullSingletonClass`). -/
theorem HasPosContDensityOnIoi.nullSingletonClass {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) : NullSingletonClass F := by rw [hF.2.2.1]; infer_instance

/-- If `HasPosContDensityOnIoi F f` holds and `f` agrees with `gammaDensity a b` on `(0, ∞)` for
`b > 0`, then `F = ProbabilityTheory.gammaScaleMeasure a b`. -/
theorem HasPosContDensityOnIoi.eq_gammaScaleMeasure_of_eq_gammaDensity {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {a b : ℝ} (hb : 0 < b)
    (hf : ∀ x > 0, f x = gammaDensity a b x) : F = ProbabilityTheory.gammaScaleMeasure a b := by
  rw [hF.2.2.1, ← withDensity_gammaDensity_eq_gammaScaleMeasure hb.le]; congr 1; ext x
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, hf x hx]
  · rw [ite_eq_right hx, gammaDensity_of_nonpos (not_lt.mp hx)]

/-- The law `ProbabilityTheory.gammaScaleMeasure a b` (`0 < a`, `0 < b`) has positive continuous
density `gammaDensity a b` on `(0, ∞)`. -/
theorem hasPosContDensityOnIoi_gammaScaleMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasPosContDensityOnIoi (ProbabilityTheory.gammaScaleMeasure a b) (gammaDensity a b) := by
  refine ⟨continuousOn_gammaDensity_Ioi a b, fun x hx ↦ gammaDensity_pos ha hb hx, ?_,
    ProbabilityTheory.isProbabilityMeasure_gammaScaleMeasure ha hb⟩
  have hfun : (fun x ↦ ENNReal.ofReal (if 0 < x then gammaDensity a b x else 0)) =
      fun x ↦ ENNReal.ofReal (gammaDensity a b x) := by
    ext x; by_cases hx : 0 < x
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx, gammaDensity_of_nonpos (not_lt.mp hx)]
  rw [hfun, withDensity_gammaDensity_eq_gammaScaleMeasure hb.le]

/-- Predicate asserting that `f : ℝ → ℝ` is a non-degenerate Gaussian density on `ℝ` (`v ≠ 0`). -/
def IsNormalDensity (f : ℝ → ℝ) : Prop :=
  ∃ m : ℝ, ∃ v : ℝ≥0, v ≠ 0 ∧ ∀ x : ℝ, f x = ProbabilityTheory.gaussianPDFReal m v x

/-- Definitional unfolding of `IsNormalDensity`. -/
theorem isNormalDensity_def (f : ℝ → ℝ) : IsNormalDensity f ↔
    ∃ m : ℝ, ∃ v : ℝ≥0, v ≠ 0 ∧ ∀ x : ℝ, f x = ProbabilityTheory.gaussianPDFReal m v x := Iff.rfl

/-- Predicate asserting that `F` is a probability measure on `ℝ` with positive continuous density
`f` on `ℝ`. -/
def HasPosContDensityOnUniv (F : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x : ℝ, 0 < f x) ∧
    F = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧ IsProbabilityMeasure F

/-- Definitional unfolding of `HasPosContDensityOnUniv`. -/
theorem hasPosContDensityOnUniv_def (F : Measure ℝ) (f : ℝ → ℝ) :
    HasPosContDensityOnUniv F f ↔ Continuous f ∧ (∀ x : ℝ, 0 < f x) ∧
      F = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧ IsProbabilityMeasure F := Iff.rfl

/-- A positive continuous probability density on `ℝ` is Lebesgue-integrable. -/
theorem HasPosContDensityOnUniv.integrable {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnUniv F f) : Integrable f := by
  rcases hF with ⟨hcont, hpos, hF_eq, hprob⟩; refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have huniv : F univ = 1 := hprob.measure_univ
  rw [hF_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (hpos x).le), huniv]
  exact ENNReal.one_lt_top

/-- A positive continuous probability density on `ℝ` integrates to `1` over `ℝ`. -/
theorem HasPosContDensityOnUniv.integral_eq_one {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnUniv F f) : ∫ x, f x = 1 := by
  have hint : Integrable f := hF.integrable; rcases hF with ⟨_, hpos, hF_eq, hprob⟩
  have huniv : F univ = 1 := hprob.measure_univ
  rw [hF_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (hpos x).le),
    ← ENNReal.ofReal_one] at huniv
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (hpos x).le) zero_le_one).mp huniv

/-- Every non-degenerate Gaussian law `ProbabilityTheory.gaussianReal m v` (`v ≠ 0`) has positive
continuous density `ProbabilityTheory.gaussianPDFReal m v` on `ℝ`. -/
theorem hasPosContDensityOnUniv_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    HasPosContDensityOnUniv (ProbabilityTheory.gaussianReal m v)
      (ProbabilityTheory.gaussianPDFReal m v) := by
  refine ⟨?_, fun x ↦ ProbabilityTheory.gaussianPDFReal_pos m v x hv,
    ProbabilityTheory.gaussianReal_of_var_ne_zero m hv, inferInstance⟩
  unfold ProbabilityTheory.gaussianPDFReal; fun_prop

/-! ### Anosov Torus, Sphere Residual, and Studentized Domain -/

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] {s : Finset ι} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum {α ι : Type*} [TopologicalSpace α] {D : Set α} {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) D) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The `(n - 2)`-dimensional spherical-coordinate box `[0, π]^{n - 3} × [0, 2π]` appearing in
Anosov's normal characterization theorem. -/
def anosovTorus (n : ℕ) : Set (Fin (n - 2) → ℝ) :=
  {φ | (∀ j : Fin (n - 2), (j : ℕ) + 1 < n - 2 → φ j ∈ Icc 0 Real.pi) ∧
    (∀ j : Fin (n - 2), (j : ℕ) + 1 = n - 2 → φ j ∈ Icc 0 (2 * Real.pi))}

/-- Definitional unfolding of `anosovTorus`. -/
theorem anosovTorus_def (n : ℕ) :
    anosovTorus n =
      {φ | (∀ j : Fin (n - 2), (j : ℕ) + 1 < n - 2 → φ j ∈ Icc 0 Real.pi) ∧
        (∀ j : Fin (n - 2), (j : ℕ) + 1 = n - 2 → φ j ∈ Icc 0 (2 * Real.pi))} := by
  unfold anosovTorus; rfl

/-- The Anosov torus `anosovTorus n` is compact for every `n : ℕ`. -/
theorem isCompact_anosovTorus (n : ℕ) : IsCompact (anosovTorus n) := by
  have heq : anosovTorus n = Set.pi Set.univ (fun j : Fin (n - 2) ↦
      if (j : ℕ) + 1 < n - 2 then Icc 0 Real.pi else Icc 0 (2 * Real.pi)) := by
    ext φ; simp only [anosovTorus, Set.mem_ofPred_eq, mem_univ_pi]
    refine ⟨fun ⟨h1, h2⟩ j ↦ ?_, fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
    · split_ifs with hj
      · exact h1 j hj
      · exact h2 j (by omega)
    · have hj' := h j; rwa [ite_eq_left hj] at hj'
    · have hnot : ¬ ((j : ℕ) + 1 < n - 2) := by omega
      have hj' := h j; rwa [ite_eq_right hnot] at hj'
  rw [heq]; refine isCompact_univ_pi fun _ ↦ ?_; split_ifs <;> exact isCompact_Icc

/-- The Anosov torus `anosovTorus n` is closed for every `n : ℕ`. -/
theorem isClosed_anosovTorus (n : ℕ) : IsClosed (anosovTorus n) :=
  (isCompact_anosovTorus n).isClosed

/-- The Anosov torus `anosovTorus n` is nonempty for every `n : ℕ`. -/
theorem nonempty_anosovTorus (n : ℕ) : (anosovTorus n).Nonempty :=
  ⟨0, fun _ _ ↦ ⟨le_rfl, Real.pi_pos.le⟩, fun _ _ ↦ ⟨le_rfl, by positivity⟩⟩

/-- Partial unit-sphere residual `1 - ∑_{i < k} t_i^2` of a vector `t : Fin m → ℝ`. -/
def sphereResidual {m : ℕ} (k : ℕ) (t : Fin m → ℝ) : ℝ :=
  1 - ∑ i : Fin m, if (i : ℕ) < k then t i ^ 2 else 0

/-- Definitional unfolding of `sphereResidual`. -/
theorem sphereResidual_def {m : ℕ} (k : ℕ) (t : Fin m → ℝ) :
    sphereResidual k t = 1 - ∑ i : Fin m, if (i : ℕ) < k then t i ^ 2 else 0 := by
  unfold sphereResidual; rfl

/-- At `k = 0`, `sphereResidual 0 t = 1`. -/
@[simp, grind =]
theorem sphereResidual_zero {m : ℕ} (t : Fin m → ℝ) : sphereResidual 0 t = 1 := by
  simp [sphereResidual]

/-- One-step recursion `sphereResidual (k + 1) t = sphereResidual k t - (t ⟨k, hk⟩)^2`. -/
theorem sphereResidual_succ {m : ℕ} (k : ℕ) (hk : k < m) (t : Fin m → ℝ) :
    sphereResidual (k + 1) t = sphereResidual k t - t ⟨k, hk⟩ ^ 2 := by
  simp only [sphereResidual]
  have hsplit : ∀ i : Fin m, (if (i : ℕ) < k + 1 then t i ^ 2 else 0) =
      (if (i : ℕ) < k then t i ^ 2 else 0) + (if i = ⟨k, hk⟩ then t i ^ 2 else 0) := fun i ↦ by
    by_cases hik : (i : ℕ) < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl k hik
      rw [ite_eq_left (Nat.lt_succ_of_lt hik), ite_eq_left hik, ite_eq_right hne, add_zero]
    · by_cases hieq : i = ⟨k, hk⟩
      · subst hieq
        rw [ite_eq_left (Nat.lt_succ_self k), ite_eq_right (Nat.lt_irrefl k),
          ite_eq_left rfl, zero_add]
      · have hne_val : (i : ℕ) ≠ k := fun h ↦ hieq (Fin.ext h)
        rw [ite_eq_right (by omega), ite_eq_right hik, ite_eq_right hieq, add_zero]
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

/-- At `k = m`, `sphereResidual m t = 1 - ∑ i, t i ^ 2`. -/
@[simp, grind =]
theorem sphereResidual_full {m : ℕ} (t : Fin m → ℝ) :
    sphereResidual m t = 1 - ∑ i : Fin m, t i ^ 2 := by
  simp [sphereResidual]

/-- Continuity of `sphereResidual k` on `Fin m → ℝ`. -/
theorem continuous_sphereResidual {m : ℕ} (k : ℕ) : Continuous (sphereResidual (m := m) k) := by
  unfold sphereResidual; refine continuous_const.sub (continuous_sum fun i _ ↦ ?_)
  by_cases h : (i : ℕ) < k
  · simp only [ite_eq_left h]; exact (continuous_apply i).pow 2
  · simp only [ite_eq_right h]; exact continuous_const

/-- The Studentized order-statistic parameter domain in `ℝ^{n - 2}` obtained from Helmert-type
orthogonal coordinates of ordered samples. -/
def studentizedDomain (n : ℕ) : Set (Fin (n - 2) → ℝ) :=
  {t | ∀ idx : Fin (n - 2),
    if (idx : ℕ) = 0 then
      -1 ≤ t idx ∧ t idx ≤ -1 / ((n : ℝ) - 1)
    else
      let k : ℕ := (idx : ℕ) + 1
      let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
      max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * t prev)
          (-Real.sqrt (sphereResidual (k - 1) t)) ≤ t idx ∧
        t idx ≤ -Real.sqrt (sphereResidual (k - 1) t) / ((n : ℝ) - (k : ℝ))}

/-- Definitional unfolding of `studentizedDomain`. -/
theorem studentizedDomain_def (n : ℕ) :
    studentizedDomain n =
      {t | ∀ idx : Fin (n - 2),
        if (idx : ℕ) = 0 then
          -1 ≤ t idx ∧ t idx ≤ -1 / ((n : ℝ) - 1)
        else
          let k : ℕ := (idx : ℕ) + 1
          let prev : Fin (n - 2) :=
            ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
          max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * t prev)
              (-Real.sqrt (sphereResidual (k - 1) t)) ≤ t idx ∧
            t idx ≤ -Real.sqrt (sphereResidual (k - 1) t) / ((n : ℝ) - (k : ℝ))} := by
  unfold studentizedDomain; rfl

private lemma studentizedDomain_step_bounds {n : ℕ} {t : Fin (n - 2) → ℝ}
    (ht : t ∈ studentizedDomain n) :
    ∀ k : ℕ, k ≤ n - 2 →
      (∀ idx : Fin (n - 2), (idx : ℕ) < k → t idx ∈ Icc (-1 : ℝ) 0) ∧
        0 ≤ sphereResidual k t ∧ sphereResidual k t ≤ 1
  | 0, _ => ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, by simp⟩
  | m + 1, hm => by
      have hm_lt : m < n - 2 := hm
      have hn3 : 3 ≤ n := by omega
      obtain ⟨hcoord, hres_nonneg, hres_le⟩ :=
        studentizedDomain_step_bounds ht m (Nat.le_of_lt hm_lt)
      let idx0 : Fin (n - 2) := ⟨m, hm_lt⟩
      have hidx0 := ht idx0
      have hcur : t idx0 ∈ Icc (-1 : ℝ) 0 ∧ t idx0 ^ 2 ≤ sphereResidual m t := by
        by_cases hm0 : m = 0
        · subst hm0; simp only [idx0, ite_true, sphereResidual_zero] at hidx0 ⊢
          have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
            have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3; linarith
          have hup : t ⟨0, hm_lt⟩ ≤ 0 :=
            hidx0.2.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn1.le)
          exact ⟨⟨hidx0.1, hup⟩, by nlinarith [hidx0.1, hup]⟩
        · simp only [idx0, ite_eq_right hm0, Nat.add_sub_cancel] at hidx0
          have hnk_pos : (0 : ℝ) < (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by
            have hcast : ((m + 3 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at hcast ⊢; linarith
          have hsqrt_le_one : Real.sqrt (sphereResidual m t) ≤ 1 := by
            simpa using Real.sqrt_le_sqrt hres_le
          have hlow : -Real.sqrt (sphereResidual m t) ≤ t idx0 := (le_max_right _ _).trans hidx0.1
          have hup : t idx0 ≤ 0 := hidx0.2.trans
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hnk_pos.le)
          refine ⟨⟨by linarith, hup⟩, ?_⟩
          have habs : |t idx0| ≤ Real.sqrt (sphereResidual m t) :=
            abs_le.mpr ⟨hlow, hup.trans (Real.sqrt_nonneg _)⟩
          have hsq := sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)).symm)
          rwa [Real.sq_sqrt hres_nonneg] at hsq
      refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hcoord j hlt
        · have hjeq : j = idx0 := Fin.ext heq; exact hjeq ▸ hcur.1
      · rw [sphereResidual_succ m hm_lt t]; exact sub_nonneg.mpr hcur.2
      · rw [sphereResidual_succ m hm_lt t]; linarith [sq_nonneg (t idx0)]

/-- Every coordinate of a point in `studentizedDomain n` lies in `[-1, 0]`. -/
theorem mem_Icc_neg_one_zero_of_mem_studentizedDomain {n : ℕ} {t : Fin (n - 2) → ℝ}
    (ht : t ∈ studentizedDomain n) (i : Fin (n - 2)) : t i ∈ Icc (-1 : ℝ) 0 :=
  (studentizedDomain_step_bounds ht (n - 2) le_rfl).1 i i.isLt

/-- For every `t ∈ studentizedDomain n` and `k ≤ n - 2`, `0 ≤ sphereResidual k t`. -/
theorem sphereResidual_nonneg_of_mem_studentizedDomain {n : ℕ} {t : Fin (n - 2) → ℝ}
    (ht : t ∈ studentizedDomain n) {k : ℕ} (hk : k ≤ n - 2) : 0 ≤ sphereResidual k t :=
  (studentizedDomain_step_bounds ht k hk).2.1

/-- The Studentized domain `studentizedDomain n` is closed in `Fin (n - 2) → ℝ`. -/
theorem isClosed_studentizedDomain (n : ℕ) : IsClosed (studentizedDomain n) := by
  rw [studentizedDomain_def, Set.ofPred_forall]
  refine isClosed_iInter fun idx ↦ ?_
  by_cases h0 : (idx : ℕ) = 0
  · simp only [ite_eq_left h0]
    exact (isClosed_le continuous_const (continuous_apply idx)).inter
      (isClosed_le (continuous_apply idx) continuous_const)
  · simp only [ite_eq_right h0]
    let k : ℕ := (idx : ℕ) + 1
    let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
    have hsqrt : Continuous (fun t : Fin (n - 2) → ℝ ↦ Real.sqrt (sphereResidual (k - 1) t)) :=
      Real.continuous_sqrt.comp (continuous_sphereResidual (k - 1))
    exact (isClosed_le ((continuous_const.mul (continuous_apply prev)).max hsqrt.neg)
      (continuous_apply idx)).inter
      (isClosed_le (continuous_apply idx) (hsqrt.neg.div_const _))

/-- The Studentized domain `studentizedDomain n` is compact in `Fin (n - 2) → ℝ`. -/
theorem isCompact_studentizedDomain (n : ℕ) : IsCompact (studentizedDomain n) :=
  IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin (n - 2) ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 0))
    (isClosed_studentizedDomain n) fun _ ht i _ ↦
      mem_Icc_neg_one_zero_of_mem_studentizedDomain ht i

/-- Measurability of `studentizedDomain n` as a subset of `Fin (n - 2) → ℝ`. -/
theorem measurableSet_studentizedDomain (n : ℕ) : MeasurableSet (studentizedDomain n) :=
  (isClosed_studentizedDomain n).measurableSet

/-- The Studentized domain `studentizedDomain n` is nonempty for every `n : ℕ`. -/
theorem nonempty_studentizedDomain (n : ℕ) : (studentizedDomain n).Nonempty := by
  refine ⟨fun i ↦ if (i : ℕ) = 0 then -1 else 0, fun idx ↦ ?_⟩
  have hn3 : 3 ≤ n := by have := idx.isLt; omega
  by_cases h0 : (idx : ℕ) = 0
  · simp only [ite_eq_left h0, le_refl, true_and]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3; linarith
    have hdiv : 1 / ((n : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hn1 (by linarith)
    rw [neg_div]; linarith
  · simp only [ite_eq_right h0, Nat.add_sub_cancel]
    have hres0 : sphereResidual (idx : ℕ) (fun i : Fin (n - 2) ↦ if (i : ℕ) = 0 then -1 else 0) =
        0 := by
      simp only [sphereResidual]
      let z0 : Fin (n - 2) := ⟨0, by omega⟩
      have hpos_idx : 0 < (idx : ℕ) := Nat.pos_of_ne_zero h0
      have hterm : ∀ i : Fin (n - 2),
          (if (i : ℕ) < (idx : ℕ) then (if (i : ℕ) = 0 then (-1 : ℝ) else 0) ^ 2 else 0) =
            if i = z0 then 1 else 0 := fun i ↦ by
        by_cases hi0 : (i : ℕ) = 0
        · have hieq : i = z0 := Fin.ext hi0
          rw [ite_eq_left (hi0 ▸ hpos_idx), ite_eq_left hi0, ite_eq_left hieq]; norm_num
        · have hine : i ≠ z0 := fun h ↦ hi0 (by rw [h])
          rw [ite_eq_right hine, ite_eq_right hi0]; split_ifs <;> norm_num
      simp_rw [hterm]; simp [z0]
    rw [hres0, Real.sqrt_zero, neg_zero, zero_div]
    refine ⟨max_le (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) ?_) le_rfl, le_rfl⟩
    split_ifs <;> norm_num

/-! ### Private Two-Point Arch-Ratio Rigidity and Parameter Extraction Engine -/

private lemma integrableOn_of_continuousOn_compact {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [T2Space E] {D : Set E}
    (hD_comp : IsCompact D) {μ : Measure E} [IsFiniteMeasure (μ.restrict D)]
    {H : E → ℝ} (hH : ContinuousOn H D) : IntegrableOn H D μ := by
  obtain ⟨C, hC⟩ := (hD_comp.image_of_continuousOn hH).isBounded.exists_norm_le
  refine ⟨hH.aestronglyMeasurable hD_comp.isClosed.measurableSet,
    HasFiniteIntegral.of_bounded (C := C) ?_⟩
  filter_upwards [ae_restrict_mem hD_comp.isClosed.measurableSet] with t ht
  exact hC (H t) (mem_image_of_mem H ht)

private lemma exists_uniform_bound_on_compact {E : Type*} [TopologicalSpace E] {n : ℕ}
    (hn : 3 ≤ n) {D : Set E} (hD_comp : IsCompact D) {σ : Fin n → E → ℝ}
    (hσ_cont : ∀ j, ContinuousOn (σ j) D) : ∃ M > 0, ∀ j : Fin n, ∀ t ∈ D, |σ j t| ≤ M := by
  have hbound : ∀ j : Fin n, ∃ Mj : ℝ, ∀ t ∈ D, ‖σ j t‖ ≤ Mj := fun j ↦ by
    obtain ⟨Mj, hMj⟩ := (hD_comp.image_of_continuousOn (hσ_cont j)).isBounded.exists_norm_le
    exact ⟨Mj, fun t ht ↦ hMj _ (mem_image_of_mem _ ht)⟩
  choose Mf hMf using hbound
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let S : ℝ := Finset.univ.sup' hfin_ne fun j ↦ |Mf j|
  have hS_nn : 0 ≤ S := (abs_nonneg (Mf ⟨0, by omega⟩)).trans
    (Finset.le_sup' (fun j ↦ |Mf j|) (Finset.mem_univ _))
  refine ⟨1 + S, by linarith, fun j t ht ↦ ?_⟩
  have h1 : |σ j t| ≤ |Mf j| := (hMf j t ht).trans (le_abs_self _)
  have h2 : |Mf j| ≤ S := Finset.le_sup' (fun i ↦ |Mf i|) (Finset.mem_univ j)
  linarith

private lemma strictConvexOn_univ_sq : StrictConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
        = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by
          rw [hab, mul_one, mul_one]
      _ = a * b * (x - y) ^ 2 := by ring
  linarith [mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]

private lemma archRatio_rigidity {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [T2Space E] {D : Set E} (hD_comp : IsCompact D)
    (hD_ne : D.Nonempty) {μ : Measure E} [IsFiniteMeasure (μ.restrict D)]
    {w : E → ℝ} (hw_cont : ContinuousOn w D) (hw_nonneg : ∀ t ∈ D, 0 ≤ w t)
    (hw_pos : 0 < ∫ t in D, w t ∂μ)
    {I : Set ℝ} (hI_conv : Convex ℝ I) {p₀ r₀ q₀ : ℝ} (hp₀ : p₀ ∈ I) (hq₀ : q₀ ∈ I)
    (hpr₀ : p₀ < r₀) (hrq₀ : r₀ < q₀)
    {g φ₀ : ℝ → ℝ} (hg_cont : ContinuousOn g I) (hφ₀_cont : ContinuousOn φ₀ I)
    (hφ₀_strict : StrictConvexOn ℝ I φ₀) {n : ℕ}
    (hstep : ∀ ⦃p q x₁ x₂ : ℝ⦄, p ∈ I → q ∈ I → p < q → x₁ ∈ Ioo p q → x₂ ∈ Ioo p q →
      ∃ (τ : ℝ → E → Fin n → ℝ) (K : E → ℝ),
        (∀ x ∈ ({x₁, x₂} : Set ℝ), ∀ j, ContinuousOn (τ x · j) D) ∧
        (∀ x ∈ ({x₁, x₂} : Set ℝ), ∀ t ∈ D, ∀ j, τ x t j ∈ Icc p q) ∧
        (∀ x ∈ ({x₁, x₂} : Set ℝ), ∀ t ∈ D, ∑ j, (τ x t j - x) = 0) ∧
        ContinuousOn K D ∧ (∀ t ∈ D, 0 < K t) ∧
        (∀ x ∈ ({x₁, x₂} : Set ℝ), ∀ t ∈ D, ∑ j, (φ₀ (τ x t j) - φ₀ x) = K t) ∧
        ∫ t in D, Real.exp (∑ j, (g (τ x₁ t j) - g x₁)) * w t ∂μ =
          ∫ t in D, Real.exp (∑ j, (g (τ x₂ t j) - g x₂)) * w t ∂μ) :
    ∃ c₀ b₀ d₀ : ℝ, ∀ x ∈ I, g x = c₀ * φ₀ x + b₀ * x + d₀ := by
  have harch_pos : ∀ {p q y : ℝ}, p ∈ I → q ∈ I → p < q → y ∈ Ioo p q →
      0 < φ₀ p + (φ₀ q - φ₀ p) / (q - p) * (y - p) - φ₀ y := by
    intro p q y hp hq hpq hy
    have hqp : 0 < q - p := sub_pos.mpr hpq
    let θ : ℝ := (y - p) / (q - p)
    have hθ0 : 0 < θ := div_pos (sub_pos.mpr hy.1) hqp
    have hθ1 : 0 < 1 - θ := by linarith [(div_lt_one hqp).mpr (by linarith [hy.2] : y - p < q - p)]
    have hcomb : (1 - θ) • p + θ • q = y := by
      simp only [smul_eq_mul, θ]; field_simp [hqp.ne']; ring
    have hsc := hφ₀_strict.2 hp hq hpq.ne hθ1 hθ0 (by ring)
    rw [hcomb] at hsc; simp only [smul_eq_mul, θ] at hsc
    have hlin : (1 - (y - p) / (q - p)) * φ₀ p + (y - p) / (q - p) * φ₀ q =
        φ₀ p + (φ₀ q - φ₀ p) / (q - p) * (y - p) := by field_simp [hqp.ne']; ring
    linarith
  have hlocal : ∀ {p q : ℝ}, p ∈ I → q ∈ I → p < q →
      ∃ c b d : ℝ, ∀ y ∈ Icc p q, g y = c * φ₀ y + b * y + d := by
    intro p q hp hq hpq
    have hsub : Icc p q ⊆ I := hI_conv.ordConnected.out hp hq
    have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
    let L : ℝ → ℝ := fun x ↦ g p + (g q - g p) / (q - p) * (x - p)
    let B : ℝ → ℝ := fun x ↦ φ₀ p + (φ₀ q - φ₀ p) / (q - p) * (x - p) - φ₀ x
    have hLp : L p = g p := by simp [L]
    have hLq : L q = g q := by simp only [L]; field_simp [hqp]; ring
    have hBp : B p = 0 := by simp [B]
    have hBq : B q = 0 := by simp only [B]; field_simp [hqp]; ring
    have hL_cont : ContinuousOn L (Icc p q) :=
      continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hB_cont : ContinuousOn B (Icc p q) :=
      (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
        (hφ₀_cont.mono hsub)
    have hg_Icc : ContinuousOn g (Icc p q) := hg_cont.mono hsub
    have hno_lt : ∀ y₁ ∈ Ioo p q, ∀ y₂ ∈ Ioo p q,
        ¬ ((L y₂ - g y₂) / B y₂ < (L y₁ - g y₁) / B y₁) := by
      intro y₁ hy₁ y₂ hy₂ hlt
      let r₁ : ℝ := (L y₁ - g y₁) / B y₁
      let r₂ : ℝ := (L y₂ - g y₂) / B y₂
      let c₁ : ℝ := (r₂ + 2 * r₁) / 3
      let c₂ : ℝ := (2 * r₂ + r₁) / 3
      have hc2_gt : r₂ < c₂ := by change r₂ < (2 * r₂ + r₁) / 3; linarith
      have hc12 : c₂ < c₁ := by change (2 * r₂ + r₁) / 3 < (r₂ + 2 * r₁) / 3; linarith
      have hc1_lt : c₁ < r₁ := by change (r₂ + 2 * r₁) / 3 < r₁; linarith
      let h₁ : ℝ → ℝ := fun x ↦ g x - L x + c₁ * B x
      let h₂ : ℝ → ℝ := fun x ↦ g x - L x + c₂ * B x
      have hh₁_cont : ContinuousOn h₁ (Icc p q) :=
        (hg_Icc.sub hL_cont).add (continuousOn_const.mul hB_cont)
      have hh₂_cont : ContinuousOn h₂ (Icc p q) :=
        (hg_Icc.sub hL_cont).add (continuousOn_const.mul hB_cont)
      obtain ⟨x₁, hx₁_mem, hx₁_min⟩ :=
        isCompact_Icc.exists_isMinOn ⟨p, left_mem_Icc.mpr hpq.le⟩ hh₁_cont
      obtain ⟨x₂, hx₂_mem, hx₂_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨p, left_mem_Icc.mpr hpq.le⟩ hh₂_cont
      have hh₁_x₁ : h₁ x₁ < 0 := (hx₁_min (Ioo_subset_Icc_self hy₁)).trans_lt <| by
        have hmul := (lt_div_iff₀ (harch_pos hp hq hpq hy₁)).mp hc1_lt
        change g y₁ - L y₁ + c₁ * B y₁ < 0; linarith
      have hh₂_x₂ : 0 < h₂ x₂ := lt_of_lt_of_le (by
        have hmul := (div_lt_iff₀ (harch_pos hp hq hpq hy₂)).mp hc2_gt
        change 0 < g y₂ - L y₂ + c₂ * B y₂; linarith)
        (hx₂_max (Ioo_subset_Icc_self hy₂))
      have hx₁_Ioo : x₁ ∈ Ioo p q :=
        ⟨lt_of_le_of_ne hx₁_mem.1 fun h ↦ by subst h; simp [h₁, hLp, hBp] at hh₁_x₁,
         lt_of_le_of_ne hx₁_mem.2 fun h ↦ by subst h; simp [h₁, hLq, hBq] at hh₁_x₁⟩
      have hx₂_Ioo : x₂ ∈ Ioo p q :=
        ⟨lt_of_le_of_ne hx₂_mem.1 fun h ↦ by subst h; simp [h₂, hLp, hBp] at hh₂_x₂,
         lt_of_le_of_ne hx₂_mem.2 fun h ↦ by subst h; simp [h₂, hLq, hBq] at hh₂_x₂⟩
      obtain ⟨τ, K, hτ_cont, hτ_mem, hτ_sum, hK_cont, hK_pos, hK_eq, hint_eq⟩ :=
        hstep hp hq hpq hx₁_Ioo hx₂_Ioo
      have hx₁_pair : x₁ ∈ ({x₁, x₂} : Set ℝ) := Set.mem_insert x₁ {x₂}
      have hx₂_pair : x₂ ∈ ({x₁, x₂} : Set ℝ) :=
        Set.mem_insert_of_mem x₁ (Set.mem_singleton x₂)
      have hLB_ident : ∀ {x : ℝ}, x ∈ ({x₁, x₂} : Set ℝ) → ∀ t ∈ D,
          ∑ j, (L (τ x t j) - L x) = 0 ∧ ∑ j, (B (τ x t j) - B x) = -K t := by
        intro x hx t ht; refine ⟨?_, ?_⟩
        · have : ∀ j, L (τ x t j) - L x = (g q - g p) / (q - p) * (τ x t j - x) :=
            fun _ ↦ by simp only [L]; ring
          simp_rw [this]; rw [← Finset.mul_sum, hτ_sum x hx t ht, mul_zero]
        · have : ∀ j, B (τ x t j) - B x =
              (φ₀ q - φ₀ p) / (q - p) * (τ x t j - x) - (φ₀ (τ x t j) - φ₀ x) :=
            fun _ ↦ by simp only [B]; ring
          simp_rw [this]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hτ_sum x hx t ht, mul_zero,
            zero_sub, hK_eq x hx t ht]
      have hsum_lower : ∀ t ∈ D, c₁ * K t ≤ ∑ j, (g (τ x₁ t j) - g x₁) := by
        intro t ht
        have htot : ∑ j, ((L (τ x₁ t j) - L x₁) - c₁ * (B (τ x₁ t j) - B x₁)) ≤
            ∑ j, (g (τ x₁ t j) - g x₁) := Finset.sum_le_sum fun j _ ↦ by
          have hm : h₁ x₁ ≤ h₁ (τ x₁ t j) := hx₁_min (hτ_mem x₁ hx₁_pair t ht j)
          dsimp only [h₁] at hm; linarith
        have hrew : (∑ j, (L (τ x₁ t j) - L x₁)) - c₁ * (∑ j, (B (τ x₁ t j) - B x₁)) =
            ∑ j, ((L (τ x₁ t j) - L x₁) - c₁ * (B (τ x₁ t j) - B x₁)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [← hrew, (hLB_ident hx₁_pair t ht).1, (hLB_ident hx₁_pair t ht).2] at htot; linarith
      have hsum_upper : ∀ t ∈ D, ∑ j, (g (τ x₂ t j) - g x₂) ≤ c₂ * K t := by
        intro t ht
        have htot : ∑ j, (g (τ x₂ t j) - g x₂) ≤
            ∑ j, ((L (τ x₂ t j) - L x₂) - c₂ * (B (τ x₂ t j) - B x₂)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hm : h₂ (τ x₂ t j) ≤ h₂ x₂ := hx₂_max (hτ_mem x₂ hx₂_pair t ht j)
            dsimp only [h₂] at hm; linarith
        have hrew : (∑ j, (L (τ x₂ t j) - L x₂)) - c₂ * (∑ j, (B (τ x₂ t j) - B x₂)) =
            ∑ j, ((L (τ x₂ t j) - L x₂) - c₂ * (B (τ x₂ t j) - B x₂)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [← hrew, (hLB_ident hx₂_pair t ht).1, (hLB_ident hx₂_pair t ht).2] at htot; linarith
      obtain ⟨t_min, ht_min_mem, ht_min⟩ := hD_comp.exists_isMinOn hD_ne hK_cont
      let δ : ℝ := K t_min
      let η : ℝ := Real.exp ((c₁ - c₂) * δ)
      have hη_gt_one : 1 < η :=
        Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hc12) (hK_pos t_min ht_min_mem))
      have hF_cont : ∀ {x : ℝ}, x ∈ ({x₁, x₂} : Set ℝ) →
          ContinuousOn (fun t ↦ Real.exp (∑ j, (g (τ x t j) - g x)) * w t) D := fun hx ↦
        (Real.continuous_exp.comp_continuousOn (continuousOn_sum fun j _ ↦
          (hg_Icc.comp (hτ_cont _ hx j) fun t ht ↦ hτ_mem _ hx t ht j).sub
            continuousOn_const)).mul hw_cont
      have hKc_cont : ∀ c : ℝ, ContinuousOn (fun t ↦ Real.exp (c * K t) * w t) D := fun _ ↦
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hK_cont)).mul hw_cont
      have hD_meas : MeasurableSet D := hD_comp.isClosed.measurableSet
      have hint_K₁_le : ∫ t in D, Real.exp (c₁ * K t) * w t ∂μ ≤
          ∫ t in D, Real.exp (∑ j, (g (τ x₁ t j) - g x₁)) * w t ∂μ :=
        setIntegral_mono_on (integrableOn_of_continuousOn_compact hD_comp (hKc_cont c₁))
          (integrableOn_of_continuousOn_compact hD_comp (hF_cont hx₁_pair)) hD_meas fun t ht ↦
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hsum_lower t ht)) (hw_nonneg t ht)
      have hint_F₂_le : ∫ t in D, Real.exp (∑ j, (g (τ x₂ t j) - g x₂)) * w t ∂μ ≤
          ∫ t in D, Real.exp (c₂ * K t) * w t ∂μ :=
        setIntegral_mono_on (integrableOn_of_continuousOn_compact hD_comp (hF_cont hx₂_pair))
          (integrableOn_of_continuousOn_compact hD_comp (hKc_cont c₂)) hD_meas fun t ht ↦
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hsum_upper t ht)) (hw_nonneg t ht)
      have hη_le : η * ∫ t in D, Real.exp (c₂ * K t) * w t ∂μ ≤
          ∫ t in D, Real.exp (c₁ * K t) * w t ∂μ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          ((integrableOn_of_continuousOn_compact hD_comp (hKc_cont c₂)).const_mul η)
          (integrableOn_of_continuousOn_compact hD_comp (hKc_cont c₁)) hD_meas fun t ht ↦ ?_
        rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (hw_nonneg t ht)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by have hKt : δ ≤ K t := ht_min ht; nlinarith [sub_pos.mpr hc12])
      obtain ⟨t₂, _, ht₂_min⟩ :=
        hD_comp.exists_isMinOn hD_ne (f := fun t ↦ c₂ * K t) (continuousOn_const.mul hK_cont)
      have hI₂_pos : 0 < ∫ t in D, Real.exp (c₂ * K t) * w t ∂μ := by
        refine (mul_pos (Real.exp_pos (c₂ * K t₂)) hw_pos).trans_le ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          ((integrableOn_of_continuousOn_compact hD_comp hw_cont).const_mul _)
          (integrableOn_of_continuousOn_compact hD_comp (hKc_cont c₂)) hD_meas fun t ht ↦ ?_
        have ht₂ : c₂ * K t₂ ≤ c₂ * K t := ht₂_min ht
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht₂) (hw_nonneg t ht)
      have hcomb := hη_le.trans (hint_K₁_le.trans (hint_eq.trans_le hint_F₂_le)); nlinarith
    let mid : ℝ := (p + q) / 2
    have hmid : mid ∈ Ioo p q := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    let c : ℝ := (L mid - g mid) / B mid
    let b : ℝ := (g q - g p - c * (φ₀ q - φ₀ p)) / (q - p)
    let d : ℝ := g p - c * φ₀ p - b * p
    refine ⟨c, b, d, fun y hy ↦ ?_⟩
    rcases eq_or_lt_of_le hy.1 with rfl | hy_gt; · simp [d]
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt; · simp only [d, b]; field_simp [hqp]; ring
    have hy_Ioo : y ∈ Ioo p q := ⟨hy_gt, hy_lt⟩
    have hrat_eq : (L y - g y) / B y = c :=
      le_antisymm (not_lt.mp (hno_lt y hy_Ioo mid hmid)) (not_lt.mp (hno_lt mid hmid y hy_Ioo))
    have hLy : L y - g y = c * B y := (div_eq_iff (harch_pos hp hq hpq hy_Ioo).ne').mp hrat_eq
    simp only [L, B, b, d] at hLy ⊢
    have hlin : g p + (g q - g p) / (q - p) * (y - p) -
        c * (φ₀ p + (φ₀ q - φ₀ p) / (q - p) * (y - p) - φ₀ y) =
        c * φ₀ y + (g q - g p - c * (φ₀ q - φ₀ p)) / (q - p) * y +
          (g p - c * φ₀ p - (g q - g p - c * (φ₀ q - φ₀ p)) / (q - p) * p) := by
      field_simp [hqp]; ring
    linarith
  have hpq₀ : p₀ < q₀ := hpr₀.trans hrq₀
  obtain ⟨c₀, b₀, d₀, hbase⟩ := hlocal hp₀ hq₀ hpq₀
  refine ⟨c₀, b₀, d₀, fun x hx ↦ ?_⟩
  let P : ℝ := min p₀ x; let Q : ℝ := max q₀ x
  have hP_mem : P ∈ I := by rcases min_choice p₀ x with h | h <;> simpa [P, h]
  have hQ_mem : Q ∈ I := by rcases max_choice q₀ x with h | h <;> simpa [Q, h]
  have hP_le : P ≤ p₀ := min_le_left p₀ x; have hQ_ge : q₀ ≤ Q := le_max_left q₀ x
  obtain ⟨c, b, d, hPQ_eq⟩ := hlocal hP_mem hQ_mem ((hP_le.trans_lt hpq₀).trans_le hQ_ge)
  have heq_p₀ := (hPQ_eq p₀ ⟨hP_le, hpq₀.le.trans hQ_ge⟩).symm.trans (hbase p₀ ⟨le_rfl, hpq₀.le⟩)
  have heq_r₀ := (hPQ_eq r₀ ⟨hP_le.trans hpr₀.le, hrq₀.le.trans hQ_ge⟩).symm.trans
    (hbase r₀ ⟨hpr₀.le, hrq₀.le⟩)
  have heq_q₀ := (hPQ_eq q₀ ⟨hP_le.trans hpq₀.le, hQ_ge⟩).symm.trans (hbase q₀ ⟨hpq₀.le, le_rfl⟩)
  have hB_r₀ := harch_pos hp₀ hq₀ hpq₀ ⟨hpr₀, hrq₀⟩
  have hqp₀_ne : q₀ - p₀ ≠ 0 := (sub_pos.mpr hpq₀).ne'
  have hc_eq : c = c₀ := by
    have hcomb : (c - c₀) * (φ₀ p₀ + (φ₀ q₀ - φ₀ p₀) / (q₀ - p₀) * (r₀ - p₀) - φ₀ r₀) = 0 := by
      have h1 : (c - c₀) * φ₀ p₀ + (b - b₀) * p₀ + (d - d₀) = 0 := by linarith
      have h2 : (c - c₀) * φ₀ r₀ + (b - b₀) * r₀ + (d - d₀) = 0 := by linarith
      have h3 : (c - c₀) * φ₀ q₀ + (b - b₀) * q₀ + (d - d₀) = 0 := by linarith
      calc (c - c₀) * (φ₀ p₀ + (φ₀ q₀ - φ₀ p₀) / (q₀ - p₀) * (r₀ - p₀) - φ₀ r₀)
          = ((c - c₀) * φ₀ p₀ + (b - b₀) * p₀ + (d - d₀)) +
            (r₀ - p₀) / (q₀ - p₀) * (((c - c₀) * φ₀ q₀ + (b - b₀) * q₀ + (d - d₀)) -
              ((c - c₀) * φ₀ p₀ + (b - b₀) * p₀ + (d - d₀))) -
            ((c - c₀) * φ₀ r₀ + (b - b₀) * r₀ + (d - d₀)) := by field_simp [hqp₀_ne]; ring
        _ = 0 := by rw [h1, h2, h3]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hB_r₀.ne')
  have hb_eq : b = b₀ := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (b - b₀) * (q₀ - p₀) = 0 by rw [hc_eq] at heq_p₀ heq_q₀; linarith)).resolve_right hqp₀_ne)
  have hd_eq : d = d₀ := by rw [hc_eq, hb_eq] at heq_p₀; linarith
  rw [← hc_eq, ← hb_eq, ← hd_eq]
  exact hPQ_eq x ⟨min_le_right p₀ x, le_max_right q₀ x⟩

private lemma isNormalDensity_of_log_quadratic {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnUniv F f) {c₀ b₀ d₀ : ℝ}
    (hlog : ∀ x : ℝ, Real.log (f x) = c₀ * x ^ 2 + b₀ * x + d₀) : IsNormalDensity f := by
  have hf_pos : ∀ x, 0 < f x := hF.2.1
  have hf_int : Integrable f := hF.integrable
  have hf_one : ∫ x, f x = 1 := hF.integral_eq_one
  have hf_exp : ∀ x, f x = Real.exp (c₀ * x ^ 2 + b₀ * x + d₀) := fun x ↦ by
    rw [← Real.exp_log (hf_pos x), hlog x]
  have hc₀_neg : c₀ < 0 := by
    by_contra hc₀_nonneg; push Not at hc₀_nonneg
    have hbox : ∀ p q : ℝ, p ≤ q → (∀ x ∈ Icc p q, d₀ ≤ c₀ * x ^ 2 + b₀ * x + d₀) →
        (q - p) * Real.exp d₀ ≤ 1 := by
      intro p q hpq hlow
      have hle1 : ∫ x in Icc p q, f x ≤ 1 := (setIntegral_le_integral hf_int
        (ae_of_all _ fun x ↦ (hf_pos x).le)).trans_eq hf_one
      have hconst : (q - p) * Real.exp d₀ = ∫ _ in Icc p q, Real.exp d₀ := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hpq, smul_eq_mul]
      refine hconst.trans_le ((setIntegral_mono_on
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) hf_int.integrableOn measurableSet_Icc
        fun x hx ↦ ?_).trans hle1)
      rw [hf_exp x]; exact Real.exp_le_exp.mpr (hlow x hx)
    let N : ℝ := 2 / Real.exp d₀
    have hN_pos : 0 < N := div_pos zero_lt_two (Real.exp_pos d₀)
    have hN_mul : N * Real.exp d₀ = 2 := by dsimp [N]; field_simp [(Real.exp_pos d₀).ne']
    by_cases hb₀ : 0 ≤ b₀
    · linarith [hbox 0 N hN_pos.le fun x hx ↦ by nlinarith [sq_nonneg x, hx.1]]
    · push Not at hb₀
      linarith [hbox (-N) 0 (by linarith) fun x hx ↦ by nlinarith [sq_nonneg x, hx.2]]
  let v_real : ℝ := -1 / (2 * c₀)
  have hv_pos : 0 < v_real := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  let v : ℝ≥0 := ⟨v_real, hv_pos.le⟩
  have hv_ne : v ≠ 0 := fun h ↦ hv_pos.ne' (congr_arg Subtype.val h)
  let m : ℝ := -b₀ / (2 * c₀)
  let K : ℝ := Real.exp (d₀ - c₀ * m ^ 2) * Real.sqrt (2 * Real.pi * (v : ℝ))
  have hf_K : ∀ x : ℝ, f x = K * ProbabilityTheory.gaussianPDFReal m v x := by
    intro x; rw [hf_exp x, ProbabilityTheory.gaussianPDFReal]
    have hrad_pos : 0 < 2 * Real.pi * (v : ℝ) := by have : 0 < (v : ℝ) := hv_pos; positivity
    have hsqrt_ne : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    have hsq : c₀ * x ^ 2 + b₀ * x + d₀ = -(x - m) ^ 2 / (2 * (v : ℝ)) + (d₀ - c₀ * m ^ 2) := by
      change c₀ * x ^ 2 + b₀ * x + d₀ = -(x - m) ^ 2 / (2 * (-1 / (2 * c₀))) + (d₀ - c₀ * m ^ 2)
      dsimp only [m]; field_simp [hc₀_neg.ne]; ring
    rw [hsq, Real.exp_add]; dsimp only [K]; field_simp [hsqrt_ne]
  have hK_eq_one : K = 1 := by
    have hint_eq : ∫ x, f x = K * ∫ x, ProbabilityTheory.gaussianPDFReal m v x := by
      simp_rw [hf_K]; exact integral_const_mul K _
    rw [hf_one, ProbabilityTheory.integral_gaussianPDFReal_eq_one m hv_ne, mul_one] at hint_eq
    exact hint_eq.symm
  exact ⟨m, v, hv_ne, fun x ↦ by rw [hf_K x, hK_eq_one, one_mul]⟩

private lemma isGammaDensityOnIoi_of_log_logLinear {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) {c₀ b₀ d₀ : ℝ}
    (hlog : ∀ x > 0, Real.log (f x) = -c₀ * Real.log x + b₀ * x + d₀) : IsGammaDensityOnIoi f := by
  have hf_pos : ∀ x > 0, 0 < f x := hF.2.1
  have hf_int : IntegrableOn f (Ioi 0) := hF.integrableOn_Ioi
  have hf_one : ∫ x in Ioi 0, f x = 1 := hF.integral_Ioi_eq_one
  let a : ℝ := 1 - c₀
  let r : ℝ := -b₀
  have hf_form : ∀ x > 0, f x = Real.exp d₀ * x ^ (a - 1) * Real.exp (-r * x) := fun x hx ↦ by
    rw [← Real.exp_log (hf_pos x hx), hlog x hx, Real.rpow_def_of_pos hx,
      show -c₀ * Real.log x + b₀ * x + d₀ = d₀ + Real.log x * (a - 1) + (-r * x) by
        dsimp [a, r]; ring, Real.exp_add, Real.exp_add]
  have ha_pos : 0 < a := by
    let C₀ : ℝ := Real.exp d₀ * Real.exp (-|r|)
    have hC₀_pos : 0 < C₀ := by positivity
    have hrpow_Ioo : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1)) (Ioo 0 1) := by
      refine ((hf_int.mono_set Ioo_subset_Ioi_self).const_mul C₀⁻¹).mono'
        ((continuousOn_id.rpow_const fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦
          Or.inl hx.1.ne').aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
      refine (le_inv_mul_iff₀ hC₀_pos).mpr ?_
      rw [hf_form x hx.1]; dsimp only [C₀]; rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos d₀).le
      rw [mul_comm (Real.exp (-|r|))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx.1.le _)
      nlinarith [neg_abs_le r, le_abs_self r, abs_nonneg r, hx.1, hx.2]
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow_Ioo]
  have hr_pos : 0 < r := by
    by_contra hr_nonpos; push Not at hr_nonpos
    have hrpow_Ioi1 : IntegrableOn (fun x : ℝ ↦ x ^ (a - 1)) (Ioi 1) := by
      refine ((hf_int.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul (Real.exp d₀)⁻¹).mono'
        ((continuousOn_id.rpow_const fun x (hx : x ∈ Ioi (1 : ℝ)) ↦
          Or.inl (by dsimp; linarith [mem_Ioi.mp hx])).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
      refine (le_inv_mul_iff₀ (Real.exp_pos d₀)).mpr ?_
      rw [hf_form x hx0]
      have hexp1 : 1 ≤ Real.exp (-r * x) := Real.one_le_exp (by nlinarith [hr_nonpos, hx0])
      have hprod_pos : 0 < Real.exp d₀ * x ^ (a - 1) :=
        mul_pos (Real.exp_pos d₀) (Real.rpow_pos_of_pos hx0 (a - 1))
      nlinarith
    linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hrpow_Ioi1]
  let b : ℝ := r⁻¹
  have hb_pos : 0 < b := inv_pos.mpr hr_pos
  let K : ℝ := Real.exp d₀ * (Real.Gamma a * b ^ a)
  have hf_K : ∀ x > 0, f x = K * gammaDensity a b x := fun x hx ↦ by
    rw [hf_form x hx, gammaDensity_of_pos hx, show -r * x = -x / b by dsimp [b]; field_simp]
    have hGb_ne : Real.Gamma a * b ^ a ≠ 0 :=
      (mul_pos (Real.Gamma_pos_of_pos ha_pos) (Real.rpow_pos_of_pos hb_pos a)).ne'
    dsimp only [K]; field_simp [hGb_ne]
  have hK_eq_one : K = 1 := by
    have hae : f =ᵐ[volume.restrict (Ioi 0)] fun x ↦ K * gammaDensity a b x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hf_K x hx
    have hint_eq : ∫ x in Ioi 0, f x = K * ∫ x in Ioi 0, gammaDensity a b x := by
      rw [integral_congr_ae hae, integral_const_mul]
    rw [hf_one, integral_gammaDensity_Ioi ha_pos hb_pos, mul_one] at hint_eq
    exact hint_eq.symm
  exact ⟨a, ha_pos, b, hb_pos, fun x hx ↦ by rw [hf_K x hx, hK_eq_one, one_mul]⟩

private lemma isNormalDensity_of_compact_integroFunctionalEq {n : ℕ} (hn : 3 ≤ n)
    {D : Set (Fin (n - 2) → ℝ)} (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    {F : Measure ℝ} {f : ℝ → ℝ} (hF : HasPosContDensityOnUniv F f)
    {T : (Fin (n - 2) → ℝ) → ℝ} (hT_cont : ContinuousOn T D) (hT_nonneg : ∀ t ∈ D, 0 ≤ T t)
    (hT_int_pos : 0 < ∫ t in D, T t)
    {σ : Fin n → (Fin (n - 2) → ℝ) → ℝ} (hσ_cont : ∀ j, ContinuousOn (σ j) D)
    (hσ_sum : ∀ t ∈ D, ∑ j, σ j t = 0) (hσ_sq : ∀ t ∈ D, 0 < ∑ j, (σ j t) ^ 2)
    {c : ℝ} (hc : 0 < c)
    (heq : ∀ x : ℝ, ∀ s : ℝ, 0 ≤ s →
      ∫ t in D, (∏ j, f (x + s * σ j t)) * T t =
        c * (f x) ^ n * ∫ t in D, (∏ j, f (s * σ j t)) * T t) : IsNormalDensity f := by
  have : IsFiniteMeasure ((volume : Measure (Fin (n - 2) → ℝ)).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_comp.measure_lt_top⟩
  have hf_pos : ∀ x, 0 < f x := hF.2.1
  let g : ℝ → ℝ := fun x ↦ Real.log (f x)
  have hg_cont : Continuous g := hF.1.log fun x ↦ (hf_pos x).ne'
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_uniform_bound_on_compact hn hD_comp hσ_cont
  have hnorm_eq : ∀ (x s : ℝ), 0 ≤ s →
      c⁻¹ * ∫ t in D, Real.exp (∑ j, (g (x + s * σ j t) - g x)) * T t =
        ∫ t in D, (∏ j, f (s * σ j t)) * T t := by
    intro x s hs
    have hfx_pos : 0 < (f x) ^ n := pow_pos (hf_pos x) n
    have hpoint : ∀ t : Fin (n - 2) → ℝ,
        Real.exp (∑ j, (g (x + s * σ j t) - g x)) * T t =
          ((f x) ^ n)⁻¹ * ((∏ j, f (x + s * σ j t)) * T t) := fun t ↦ by
      rw [Real.exp_sum]
      have hterm : ∀ j : Fin n,
          Real.exp (g (x + s * σ j t) - g x) = f (x + s * σ j t) / f x := fun _ ↦ by
        rw [Real.exp_sub, Real.exp_log (hf_pos _), Real.exp_log (hf_pos _)]
      simp_rw [hterm, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, inv_pow]; ring
    simp_rw [hpoint]; rw [integral_const_mul, heq x s hs]; field_simp [hc.ne', hfx_pos.ne']
  obtain ⟨c₀, b₀, d₀, hquad⟩ := archRatio_rigidity hD_comp hD_ne hT_cont hT_nonneg hT_int_pos
    convex_univ (p₀ := -1) (r₀ := 0) (q₀ := 1) (mem_univ _) (mem_univ _)
    (by norm_num) (by norm_num) hg_cont.continuousOn (continuous_pow 2).continuousOn
    strictConvexOn_univ_sq (n := n)
    (fun p q x₁ x₂ _ _ _ hx₁ hx₂ ↦ by
      let δx : ℝ := min (min (x₁ - p) (q - x₁)) (min (x₂ - p) (q - x₂))
      have hδx_pos : 0 < δx := by
        refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
      let s : ℝ := δx / (2 * M)
      have hs_pos : 0 < s := div_pos hδx_pos (by positivity)
      have hsM : s * M = δx / 2 := by dsimp [s]; field_simp [hM_pos.ne']
      refine ⟨fun x t j ↦ x + s * σ j t, fun t ↦ s ^ 2 * ∑ j, (σ j t) ^ 2,
        fun _ _ j ↦ continuousOn_const.add (continuousOn_const.mul (hσ_cont j)),
        fun x hx t ht j ↦ ?_, fun _ _ t ht ↦ ?_,
        continuousOn_const.mul (continuousOn_sum fun j _ ↦ (hσ_cont j).pow 2),
        fun t ht ↦ mul_pos (sq_pos_of_pos hs_pos) (hσ_sq t ht), fun x _ t ht ↦ ?_, ?_⟩
      · have habs : |s * σ j t| ≤ δx / 2 := by
          rw [abs_mul, abs_of_pos hs_pos, ← hsM]
          exact mul_le_mul_of_nonneg_left (hM_bound j t ht) hs_pos.le
        have hxb : δx ≤ x - p ∧ δx ≤ q - x := by
          rcases Set.mem_insert_iff.mp hx with rfl | hx₂_eq
          · exact ⟨(min_le_left _ _).trans (min_le_left _ _),
              (min_le_left _ _).trans (min_le_right _ _)⟩
          · rw [Set.mem_singleton_iff.mp hx₂_eq]
            exact ⟨(min_le_right _ _).trans (min_le_left _ _),
              (min_le_right _ _).trans (min_le_right _ _)⟩
        rcases abs_le.mp habs with ⟨hl, hu⟩; exact ⟨by linarith, by linarith⟩
      · simp_rw [add_sub_cancel_left, ← Finset.mul_sum, hσ_sum t ht, mul_zero]
      · have hexp : ∀ j : Fin n,
            (x + s * σ j t) ^ 2 - x ^ 2 = 2 * x * s * σ j t + s ^ 2 * (σ j t) ^ 2 :=
          fun _ ↦ by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hσ_sum t ht, mul_zero, zero_add]
      · exact mul_left_cancel₀ (inv_ne_zero hc.ne')
          ((hnorm_eq x₁ s hs_pos.le).trans (hnorm_eq x₂ s hs_pos.le).symm))
  exact isNormalDensity_of_log_quadratic hF fun x ↦ hquad x (mem_univ x)

private lemma isGammaDensityOnIoi_of_compact_mulIntegroFunctionalEq
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [T2Space E]
    {n : ℕ} (hn : 3 ≤ n) {D : Set E} (hD_comp : IsCompact D) (hD_ne : D.Nonempty)
    {F : Measure ℝ} {f : ℝ → ℝ} (hF : HasPosContDensityOnIoi F f)
    {G : Measure E} [IsProbabilityMeasure G] (hG_supp : G Dᶜ = 0)
    {σ : Fin n → E → ℝ} (hσ_cont : ∀ j, ContinuousOn (σ j) D)
    (hσ_sum : ∀ t ∈ D, ∑ j, σ j t = 0) (hσ_sq : ∀ t ∈ D, 0 < ∑ j, (σ j t) ^ 2)
    {cTilde s₀ : ℝ} (hc : 0 < cTilde) (hs₀ : 0 < s₀)
    (heq : ∀ x > 0, ∀ s ∈ Ico 0 s₀,
      ∫ t in D, (∏ j, f (x * (s * σ j t + 1))) ∂G =
        cTilde * (f x) ^ n * ∫ t in D, (∏ j, f (s * σ j t + 1)) ∂G) :
    IsGammaDensityOnIoi f := by
  have hf_pos : ∀ x > 0, 0 < f x := hF.2.1
  let g : ℝ → ℝ := fun x ↦ Real.log (f x)
  have hg_cont : ContinuousOn g (Ioi 0) := hF.1.log fun x hx ↦ (hf_pos x hx).ne'
  have hD_meas : MeasurableSet D := hD_comp.isClosed.measurableSet
  have hGD_one : G D = 1 := by
    have huniv := (measure_add_measure_compl hD_meas).trans
      (IsProbabilityMeasure.measure_univ (μ := G))
    rwa [hG_supp, add_zero] at huniv
  have hw_pos : 0 < ∫ _ in D, (1 : ℝ) ∂G := by
    rw [setIntegral_const, Measure.real, hGD_one, ENNReal.toReal_one, one_smul]; exact zero_lt_one
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_uniform_bound_on_compact hn hD_comp hσ_cont
  have hnorm_eq : ∀ {x s : ℝ}, 0 < x → s ∈ Ico 0 s₀ → s * M ≤ 1 / 2 →
      cTilde⁻¹ * ∫ t in D, Real.exp (∑ j, (g (x * (s * σ j t + 1)) - g x)) * (1 : ℝ) ∂G =
        ∫ t in D, (∏ j, f (s * σ j t + 1)) ∂G := by
    intro x s hx hs hsM
    have hfx_pos : 0 < (f x) ^ n := pow_pos (hf_pos x hx) n
    have hae : (fun t ↦ Real.exp (∑ j, (g (x * (s * σ j t + 1)) - g x)) * (1 : ℝ)) =ᵐ[G.restrict D]
        fun t ↦ ((f x) ^ n)⁻¹ * (∏ j, f (x * (s * σ j t + 1))) := by
      filter_upwards [ae_restrict_mem hD_meas] with t ht
      rw [mul_one, Real.exp_sum]
      have hterm : ∀ j : Fin n,
          Real.exp (g (x * (s * σ j t + 1)) - g x) = f (x * (s * σ j t + 1)) / f x := fun j ↦ by
        have habs : |s * σ j t| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_mul_of_nonneg_left (hM_bound j t ht) hs.1).trans hsM
        rw [Real.exp_sub, Real.exp_log (hf_pos _ (mul_pos hx (by linarith [(abs_le.mp habs).1]))),
          Real.exp_log (hf_pos x hx)]
      simp_rw [hterm, div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, inv_pow, mul_comm]
    rw [integral_congr_ae hae, integral_const_mul, heq x hx s hs]
    field_simp [hc.ne', hfx_pos.ne']
  obtain ⟨c₀, b₀, d₀, hloglin⟩ := archRatio_rigidity hD_comp hD_ne continuousOn_const
    (fun _ _ ↦ zero_le_one) hw_pos (convex_Ioi 0) (p₀ := 1) (r₀ := 2) (q₀ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hg_cont
    (Real.continuousOn_log.mono (fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ (mem_Ioi.mp hx).ne')).neg
    strictConcaveOn_log_Ioi.neg (n := n)
    (fun p q x₁ x₂ hp _ _ hx₁ hx₂ ↦ by
      have hx₁_pos : 0 < x₁ := hp.trans hx₁.1
      have hx₂_pos : 0 < x₂ := hp.trans hx₂.1
      let δx : ℝ := min (min (x₁ - p) (q - x₁)) (min (x₂ - p) (q - x₂))
      have hδx_pos : 0 < δx := by
        refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
      let Xmax : ℝ := max x₁ x₂
      have hXmax_pos : 0 < Xmax := hx₁_pos.trans_le (le_max_left x₁ x₂)
      let s : ℝ := min (min (s₀ / 2) (1 / (2 * M))) (δx / (2 * Xmax * M))
      have hs_pos : 0 < s := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have hs_lt_s₀ : s < s₀ :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
      have hsM_half : s * M ≤ 1 / 2 := by
        have hs_le : s ≤ 1 / (2 * M) := (min_le_left _ _).trans (min_le_right _ _)
        calc s * M ≤ 1 / (2 * M) * M := mul_le_mul_of_nonneg_right hs_le hM_pos.le
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      have hs_δ : Xmax * (s * M) ≤ δx / 2 := by
        have hs_le : s ≤ δx / (2 * Xmax * M) := min_le_right _ _
        calc Xmax * (s * M) = s * (Xmax * M) := by ring
          _ ≤ δx / (2 * Xmax * M) * (Xmax * M) := mul_le_mul_of_nonneg_right hs_le (by positivity)
          _ = δx / 2 := by field_simp [hXmax_pos.ne', hM_pos.ne']
      have hfac_pos : ∀ t ∈ D, ∀ j : Fin n, 0 < s * σ j t + 1 := fun t ht j ↦ by
        have habs : |s * σ j t| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hs_pos]
          exact (mul_le_mul_of_nonneg_left (hM_bound j t ht) hs_pos.le).trans hsM_half
        linarith [(abs_le.mp habs).1]
      have hx_info : ∀ {x : ℝ}, x ∈ ({x₁, x₂} : Set ℝ) →
          0 < x ∧ x ≤ Xmax ∧ δx ≤ x - p ∧ δx ≤ q - x := fun hx ↦ by
        rcases Set.mem_insert_iff.mp hx with rfl | hx₂_eq
        · exact ⟨hx₁_pos, le_max_left _ _, (min_le_left _ _).trans (min_le_left _ _),
            (min_le_left _ _).trans (min_le_right _ _)⟩
        · rw [Set.mem_singleton_iff.mp hx₂_eq]
          exact ⟨hx₂_pos, le_max_right _ _, (min_le_right _ _).trans (min_le_left _ _),
            (min_le_right _ _).trans (min_le_right _ _)⟩
      refine ⟨fun x t j ↦ x * (s * σ j t + 1), fun t ↦ -∑ j, Real.log (s * σ j t + 1),
        fun _ _ j ↦ continuousOn_const.mul
          ((continuousOn_const.mul (hσ_cont j)).add continuousOn_const),
        fun x hx t ht j ↦ ?_, fun x _ t ht ↦ ?_,
        (continuousOn_sum fun j _ ↦ ((continuousOn_const.mul (hσ_cont j)).add
          continuousOn_const).log fun t ht ↦ (hfac_pos t ht j).ne').neg,
        fun t ht ↦ ?_, fun x hx t ht ↦ ?_, ?_⟩
      · obtain ⟨hx_pos, hx_le, h1, h2⟩ := hx_info hx
        have hdiff : |x * (s * σ j t + 1) - x| ≤ δx / 2 := by
          rw [show x * (s * σ j t + 1) - x = x * (s * σ j t) by ring,
            abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_pos hs_pos]
          exact (mul_le_mul hx_le (mul_le_mul_of_nonneg_left (hM_bound j t ht) hs_pos.le)
            (by positivity) hXmax_pos.le).trans hs_δ
        rcases abs_le.mp hdiff with ⟨hl, hu⟩; exact ⟨by linarith, by linarith⟩
      · have : ∀ j : Fin n, x * (s * σ j t + 1) - x = (x * s) * σ j t := fun _ ↦ by ring
        simp_rw [this, ← Finset.mul_sum, hσ_sum t ht, mul_zero]
      · have hex_ne : ∃ j₀ ∈ Finset.univ, σ j₀ t ≠ 0 := by
          by_contra hall; push Not at hall
          exact (hσ_sq t ht).ne'
            (Finset.sum_eq_zero fun j hj ↦ by rw [hall j hj, sq, mul_zero])
        obtain ⟨j₀, hj₀_mem, hj₀_ne⟩ := hex_ne
        have hsum_lt : ∑ j : Fin n, Real.log (s * σ j t + 1) < ∑ j : Fin n, s * σ j t := by
          refine Finset.sum_lt_sum
            (fun j _ ↦ (Real.log_le_sub_one_of_pos (hfac_pos t ht j)).trans_eq (by ring))
            ⟨j₀, hj₀_mem, (Real.log_lt_sub_one_of_pos (hfac_pos t ht j₀) fun h1 ↦
              mul_ne_zero hs_pos.ne' hj₀_ne (by linarith)).trans_eq (by ring)⟩
        rw [← Finset.mul_sum, hσ_sum t ht, mul_zero] at hsum_lt; linarith
      · have hx_pos := (hx_info hx).1
        have : ∀ j : Fin n,
            -Real.log (x * (s * σ j t + 1)) - -Real.log x = -Real.log (s * σ j t + 1) := fun j ↦ by
          rw [Real.log_mul hx_pos.ne' (hfac_pos t ht j).ne']; ring
        dsimp only [Pi.neg_apply]; simp_rw [this]; rw [Finset.sum_neg_distrib]
      · exact mul_left_cancel₀ (inv_ne_zero hc.ne')
          ((hnorm_eq hx₁_pos ⟨hs_pos.le, hs_lt_s₀⟩ hsM_half).trans
            (hnorm_eq hx₂_pos ⟨hs_pos.le, hs_lt_s₀⟩ hsM_half).symm))
  exact isGammaDensityOnIoi_of_log_logLinear hF (c₀ := c₀) (b₀ := b₀) (d₀ := d₀) fun x hx ↦ by
    simpa [mul_neg, neg_mul] using hloglin x hx

/-! ### Anosov's Theorem and Its Normal and Gamma Ramifications -/

/-- Anosov's normal characterization theorem: if a positive continuous probability density `f` on
`ℝ` satisfies the additive integro-functional equation over `anosovTorus n` (`n ≥ 3`), then `f` is
a non-degenerate Gaussian density. -/
theorem anosov_theorem {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnUniv F f)
    {T : (Fin (n - 2) → ℝ) → ℝ} (hT_cont : ContinuousOn T (anosovTorus n))
    (hT_nonneg : ∀ φ ∈ anosovTorus n, 0 ≤ T φ)
    (hT_int_pos : 0 < ∫ φ in anosovTorus n, T φ)
    {σ : Fin n → (Fin (n - 2) → ℝ) → ℝ}
    (hσ_cont : ∀ j, ContinuousOn (σ j) (anosovTorus n))
    (hσ_sum : ∀ φ ∈ anosovTorus n, ∑ j, σ j φ = 0)
    (hσ_sq : ∀ φ ∈ anosovTorus n, 0 < ∑ j, (σ j φ) ^ 2)
    {c : ℝ} (hc : 0 < c)
    (heq : ∀ x : ℝ, ∀ s : ℝ, 0 ≤ s →
      ∫ φ in anosovTorus n, (∏ j, f (x + s * σ j φ)) * T φ =
        c * (f x) ^ n * ∫ φ in anosovTorus n, (∏ j, f (s * σ j φ)) * T φ) :
    IsNormalDensity f :=
  isNormalDensity_of_compact_integroFunctionalEq hn (isCompact_anosovTorus n)
    (nonempty_anosovTorus n) hF hT_cont hT_nonneg hT_int_pos hσ_cont hσ_sum hσ_sq hc heq

/-- Studentized-domain normal ramification of Anosov's theorem: replacing `anosovTorus n` by the
compact Studentized domain `studentizedDomain n` (`n ≥ 3`) preserves the conclusion that `f` is a
non-degenerate Gaussian density. -/
theorem theorem_A {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnUniv F f)
    {T : (Fin (n - 2) → ℝ) → ℝ} (hT_cont : ContinuousOn T (studentizedDomain n))
    (hT_nonneg : ∀ t ∈ studentizedDomain n, 0 ≤ T t)
    (hT_int_pos : 0 < ∫ t in studentizedDomain n, T t)
    {σ : Fin n → (Fin (n - 2) → ℝ) → ℝ}
    (hσ_cont : ∀ j, ContinuousOn (σ j) (studentizedDomain n))
    (hσ_sum : ∀ t ∈ studentizedDomain n, ∑ j, σ j t = 0)
    (hσ_sq : ∀ t ∈ studentizedDomain n, 0 < ∑ j, (σ j t) ^ 2)
    {c : ℝ} (hc : 0 < c)
    (heq : ∀ x : ℝ, ∀ s : ℝ, 0 ≤ s →
      ∫ t in studentizedDomain n, (∏ j, f (x + s * σ j t)) * T t =
        c * (f x) ^ n * ∫ t in studentizedDomain n, (∏ j, f (s * σ j t)) * T t) :
    IsNormalDensity f :=
  isNormalDensity_of_compact_integroFunctionalEq hn (isCompact_studentizedDomain n)
    (nonempty_studentizedDomain n) hF hT_cont hT_nonneg hT_int_pos hσ_cont hσ_sum hσ_sq hc heq

/-- Multiplicative Gamma ramification of Anosov's theorem over `studentizedDomain n` (`n ≥ 3`):
if a positive continuous probability density `f` on `(0, ∞)` satisfies the multiplicative
integro-functional equation for `x > 0` and `s ∈ [0, s₀)` against a probability measure `G`
supported on `studentizedDomain n`, then `f` is a Gamma density on `(0, ∞)`. -/
theorem theorem_B {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f)
    {G : Measure (Fin (n - 2) → ℝ)} [IsProbabilityMeasure G]
    (hG_supp : G (studentizedDomain n)ᶜ = 0)
    {σ : Fin n → (Fin (n - 2) → ℝ) → ℝ}
    (hσ_cont : ∀ j, ContinuousOn (σ j) (studentizedDomain n))
    (hσ_sum : ∀ t ∈ studentizedDomain n, ∑ j, σ j t = 0)
    (hσ_sq : ∀ t ∈ studentizedDomain n, 0 < ∑ j, (σ j t) ^ 2)
    {cTilde s₀ : ℝ} (hc : 0 < cTilde) (hs₀ : 0 < s₀)
    (heq : ∀ x > 0, ∀ s ∈ Ico 0 s₀,
      ∫ t in studentizedDomain n, (∏ j, f (x * (s * σ j t + 1))) ∂G =
        cTilde * (f x) ^ n * ∫ t in studentizedDomain n, (∏ j, f (s * σ j t + 1)) ∂G) :
    IsGammaDensityOnIoi f :=
  isGammaDensityOnIoi_of_compact_mulIntegroFunctionalEq hn (isCompact_studentizedDomain n)
    (nonempty_studentizedDomain n) hF hG_supp hσ_cont hσ_sum hσ_sq hc hs₀ heq

/-- Subtype formulation of the multiplicative Gamma ramification for a probability measure `G`
defined directly on the subtype `studentizedDomain n`. -/
theorem theorem_B_subtype {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f)
    {G : Measure (studentizedDomain n)} [IsProbabilityMeasure G]
    {σ : Fin n → studentizedDomain n → ℝ}
    (hσ_cont : ∀ j, Continuous (σ j))
    (hσ_sum : ∀ t : studentizedDomain n, ∑ j, σ j t = 0)
    (hσ_sq : ∀ t : studentizedDomain n, 0 < ∑ j, (σ j t) ^ 2)
    {cTilde s₀ : ℝ} (hc : 0 < cTilde) (hs₀ : 0 < s₀)
    (heq : ∀ x > 0, ∀ s ∈ Ico 0 s₀,
      ∫ t, (∏ j, f (x * (s * σ j t + 1))) ∂G =
        cTilde * (f x) ^ n * ∫ t, (∏ j, f (s * σ j t + 1)) ∂G) :
    IsGammaDensityOnIoi f := by
  have : CompactSpace (studentizedDomain n) :=
    isCompact_iff_compactSpace.mp (isCompact_studentizedDomain n)
  have hne : (univ : Set (studentizedDomain n)).Nonempty :=
    let ⟨t₀, ht₀⟩ := nonempty_studentizedDomain n; ⟨⟨t₀, ht₀⟩, mem_univ _⟩
  refine isGammaDensityOnIoi_of_compact_mulIntegroFunctionalEq (G := G) hn isCompact_univ hne hF
    (by simp) (fun j ↦ (hσ_cont j).continuousOn) (fun t _ ↦ hσ_sum t) (fun t _ ↦ hσ_sq t)
    hc hs₀ fun x hx s hs ↦ ?_
  simpa only [Measure.restrict_univ] using heq x hx s hs

/-! ### Twice-Differentiable ODE Specialization and Converse -/

private lemma hasDerivAt_fun_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun u ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_log_and_deriv_log {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_smooth : ContDiffOn ℝ 2 f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u ↦ Real.log (f u)) (deriv f x / f x) x ∧
      HasDerivAt (deriv (fun u ↦ Real.log (f u)))
        ((deriv (deriv f) x * f x - (deriv f x) ^ 2) / (f x) ^ 2) x ∧
      ContDiffAt ℝ 1 (deriv (fun u ↦ Real.log (f u))) x ∧
      ContDiffAt ℝ 0 (deriv (deriv (fun u ↦ Real.log (f u)))) x := by
  have hmem : ∀ {y : ℝ}, 0 < y → Ioi (0 : ℝ) ∈ 𝓝 y := fun hy ↦ isOpen_Ioi.mem_nhds hy
  have hf_cd : ∀ {y : ℝ}, 0 < y → ContDiffAt ℝ 2 f y := fun hy ↦ hf_smooth.contDiffAt (hmem hy)
  have hlog_deriv : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (fun u ↦ Real.log (f u)) (deriv f y / f y) y := fun {y} hy ↦
    ((hf_cd hy).differentiableAt (by norm_num)).hasDerivAt.log (hf_pos y hy).ne'
  have hderiv_eq : deriv (fun u ↦ Real.log (f u)) =ᶠ[𝓝 x] fun u ↦ deriv f u / f u := by
    filter_upwards [hmem hx] with y hy using (hlog_deriv hy).deriv
  have hdf_diff : DifferentiableAt ℝ (deriv f) x :=
    ((hf_cd hx).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf_diff : DifferentiableAt ℝ f x := (hf_cd hx).differentiableAt (by norm_num)
  have hquot : HasDerivAt (fun u ↦ deriv f u / f u)
      ((deriv (deriv f) x * f x - (deriv f x) ^ 2) / (f x) ^ 2) x := by
    simpa only [sq] using hdf_diff.hasDerivAt.fun_div hf_diff.hasDerivAt (hf_pos x hx).ne'
  have hlog_cd1 : ContDiffAt ℝ 1 (deriv (fun u ↦ Real.log (f u))) x :=
    ((hf_cd hx).log (hf_pos x hx).ne').derivWithin (m := 1) (by norm_num)
  exact ⟨hlog_deriv hx, hquot.congr_of_eventuallyEq hderiv_eq, hlog_cd1,
    hlog_cd1.derivWithin (m := 0) (by norm_num)⟩

private lemma hasDerivAt_setIntegral_of_joint_continuousOn {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [T2Space E] {D : Set E} (hD_comp : IsCompact D)
    {μ : Measure E} [IsFiniteMeasure (μ.restrict D)] {R s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-R) R)
    {H H' : ℝ → E → ℝ} (hH_cont : ContinuousOn (fun p : ℝ × E ↦ H p.1 p.2) (Icc (-R) R ×ˢ D))
    (hH'_cont : ContinuousOn (fun p : ℝ × E ↦ H' p.1 p.2) (Icc (-R) R ×ˢ D))
    (hderiv : ∀ t ∈ D, ∀ s ∈ Icc (-R) R, HasDerivAt (fun u ↦ H u t) (H' s t) s) :
    HasDerivAt (fun u ↦ ∫ t in D, H u t ∂μ) (∫ t in D, H' s₀ t ∂μ) s₀ := by
  have hD_meas : MeasurableSet D := hD_comp.isClosed.measurableSet
  have hnhds : Icc (-R) R ∈ 𝓝 s₀ := Icc_mem_nhds hs₀.1 hs₀.2
  have hs₀_mem : s₀ ∈ Icc (-R) R := ⟨hs₀.1.le, hs₀.2.le⟩
  obtain ⟨B, hB⟩ :=
    ((isCompact_Icc.prod hD_comp).image_of_continuousOn hH'_cont).isBounded.exists_norm_le
  have hslice : ∀ {Q : ℝ × E → ℝ}, ContinuousOn Q (Icc (-R) R ×ˢ D) →
      ∀ s ∈ Icc (-R) R, ContinuousOn (fun t ↦ Q (s, t)) D := fun hQ s hs ↦
    hQ.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hs, ht⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (Filter.eventually_of_mem hnhds fun u hu ↦ (hslice hH_cont u hu).aestronglyMeasurable hD_meas)
    (integrableOn_of_continuousOn_compact hD_comp (hslice hH_cont s₀ hs₀_mem))
    ((hslice hH'_cont s₀ hs₀_mem).aestronglyMeasurable hD_meas)
    (by filter_upwards [ae_restrict_mem hD_meas] with t ht u hu
        exact hB _ (mem_image_of_mem (fun p : ℝ × E ↦ H' p.1 p.2) (mk_mem_prod hu ht)))
    (integrable_const B)
    (by filter_upwards [ae_restrict_mem hD_meas] with t ht u hu using hderiv t ht u hu)).2

/-- Under twice-continuous differentiability of `f` on `(0, ∞)`, differentiating the multiplicative
integro-functional equation twice with respect to `s` at `s = 0` eliminates `σ` and `G` and yields
the second-order ODE `(f''(x) f(x) - (f'(x))^2) x^2 = c' f(x)^2` for all `x > 0`. -/
theorem remark3_ode_of_contDiffOn {n : ℕ} (hn : 3 ≤ n) {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) (hf_smooth : ContDiffOn ℝ 2 f (Ioi 0))
    {G : Measure (Fin (n - 2) → ℝ)} [IsProbabilityMeasure G]
    (hG_supp : G (studentizedDomain n)ᶜ = 0)
    {σ : Fin n → (Fin (n - 2) → ℝ) → ℝ}
    (hσ_cont : ∀ j, ContinuousOn (σ j) (studentizedDomain n))
    (hσ_sum : ∀ t ∈ studentizedDomain n, ∑ j, σ j t = 0)
    (hσ_sq : ∀ t ∈ studentizedDomain n, 0 < ∑ j, (σ j t) ^ 2)
    {cTilde s₀ : ℝ} (hc : 0 < cTilde) (hs₀ : 0 < s₀)
    (heq : ∀ x > 0, ∀ s ∈ Ico 0 s₀,
      ∫ t in studentizedDomain n, (∏ j, f (x * (s * σ j t + 1))) ∂G =
        cTilde * (f x) ^ n * ∫ t in studentizedDomain n, (∏ j, f (s * σ j t + 1)) ∂G) :
    ∃ c' : ℝ, ∀ x > 0,
      (deriv (deriv f) x * f x - (deriv f x) ^ 2) * x ^ 2 = c' * (f x) ^ 2 := by
  let D : Set (Fin (n - 2) → ℝ) := studentizedDomain n
  have hD_comp : IsCompact D := isCompact_studentizedDomain n
  have hD_ne : D.Nonempty := nonempty_studentizedDomain n
  have hD_meas : MeasurableSet D := measurableSet_studentizedDomain n
  have hf_pos : ∀ x > 0, 0 < f x := hF.2.1
  let g : ℝ → ℝ := fun u ↦ Real.log (f u)
  have hg_cont : ContinuousOn g (Ioi 0) := hF.1.log fun x hx ↦ (hf_pos x hx).ne'
  have hg'_cont : ContinuousOn (deriv g) (Ioi 0) := fun _ hx ↦
    ((hasDerivAt_log_and_deriv_log hf_pos hf_smooth hx).2.2.1.continuousAt).continuousWithinAt
  have hg''_cont : ContinuousOn (deriv (deriv g)) (Ioi 0) := fun _ hx ↦
    ((hasDerivAt_log_and_deriv_log hf_pos hf_smooth hx).2.2.2.continuousAt).continuousWithinAt
  have hGD_one : G D = 1 := by
    have huniv := (measure_add_measure_compl hD_meas).trans
      (IsProbabilityMeasure.measure_univ (μ := G))
    rwa [hG_supp, add_zero] at huniv
  have hf1_eq_inv : (f 1) ^ n = cTilde⁻¹ := by
    have h0 := heq 1 zero_lt_one 0 ⟨le_rfl, hs₀⟩
    simp only [zero_mul, zero_add, mul_one, Finset.prod_const, Finset.card_fin] at h0
    rw [setIntegral_const, Measure.real, hGD_one, ENNReal.toReal_one, one_smul] at h0
    exact eq_inv_of_mul_eq_one_right
      (mul_right_cancel₀ (pow_pos (hf_pos 1 zero_lt_one) n).ne' (by linarith))
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_uniform_bound_on_compact hn hD_comp hσ_cont
  let r₀ : ℝ := 1 / (4 * M)
  have hr₀_pos : 0 < r₀ := by positivity
  let Iσ : ℝ := ∫ t in D, (∑ j, (σ j t) ^ 2) ∂G
  have hIσ_pos : 0 < Iσ := by
    have hsq_cont : ContinuousOn (fun t ↦ ∑ j, (σ j t) ^ 2) D :=
      continuousOn_sum fun j _ ↦ (hσ_cont j).pow 2
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hD_comp.exists_isMinOn hD_ne hsq_cont
    have h1_pos : 0 < (∑ j, (σ j t₀) ^ 2) * ∫ _ in D, (1 : ℝ) ∂G := by
      rw [setIntegral_const, Measure.real, hGD_one, ENNReal.toReal_one, one_smul, mul_one]
      exact hσ_sq t₀ ht₀_mem
    refine h1_pos.trans_le ?_; rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_const (hs := (measure_lt_top G D).ne))
      (integrableOn_of_continuousOn_compact hD_comp hsq_cont) hD_meas fun t ht ↦ ?_
    have ht_le : ∑ j, (σ j t₀) ^ 2 ≤ ∑ j, (σ j t) ^ 2 := ht₀_min ht; linarith
  let S : ℝ → ℝ → (Fin (n - 2) → ℝ) → ℝ := fun x s t ↦ ∑ j, g (x * (s * σ j t + 1))
  let S₁ : ℝ → ℝ → (Fin (n - 2) → ℝ) → ℝ :=
    fun x s t ↦ ∑ j, deriv g (x * (s * σ j t + 1)) * (x * σ j t)
  let S₂ : ℝ → ℝ → (Fin (n - 2) → ℝ) → ℝ :=
    fun x s t ↦ ∑ j, deriv (deriv g) (x * (s * σ j t + 1)) * (x * σ j t) ^ 2
  let P : ℝ → ℝ → (Fin (n - 2) → ℝ) → ℝ := fun x s t ↦ Real.exp (S x s t)
  let P₁ : ℝ → ℝ → (Fin (n - 2) → ℝ) → ℝ := fun x s t ↦ Real.exp (S x s t) * S₁ x s t
  let P₂ : ℝ → ℝ → (Fin (n - 2) → ℝ) → ℝ :=
    fun x s t ↦ Real.exp (S x s t) * (S₁ x s t ^ 2 + S₂ x s t)
  have hsecond_deriv : ∀ {x : ℝ}, 0 < x →
      (∀ s ∈ Icc (-r₀) r₀,
        HasDerivAt (fun u ↦ ∫ t in D, P x u t ∂G) (∫ t in D, P₁ x s t ∂G) s) ∧
      HasDerivAt (fun s ↦ ∫ t in D, P₁ x s t ∂G)
        ((f x) ^ n * deriv (deriv g) x * x ^ 2 * Iσ) 0 := by
    intro x hx
    let J₂ : Set ℝ := Icc (-(2 * r₀)) (2 * r₀)
    have hpos_arg : ∀ p ∈ J₂ ×ˢ D, ∀ j : Fin n, 0 < x * (p.1 * σ j p.2 + 1) := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩ j
      have habs : |s * σ j t| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |s| * |σ j t| ≤ (2 * r₀) * M :=
            mul_le_mul (abs_le.mpr hs) (hM_bound j t ht) (abs_nonneg _) (by positivity)
          _ = 1 / 2 := by dsimp [r₀]; field_simp [hM_pos.ne']; norm_num
      exact mul_pos hx (by linarith [(abs_le.mp habs).1])
    have hσ_snd : ∀ j : Fin n,
        ContinuousOn (fun p : ℝ × (Fin (n - 2) → ℝ) ↦ σ j p.2) (J₂ ×ˢ D) :=
      fun j ↦ (hσ_cont j).comp continuousOn_snd fun _ (hp : _ ∈ J₂ ×ˢ D) ↦ hp.2
    have hu_cont : ∀ j : Fin n,
        ContinuousOn (fun p : ℝ × (Fin (n - 2) → ℝ) ↦ x * (p.1 * σ j p.2 + 1)) (J₂ ×ˢ D) :=
      fun j ↦ continuousOn_const.mul ((continuousOn_fst.mul (hσ_snd j)).add continuousOn_const)
    have hP_joint : ContinuousOn (fun p : ℝ × (Fin (n - 2) → ℝ) ↦ P x p.1 p.2) (J₂ ×ˢ D) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_sum fun j _ ↦ hg_cont.comp (hu_cont j) fun p hp ↦ hpos_arg p hp j)
    have hS₁_joint : ContinuousOn (fun p : ℝ × (Fin (n - 2) → ℝ) ↦ S₁ x p.1 p.2) (J₂ ×ˢ D) :=
      continuousOn_sum fun j _ ↦ (hg'_cont.comp (hu_cont j) fun p hp ↦ hpos_arg p hp j).mul
        (continuousOn_const.mul (hσ_snd j))
    have hS₂_joint : ContinuousOn (fun p : ℝ × (Fin (n - 2) → ℝ) ↦ S₂ x p.1 p.2) (J₂ ×ˢ D) :=
      continuousOn_sum fun j _ ↦ (hg''_cont.comp (hu_cont j) fun p hp ↦ hpos_arg p hp j).mul
        ((continuousOn_const.mul (hσ_snd j)).pow 2)
    have hP₁_joint : ContinuousOn (fun p : ℝ × (Fin (n - 2) → ℝ) ↦ P₁ x p.1 p.2) (J₂ ×ˢ D) :=
      hP_joint.mul hS₁_joint
    have hP₂_joint : ContinuousOn (fun p : ℝ × (Fin (n - 2) → ℝ) ↦ P₂ x p.1 p.2) (J₂ ×ˢ D) :=
      hP_joint.mul ((hS₁_joint.pow 2).add hS₂_joint)
    have hpt_deriv : ∀ t ∈ D, ∀ s ∈ J₂, HasDerivAt (fun u ↦ P x u t) (P₁ x s t) s ∧
        HasDerivAt (fun u ↦ P₁ x u t) (P₂ x s t) s := by
      intro t ht s hs
      have hu_d : ∀ j : Fin n, HasDerivAt (fun u ↦ x * (u * σ j t + 1)) (x * σ j t) s := fun j ↦ by
        simpa only [one_mul, add_zero] using
          (((hasDerivAt_id' s).mul_const (σ j t)).add_const (1 : ℝ)).const_mul x
      have hS_d : HasDerivAt (fun u ↦ S x u t) (S₁ x s t) s := hasDerivAt_fun_sum fun j _ ↦ by
        have hd1 := (hasDerivAt_log_and_deriv_log hf_pos hf_smooth (hpos_arg (s, t) ⟨hs, ht⟩ j)).1
        rw [← hd1.deriv] at hd1; exact hd1.comp s (hu_d j)
      have hS₁_d : HasDerivAt (fun u ↦ S₁ x u t) (S₂ x s t) s := hasDerivAt_fun_sum fun j _ ↦ by
        have hd2 :=
          (hasDerivAt_log_and_deriv_log hf_pos hf_smooth (hpos_arg (s, t) ⟨hs, ht⟩ j)).2.1
        rw [← hd2.deriv] at hd2
        exact ((hd2.comp s (hu_d j)).smul_const (x * σ j t)).congr_deriv
          (by simp only [smul_eq_mul]; ring)
      exact ⟨hS_d.exp, (hS_d.exp.mul hS₁_d).congr_deriv (by dsimp only [P₁, P₂]; ring)⟩
    have hfirst : ∀ s ∈ Icc (-r₀) r₀,
        HasDerivAt (fun u ↦ ∫ t in D, P x u t ∂G) (∫ t in D, P₁ x s t ∂G) s := fun s hs ↦
      hasDerivAt_setIntegral_of_joint_continuousOn hD_comp ⟨by linarith [hs.1], by linarith [hs.2]⟩
        hP_joint hP₁_joint fun t ht u hu ↦ (hpt_deriv t ht u hu).1
    have hsecond_raw := hasDerivAt_setIntegral_of_joint_continuousOn (μ := G) hD_comp
      (s₀ := 0) ⟨by linarith, by linarith⟩ hP₁_joint hP₂_joint
      fun t ht u hu ↦ (hpt_deriv t ht u hu).2
    have hP₂_eval : ∫ t in D, P₂ x 0 t ∂G = (f x) ^ n * deriv (deriv g) x * x ^ 2 * Iσ := by
      have hae : (fun t ↦ P₂ x 0 t) =ᵐ[G.restrict D]
          fun t ↦ ((f x) ^ n * deriv (deriv g) x * x ^ 2) * (∑ j, (σ j t) ^ 2) := by
        filter_upwards [ae_restrict_mem hD_meas] with t ht
        have hS0 : Real.exp (S x 0 t) = (f x) ^ n := by
          simp only [S, zero_mul, zero_add, mul_one, Real.exp_sum, g,
            Real.exp_log (hf_pos x hx), Finset.prod_const, Finset.card_fin]
        have hS₁0 : S₁ x 0 t = 0 := by
          simp only [S₁, zero_mul, zero_add, mul_one]
          have : ∀ j : Fin n, deriv g x * (x * σ j t) = (deriv g x * x) * σ j t := fun _ ↦ by ring
          simp_rw [this, ← Finset.mul_sum, hσ_sum t ht, mul_zero]
        have hS₂0 : S₂ x 0 t = deriv (deriv g) x * x ^ 2 * ∑ j, (σ j t) ^ 2 := by
          simp only [S₂, zero_mul, zero_add, mul_one]
          have : ∀ j : Fin n,
              deriv (deriv g) x * (x * σ j t) ^ 2 = (deriv (deriv g) x * x ^ 2) * (σ j t) ^ 2 :=
            fun _ ↦ by ring
          simp_rw [this, ← Finset.mul_sum]
        dsimp only [P₂]; rw [hS0, hS₁0, hS₂0]; ring
      rw [integral_congr_ae hae, integral_const_mul]
    exact ⟨hfirst, hP₂_eval ▸ hsecond_raw⟩
  refine ⟨deriv (deriv g) 1, fun x hx ↦ ?_⟩
  obtain ⟨hd1_x, hd2_x⟩ := hsecond_deriv hx
  obtain ⟨hd1_1, hd2_1⟩ := hsecond_deriv zero_lt_one
  let ε : ℝ := min s₀ r₀; have hε_pos : 0 < ε := lt_min hs₀ hr₀_pos
  have hP_eq_prod : ∀ {y s : ℝ}, 0 < y → s ∈ Ioo 0 ε →
      ∫ t in D, P y s t ∂G = ∫ t in D, (∏ j, f (y * (s * σ j t + 1))) ∂G := by
    intro y s hy hs; refine setIntegral_congr_fun hD_meas fun t ht ↦ ?_
    dsimp only [P, S]; rw [Real.exp_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have habs : |s * σ j t| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hs.1]
      calc s * |σ j t| ≤ r₀ * M := mul_le_mul (hs.2.le.trans (min_le_right s₀ r₀))
            (hM_bound j t ht) (abs_nonneg _) hr₀_pos.le
        _ = 1 / 4 := by dsimp [r₀]; field_simp [hM_pos.ne']
    exact Real.exp_log (hf_pos _ (mul_pos hy (by linarith [(abs_le.mp habs).1])))
  have hΨ_eq_Ioo : ∀ s ∈ Ioo 0 ε,
      ∫ t in D, P₁ x s t ∂G = cTilde * (f x) ^ n * ∫ t in D, P₁ 1 s t ∂G := by
    intro s hs
    have hs_Icc : s ∈ Icc (-r₀) r₀ := ⟨by linarith [hs.1], hs.2.le.trans (min_le_right s₀ r₀)⟩
    have hev : (fun u ↦ cTilde * (f x) ^ n * ∫ t in D, P 1 u t ∂G) =ᶠ[𝓝 s]
        fun u ↦ ∫ t in D, P x u t ∂G := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      rw [hP_eq_prod hx hu, hP_eq_prod zero_lt_one hu]
      simpa only [one_mul] using (heq x hx u ⟨hu.1.le, hu.2.trans_le (min_le_left s₀ r₀)⟩).symm
    exact (hd1_x s hs_Icc).unique
      (((hd1_1 s hs_Icc).const_mul (cTilde * (f x) ^ n)).congr_of_eventuallyEq hev.symm)
  have hP₁_zero : ∀ {y : ℝ}, ∫ t in D, P₁ y 0 t ∂G = 0 := fun {y} ↦ by
    have hae0 : (fun t ↦ P₁ y 0 t) =ᵐ[G.restrict D] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_mem hD_meas] with t ht
      have hS₁0 : S₁ y 0 t = 0 := by
        simp only [S₁, zero_mul, zero_add, mul_one]
        have : ∀ j : Fin n, deriv g y * (y * σ j t) = (deriv g y * y) * σ j t := fun _ ↦ by ring
        simp_rw [this, ← Finset.mul_sum, hσ_sum t ht, mul_zero]
      simp [P₁, hS₁0]
    rw [integral_congr_ae hae0, integral_const, smul_zero]
  have hd_within_rhs : HasDerivWithinAt (fun s ↦ ∫ t in D, P₁ x s t ∂G)
      (cTilde * (f x) ^ n * ((f 1) ^ n * deriv (deriv g) 1 * 1 ^ 2 * Iσ)) (Ioi 0) 0 := by
    refine ((hd2_1.const_mul (cTilde * (f x) ^ n)).hasDerivWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hε_pos] with s hs using hΨ_eq_Ioo s hs
    · rw [hP₁_zero, hP₁_zero, mul_zero]
  have heq_clm := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hd2_x.hasDerivWithinAt hd_within_rhs
  have heq_d2 : (f x) ^ n * deriv (deriv g) x * x ^ 2 * Iσ =
      cTilde * (f x) ^ n * ((f 1) ^ n * deriv (deriv g) 1 * 1 ^ 2 * Iσ) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq_clm
  have heq_simp : (f x) ^ n * deriv (deriv g) x * x ^ 2 * Iσ =
      (f x) ^ n * deriv (deriv g) 1 * Iσ := by
    calc (f x) ^ n * deriv (deriv g) x * x ^ 2 * Iσ
        = (cTilde * (f 1) ^ n) * ((f x) ^ n * deriv (deriv g) 1 * Iσ) := by linarith
      _ = (f x) ^ n * deriv (deriv g) 1 * Iσ := by rw [hf1_eq_inv, mul_inv_cancel₀ hc.ne', one_mul]
  have hg''_eq : deriv (deriv g) x * x ^ 2 = deriv (deriv g) 1 := by
    have h1 := mul_right_cancel₀ hIσ_pos.ne' heq_simp; rw [mul_assoc] at h1
    exact mul_left_cancel₀ (pow_pos (hf_pos x hx) n).ne' h1
  rw [(hasDerivAt_log_and_deriv_log hf_pos hf_smooth hx).2.1.deriv, div_mul_eq_mul_div] at hg''_eq
  exact (div_eq_iff (sq_pos_of_pos (hf_pos x hx)).ne').mp hg''_eq

/-- Converse of the smooth ODE specialization: any positive probability density `f` on `(0, ∞)`
that is twice continuously differentiable on `(0, ∞)` and satisfies
`(f''(x) f(x) - (f'(x))^2) x^2 = c' f(x)^2` for all `x > 0` is a Gamma density on `(0, ∞)`. -/
theorem remark3_isGammaDensityOnIoi_of_ode {F : Measure ℝ} {f : ℝ → ℝ}
    (hF : HasPosContDensityOnIoi F f) (hf_smooth : ContDiffOn ℝ 2 f (Ioi 0)) {c' : ℝ}
    (hode : ∀ x > 0, (deriv (deriv f) x * f x - (deriv f x) ^ 2) * x ^ 2 = c' * (f x) ^ 2) :
    IsGammaDensityOnIoi f := by
  have hf_pos : ∀ x > 0, 0 < f x := hF.2.1; let g : ℝ → ℝ := fun u ↦ Real.log (f u)
  have hg'_diff : DifferentiableOn ℝ (deriv g) (Ioi 0) := fun x hx ↦
    ((hasDerivAt_log_and_deriv_log hf_pos hf_smooth hx).2.1).differentiableAt.differentiableWithinAt
  have hantideriv1_hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun u ↦ -c' / u) (c' / x ^ 2) x :=
    fun x hx ↦ by simpa only [div_eq_mul_inv, neg_mul, mul_neg, neg_neg] using
      (hasDerivAt_inv (mem_Ioi.mp hx).ne').const_mul (-c')
  have hderiv_eq1 : (Ioi (0 : ℝ)).EqOn (deriv (deriv g)) (deriv (fun u ↦ -c' / u)) := fun x hx ↦ by
    rw [(hasDerivAt_log_and_deriv_log hf_pos hf_smooth hx).2.1.deriv, (hantideriv1_hd x hx).deriv,
      div_eq_div_iff (sq_pos_of_pos (hf_pos x hx)).ne' (sq_pos_of_pos hx).ne']
    exact hode x hx
  obtain ⟨b₀, hb₀⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi hg'_diff
    (fun x hx ↦ (hantideriv1_hd x hx).differentiableAt.differentiableWithinAt) hderiv_eq1
  have hg_diff : DifferentiableOn ℝ g (Ioi 0) := fun x hx ↦
    ((hasDerivAt_log_and_deriv_log hf_pos hf_smooth hx).1).differentiableAt.differentiableWithinAt
  have hantideriv2_hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u ↦ -c' * Real.log u + b₀ * u) (-c' / x + b₀) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun u ↦ -c' * Real.log u) (-c' / x) x := by
      simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log (mem_Ioi.mp hx).ne').const_mul (-c')
    exact h1.add (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul b₀)
  obtain ⟨d₀, hd₀⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi hg_diff
    (fun x hx ↦ (hantideriv2_hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [hb₀ hx, (hantideriv2_hd x hx).deriv])
  exact isGammaDensityOnIoi_of_log_logLinear hF (c₀ := c') (b₀ := b₀) (d₀ := d₀) fun x hx ↦ by
    simpa only [g] using hd₀ hx

end Papers.arxiv_2207_11473
