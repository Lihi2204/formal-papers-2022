module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Hong, "On several properties of
   uniformly optimal search plans", arXiv:2206.06450 (v1), https://arxiv.org/abs/2206.06450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06450.Setup
public import Papers.arxiv_2206_06450.Properties

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Regular-Detection Remarks and Section 3 Non-Vacuity Witnesses

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
regular-detection counterexample remarks in Section 3 of Liang Hong (2022), *On several properties
of uniformly optimal search plans* (`arXiv:2206.06450v1`), together with an unconditional
non-degenerate (`Fin 2`) joint-hypothesis witness for all Section 3 properties:

1. **Quadratic-rate regular and exhaustive detection**: `quadRateDetection`,
   `quadRateDetection_def`, `quadRateDetection_apply`, `quadRateDetectionDeriv`,
   `quadRateDetectionDeriv_def`, `quadRateDetectionDeriv_apply`,
   `isRegularDetection_quadRateDetection`, `isRegularDetection_quadRateDetection_Ioi_one`,
   `isExhaustiveDetection_quadRateDetection`, `isExhaustiveDetection_quadRateDetection_Ioi_one`.
2. **Remark after Theorem 3.2**: `remark_3_2_i_posterior_formula` and
   `remark_3_2_i_nonconst_on_searched`, establishing that the posterior density on `D_T` equals
   `(invTotalEffort ... (E T) / (x 0) ^ 2) / Z_T` and varies spatially across `D_T`.
3. **Remark after Theorem 3.3**: `remark_3_3_regular_nonvanishing`,
   `remark_3_3_finite_T_strict_gt`, and `remark_3_3_origin_closure_pos`, exhibiting non-vanishing
   posterior densities as `T → ∞`, proving strict inequality at finite `T = 1` against the
   untruncated `(1 / x ^ 2) / ∫_X (1 / y ^ 2) dy` expression, and proving strict positivity on
   `D_T` when `0 ∈ closure X` and `∫_X (1 / x ^ 2) dx = ∞`.
4. **Remark after Theorem 3.4**: `remark_3_4_additionalEffort_formula`,
   `remark_3_4_nonconst_on_searched`, `remark_3_4_regular_pieces`, and
   `remark_3_4_quadRate_pieces`, establishing the full three-piece decomposition of additional
   effort over `[T, T + t]` for general regular and quadratic-rate detection and its spatial
   non-uniformity across `D_T`.
5. **Non-vacuity witnesses**: `circularNormal_properties_witness`, unconditionally instantiating
   all Section 3 headline theorems of `Properties.lean` on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Read against `MOR2022-035_Rv1.tex` (Section 3):

- **Remark after `\label{thm:3.2}`**: `quadRateDetection`, `quadRateDetectionDeriv`,
  `isRegularDetection_quadRateDetection`, `isExhaustiveDetection_quadRateDetection`,
  `remark_3_2_i_posterior_formula`, `remark_3_2_i_nonconst_on_searched`.
- **Remark after `\label{thm:3.3}`**: `isRegularDetection_quadRateDetection_Ioi_one`,
  `isExhaustiveDetection_quadRateDetection_Ioi_one`, `remark_3_3_regular_nonvanishing`,
  `remark_3_3_finite_T_strict_gt`, `remark_3_3_origin_closure_pos`.
- **Remark after `\label{thm:3.4}`**: `remark_3_4_additionalEffort_formula`,
  `remark_3_4_nonconst_on_searched`, `remark_3_4_regular_pieces`,
  `remark_3_4_quadRate_pieces`.
- **Section 3 joint-hypothesis witness**: `circularNormal_properties_witness`.

## Formalization notes

See `README.md#formalization-notes` for full documentation of the Section 3 statement
discrepancies contrasted with these remarks.
-/

@[expose] public section

namespace Papers.arxiv_2206_06450

open Filter MeasureTheory Set Optimization
open scoped Topology

/-! ### Private analytic and measure-theoretic helpers -/

private theorem continuous_coord1 (i : Fin 1) :
    Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) i

private theorem continuous_euclideanFin1Equiv_symm :
    Continuous (euclideanFin1Equiv.symm : ℝ → EuclideanSpace ℝ (Fin 1)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)

private theorem isRegularDetection_of_rate {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → ℝ} (hr_meas : Measurable r) (hr_pos : ∀ x ∈ X, 0 < r x) :
    IsRegularDetection X
      (fun x y ↦ 1 - Real.exp (-r x * y)) (fun x y ↦ r x * Real.exp (-r x * y)) := by
  rw [isRegularDetection_iff]
  refine ⟨?_, fun _ _ ↦ by simp, fun y _ ↦ measurable_const.sub (hr_meas.neg.mul_const y).exp,
    fun y _ ↦ hr_meas.mul (hr_meas.neg.mul_const y).exp,
    fun x _ ↦ (by fun_prop : Continuous fun y : ℝ ↦ r x * Real.exp (-r x * y)).continuousOn,
    ?_, fun x hx y _ ↦ mul_pos (hr_pos x hx) (Real.exp_pos _), fun x hx y₁ _ y₂ _ hlt ↦
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hr_pos x hx])) (hr_pos x hx)⟩
  · intro x hx y hy
    have hrx : 0 < r x := hr_pos x hx
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
      by linarith [Real.exp_pos (-r x * y)]⟩
  · intro x _ y _
    have hlin : HasDerivAt (fun t : ℝ ↦ -r x * t) (-r x) y := by
      simpa using (hasDerivAt_id y).const_mul (-r x)
    convert hlin.exp.const_sub 1 |>.hasDerivWithinAt using 1; ring

private theorem invMarginalAttractiveness_of_rate {E : Type*}
    (r : E → ℝ) (π : E → ℝ) (x : E) (hrx : 0 < r x) (hπx : 0 ≤ π x) {lam : ℝ}
    (hlam : 0 < lam) :
    invMarginalAttractiveness (fun z y ↦ r z * Real.exp (-r z * y)) π x lam =
      if lam ≤ r x * π x then (-Real.log lam + Real.log (r x * π x)) / r x else 0 := by
  have hdef : invMarginalAttractiveness (fun z y ↦ r z * Real.exp (-r z * y)) π x lam =
      invMarginalAttractiveness (expDetectionDeriv (r x)) π x lam := by
    simp only [invMarginalAttractiveness_def, expDetectionDeriv_apply]
  rw [hdef, invMarginalAttractiveness_expDetection hrx hπx hlam]

private theorem setIntegral_fin1_eq (S : Set ℝ) (f : ℝ → ℝ) :
    ∫ x in euclideanFin1Equiv ⁻¹' S, f (x 0) = ∫ u in S, f u := by
  have hcomp := volume_preserving_euclideanFin1Equiv.setIntegral_preimage_emb
    euclideanFin1Equiv.measurableEmbedding f S
  simpa [euclideanFin1Equiv_apply] using hcomp

private theorem integrableOn_fin1_iff (S : Set ℝ) (f : ℝ → ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0))
        (euclideanFin1Equiv ⁻¹' S) ↔ IntegrableOn f S :=
  ⟨fun h ↦ (volume_preserving_euclideanFin1Equiv.integrableOn_comp_preimage
      euclideanFin1Equiv.measurableEmbedding (f := f) (s := S)).mp h,
   fun h ↦ (volume_preserving_euclideanFin1Equiv.integrableOn_comp_preimage
      euclideanFin1Equiv.measurableEmbedding (f := f) (s := S)).mpr h⟩

private theorem volume_preimage_fin1 {S : Set ℝ} (hS : MeasurableSet S) :
    volume (euclideanFin1Equiv ⁻¹' S : Set (EuclideanSpace ℝ (Fin 1))) = volume S :=
  volume_preserving_euclideanFin1Equiv.measure_preimage hS.nullMeasurableSet

/-! ### Section 3 Regular-Detection Remarks -/

section RegularDetectionRemarks

/-- Spatially inhomogeneous quadratic-rate exponential detection function
`d(x, y) := 1 - exp (-(x 0) ^ 2 * y)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def quadRateDetection (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) : ℝ :=
  1 - Real.exp (-(x 0) ^ 2 * y)

/-- Definitional unfolding of `quadRateDetection`. -/
theorem quadRateDetection_def (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    quadRateDetection x y = 1 - Real.exp (-(x 0) ^ 2 * y) := rfl

/-- Evaluation of `quadRateDetection`. -/
@[simp, grind =]
theorem quadRateDetection_apply (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    quadRateDetection x y = 1 - Real.exp (-(x 0) ^ 2 * y) := rfl

/-- Effort derivative `(x 0) ^ 2 * exp (-(x 0) ^ 2 * y)` of `quadRateDetection`. -/
noncomputable def quadRateDetectionDeriv (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) : ℝ :=
  (x 0) ^ 2 * Real.exp (-(x 0) ^ 2 * y)

/-- Definitional unfolding of `quadRateDetectionDeriv`. -/
theorem quadRateDetectionDeriv_def (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    quadRateDetectionDeriv x y = (x 0) ^ 2 * Real.exp (-(x 0) ^ 2 * y) := rfl

/-- Evaluation of `quadRateDetectionDeriv`. -/
@[simp, grind =]
theorem quadRateDetectionDeriv_apply (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    quadRateDetectionDeriv x y = (x 0) ^ 2 * Real.exp (-(x 0) ^ 2 * y) := rfl

private theorem isRegularDetection_quadRateDetection_of_pos
    {X : Set (EuclideanSpace ℝ (Fin 1))} (hX_pos : ∀ x ∈ X, 0 < x 0) :
    IsRegularDetection X quadRateDetection quadRateDetectionDeriv :=
  isRegularDetection_of_rate ((continuous_coord1 0).measurable.pow_const 2)
    fun x hx ↦ sq_pos_of_pos (hX_pos x hx)

/-- The pair `(quadRateDetection, quadRateDetectionDeriv)` is a regular detection function on
`{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}`. -/
theorem isRegularDetection_quadRateDetection :
    IsRegularDetection {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}
      quadRateDetection quadRateDetectionDeriv :=
  isRegularDetection_quadRateDetection_of_pos fun _ hx ↦ hx

/-- The pair `(quadRateDetection, quadRateDetectionDeriv)` is a regular detection function on
`{x : EuclideanSpace ℝ (Fin 1) | 1 < x 0}`. -/
theorem isRegularDetection_quadRateDetection_Ioi_one :
    IsRegularDetection {x : EuclideanSpace ℝ (Fin 1) | 1 < x 0}
      quadRateDetection quadRateDetectionDeriv :=
  isRegularDetection_quadRateDetection_of_pos fun _ hx ↦ zero_lt_one.trans hx

private theorem isExhaustiveDetection_quadRateDetection_of_pos
    {X : Set (EuclideanSpace ℝ (Fin 1))} (hX_pos : ∀ x ∈ X, 0 < x 0) :
    IsExhaustiveDetection X quadRateDetection := by
  rw [isExhaustiveDetection_iff]
  intro x hx
  have hfun : quadRateDetection x = expDetection ((x 0) ^ 2) x := by
    ext y
    simp only [quadRateDetection_apply, expDetection_apply]
  rw [hfun]
  exact (isExhaustiveDetection_expDetection X (sq_pos_of_pos (hX_pos x hx))).tendsto hx

/-- The quadratic-rate detection function `quadRateDetection` is exhaustive on
`{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}`. -/
theorem isExhaustiveDetection_quadRateDetection :
    IsExhaustiveDetection {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} quadRateDetection :=
  isExhaustiveDetection_quadRateDetection_of_pos fun _ hx ↦ hx

/-- The quadratic-rate detection function `quadRateDetection` is exhaustive on
`{x : EuclideanSpace ℝ (Fin 1) | 1 < x 0}`. -/
theorem isExhaustiveDetection_quadRateDetection_Ioi_one :
    IsExhaustiveDetection {x : EuclideanSpace ℝ (Fin 1) | 1 < x 0} quadRateDetection :=
  isExhaustiveDetection_quadRateDetection_of_pos fun _ hx ↦ zero_lt_one.trans hx

private theorem invMarginalAttractiveness_quadRateDetection
    (π : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (hx0 : 0 < x 0) (hπx : 0 ≤ π x) {lam : ℝ} (hlam : 0 < lam) :
    invMarginalAttractiveness quadRateDetectionDeriv π x lam = if lam ≤ (x 0) ^ 2 * π x then
        (-Real.log lam + Real.log ((x 0) ^ 2 * π x)) / (x 0) ^ 2
      else 0 :=
  invMarginalAttractiveness_of_rate (fun z ↦ (z 0) ^ 2) π x (sq_pos_of_pos hx0) hπx hlam

private theorem mem_searchedRegion_quadRate_iff
    {X : Set (EuclideanSpace ℝ (Fin 1))} {π : EuclideanSpace ℝ (Fin 1) → ℝ}
    {E : ℝ → ℝ} {T : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ searchedRegion X volume quadRateDetectionDeriv π E T ↔
      x ∈ X ∧ invTotalEffort X volume quadRateDetectionDeriv π (E T) ≤ (x 0) ^ 2 * π x := by
  rw [mem_searchedRegion_iff, marginalAttractiveness_apply, quadRateDetectionDeriv_apply]
  simp only [mul_zero, Real.exp_zero, mul_one, mul_comm (π x)]

private theorem quadRateDetection_posterior_formula_of_pos
    {X : Set (EuclideanSpace ℝ (Fin 1))} (hX : MeasurableSet X)
    (hX_pos : ∀ x ∈ X, 0 < x 0) {π : EuclideanSpace ℝ (Fin 1) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} {T : ℝ} (hET : 0 < E T) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ searchedRegion X volume quadRateDetectionDeriv π E T) :
    posteriorDensity X volume quadRateDetection π
        (stoneSearchPlan X volume quadRateDetectionDeriv π E) T x =
      (invTotalEffort X volume quadRateDetectionDeriv π (E T) / (x 0) ^ 2) /
        posteriorDenom X volume quadRateDetection π
          (stoneSearchPlan X volume quadRateDetectionDeriv π E) T := by
  obtain ⟨hxX, hle⟩ := mem_searchedRegion_quadRate_iff.mp hx
  have hd := isRegularDetection_quadRateDetection_of_pos hX_pos
  let lam : ℝ := invTotalEffort X volume quadRateDetectionDeriv π (E T)
  have hlam : 0 < lam := invTotalEffort_pos hX hd hπ hET
  have hx0 : 0 < x 0 := hX_pos x hxX
  have hxsq : 0 < (x 0) ^ 2 := sq_pos_of_pos hx0
  have hπ_pos : 0 < π x := pos_of_mul_pos_right (hlam.trans_le hle) hxsq.le
  rw [posteriorDensity_apply, stoneSearchPlan_apply_pos hET]
  change ((1 - quadRateDetection x
      (invMarginalAttractiveness quadRateDetectionDeriv π x lam)) * π x) /
      posteriorDenom X volume quadRateDetection π
        (stoneSearchPlan X volume quadRateDetectionDeriv π E) T = (lam / (x 0) ^ 2) /
      posteriorDenom X volume quadRateDetection π
        (stoneSearchPlan X volume quadRateDetectionDeriv π E) T
  rw [invMarginalAttractiveness_quadRateDetection π x hx0 (hπ.nonneg hxX) hlam,
    ite_eq_left hle, quadRateDetection_apply]
  have hexp_arg : -(x 0) ^ 2 * ((-Real.log lam + Real.log ((x 0) ^ 2 * π x)) / (x 0) ^ 2) =
        Real.log (lam / ((x 0) ^ 2 * π x)) := by
    rw [Real.log_div hlam.ne' (by positivity)]; field_simp; ring
  rw [hexp_arg, Real.exp_log (div_pos hlam (by positivity)),
    show (1 - (1 - lam / ((x 0) ^ 2 * π x))) * π x = lam / (x 0) ^ 2 by field_simp; ring]

/-- On `{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}`, for quadratic-rate detection
`quadRateDetection`, the Bayesian posterior density on `searchedRegion ... T` equals
`(invTotalEffort ... (E T) / (x 0) ^ 2) / posteriorDenom ... T`, which depends explicitly on
`x 0`. -/
theorem remark_3_2_i_posterior_formula
    {π : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hπ : IsTargetPDF {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} volume π)
    {E : ℝ → ℝ} {T : ℝ} (hET : 0 < E T) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ searchedRegion {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} volume
      quadRateDetectionDeriv π E T) :
    posteriorDensity {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} volume quadRateDetection π
        (stoneSearchPlan {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} volume
          quadRateDetectionDeriv π E) T x =
      (invTotalEffort {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} volume
          quadRateDetectionDeriv π (E T) / (x 0) ^ 2) /
        posteriorDenom {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} volume quadRateDetection π
          (stoneSearchPlan {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} volume
            quadRateDetectionDeriv π E) T := quadRateDetection_posterior_formula_of_pos
    (measurableSet_lt measurable_const (continuous_coord1 0).measurable)
    (fun _ hx ↦ hx) hπ hET hx

private theorem set_Ioi_one_fin1_eq :
    ({x : EuclideanSpace ℝ (Fin 1) | 1 < x 0} : Set (EuclideanSpace ℝ (Fin 1))) =
      euclideanFin1Equiv ⁻¹' Set.Ioi 1 := by ext x; simp

private theorem measurableSet_Ioi_one_fin1 :
    MeasurableSet ({x : EuclideanSpace ℝ (Fin 1) | 1 < x 0} : Set (EuclideanSpace ℝ (Fin 1))) :=
  measurableSet_lt measurable_const (continuous_coord1 0).measurable

private theorem volume_Ioi_one_fin1 :
    volume ({x : EuclideanSpace ℝ (Fin 1) | 1 < x 0} : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ := by
  rw [set_Ioi_one_fin1_eq, volume_preimage_fin1 measurableSet_Ioi, Real.volume_Ioi]

private theorem isTargetPDF_exp_Ioi_one :
    IsTargetPDF {x : EuclideanSpace ℝ (Fin 1) | 1 < x 0} volume
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(x 0 - 1))) := by
  refine IsTargetPDF.of_measurable (by fun_prop) (fun _ _ ↦ (Real.exp_pos _).le) ?_
  rw [set_Ioi_one_fin1_eq, setIntegral_fin1_eq (Set.Ioi 1) (fun u ↦ Real.exp (-(u - 1)))]
  have hcongr : (∫ u in Set.Ioi (1 : ℝ), Real.exp (-(u - 1))) =
        ∫ u in Set.Ioi (1 : ℝ), Real.exp 1 * Real.exp (-u) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hcongr, integral_const_mul]
  have hsub : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 1) :=
    (integrableOn_exp_neg_Ioi 0).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-u)) u :=
    fun u _ ↦ by convert (hasDerivAt_neg u).exp.neg using 1; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hsub
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg]
  simp [← Real.exp_add]

private theorem exp_neg_one_gt_third : (1 : ℝ) / 3 < Real.exp (-1) := by
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private theorem mem_searchedRegion_quadRate_of_le {T u : ℝ} (hT : 1 ≤ T) (hu : 1 < u)
    (hle : 1 ≤ u ^ 2 * Real.exp (-(u - 1))) :
    euclideanFin1Equiv.symm u ∈
      searchedRegion {x : EuclideanSpace ℝ (Fin 1) | 1 < x 0} volume quadRateDetectionDeriv
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(x 0 - 1))) (fun t ↦ t) T := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < x 0}
  let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-(x 0 - 1))
  have hlam_le : invTotalEffort X volume quadRateDetectionDeriv π T ≤ 1 :=
    (invTotalEffort_le_one_div measurableSet_Ioi_one_fin1
      isRegularDetection_quadRateDetection_Ioi_one isTargetPDF_exp_Ioi_one
      (zero_lt_one.trans_le hT)).trans (div_le_one_of_le₀ hT (by positivity))
  rw [mem_searchedRegion_quadRate_iff]
  refine ⟨by simp [hu], ?_⟩
  change invTotalEffort X volume quadRateDetectionDeriv π T ≤
    ((euclideanFin1Equiv.symm u) 0) ^ 2 * Real.exp (-((euclideanFin1Equiv.symm u) 0 - 1))
  rw [euclideanFin1Equiv_symm_apply_zero]
  exact hlam_le.trans hle

private theorem mem_searchedRegion_quadRate_two {T : ℝ} (hT : 1 ≤ T) :
    euclideanFin1Equiv.symm 2 ∈
      searchedRegion {x : EuclideanSpace ℝ (Fin 1) | 1 < x 0} volume quadRateDetectionDeriv
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(x 0 - 1))) (fun t ↦ t) T :=
  mem_searchedRegion_quadRate_of_le hT (by norm_num) (by
    have h1 := exp_neg_one_gt_third; norm_num; linarith)

private theorem mem_searchedRegion_quadRate_three {T : ℝ} (hT : 1 ≤ T) :
    euclideanFin1Equiv.symm 3 ∈
      searchedRegion {x : EuclideanSpace ℝ (Fin 1) | 1 < x 0} volume quadRateDetectionDeriv
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(x 0 - 1))) (fun t ↦ t) T := by
  have h1 : (1 : ℝ) / 3 < Real.exp (-1) := exp_neg_one_gt_third
  have h2 : ((1 : ℝ) / 3) ^ 2 < (Real.exp (-1)) ^ 2 := by nlinarith
  have hexp : (Real.exp (-1)) ^ 2 = Real.exp (-((3 : ℝ) - 1)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  exact mem_searchedRegion_quadRate_of_le hT (by norm_num) (by linarith)

/-- For quadratic-rate regular detection `quadRateDetection`, the posterior target density is
spatially non-constant across the searched region `D_T`. -/
theorem remark_3_2_i_nonconst_on_searched :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < x 0}
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-(x 0 - 1))
    let E : ℝ → ℝ := fun t ↦ t
    IsTargetPDF X volume π ∧
      IsRegularDetection X quadRateDetection quadRateDetectionDeriv ∧
      ∃ T > 0, ∃ x₁ ∈ searchedRegion X volume quadRateDetectionDeriv π E T,
          ∃ x₂ ∈ searchedRegion X volume quadRateDetectionDeriv π E T,
            posteriorDensity X volume quadRateDetection π
                (stoneSearchPlan X volume quadRateDetectionDeriv π E) T x₁ ≠
              posteriorDensity X volume quadRateDetection π
                (stoneSearchPlan X volume quadRateDetectionDeriv π E) T x₂ := by
  intro X π E
  have hX : MeasurableSet X := measurableSet_Ioi_one_fin1
  have hX_pos : ∀ x ∈ X, 0 < x 0 := fun _ hx ↦ zero_lt_one.trans hx
  have hd := isRegularDetection_quadRateDetection_Ioi_one
  have hπ := isTargetPDF_exp_Ioi_one
  refine ⟨hπ, hd, 1, zero_lt_one,
    euclideanFin1Equiv.symm 2, mem_searchedRegion_quadRate_two le_rfl,
    euclideanFin1Equiv.symm 3, mem_searchedRegion_quadRate_three le_rfl, ?_⟩
  rw [quadRateDetection_posterior_formula_of_pos hX hX_pos hπ zero_lt_one
      (mem_searchedRegion_quadRate_two le_rfl),
    quadRateDetection_posterior_formula_of_pos hX hX_pos hπ zero_lt_one
      (mem_searchedRegion_quadRate_three le_rfl)]
  have hlam : 0 < invTotalEffort X volume quadRateDetectionDeriv π 1 :=
    invTotalEffort_pos hX hd hπ zero_lt_one
  have hZ : 0 < posteriorDenom X volume quadRateDetection π
      (stoneSearchPlan X volume quadRateDetectionDeriv π E) 1 :=
    posteriorDenom_stoneSearchPlan_pos hX hd hπ (fun _ _ _ _ hle ↦ hle) (fun _ ht ↦ ht) zero_le_one
  simp only [euclideanFin1Equiv_symm_apply_zero]
  intro heq
  have h1 : (invTotalEffort X volume quadRateDetectionDeriv π 1 / (2 : ℝ) ^ 2) =
      invTotalEffort X volume quadRateDetectionDeriv π 1 / (3 : ℝ) ^ 2 :=
    (div_left_inj₀ hZ.ne').mp heq
  linarith

private theorem integrableOn_and_integral_Ioi_one_inv_sq :
    IntegrableOn (fun u : ℝ ↦ 1 / u ^ 2) (Set.Ioi 1) ∧
      ∫ u in Set.Ioi (1 : ℝ), 1 / u ^ 2 = 1 := by
  have hint : IntegrableOn (fun u : ℝ ↦ 1 / u ^ 2) (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioi
    have hu_pos : 0 < u := zero_lt_one.trans hu
    dsimp
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
      Real.rpow_natCast, one_div]
  refine ⟨hint, ?_⟩
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt (fun t : ℝ ↦ -t⁻¹) (1 / u ^ 2) u := fun u hu ↦ by
    convert (hasDerivAt_inv (zero_lt_one.trans_le hu).ne').neg using 1; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg]
  simp

/-- For quadratic-rate regular detection `quadRateDetection` on `{x | 1 < x 0}` with infinite
positive-support measure and unbounded linear effort `E t = t`, the posterior density at
`x₀ = euclideanFin1Equiv.symm 2` stays bounded below by `1 / 4` for all `T ≥ 1` and fails to
converge to `0` as `T → ∞`. -/
theorem remark_3_3_regular_nonvanishing :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < x 0}
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-(x 0 - 1))
    let E : ℝ → ℝ := fun t ↦ t
    let x₀ : EuclideanSpace ℝ (Fin 1) := euclideanFin1Equiv.symm 2
    volume X = ⊤ ∧
      volume {x ∈ X | 0 < π x} = ⊤ ∧
      IsTargetPDF X volume π ∧
      ContinuousOn π X ∧
      IsRegularDetection X quadRateDetection quadRateDetectionDeriv ∧
      Tendsto E atTop atTop ∧
      x₀ ∈ X ∧
      (∀ T > 0, posteriorDenom X volume quadRateDetection π
            (stoneSearchPlan X volume quadRateDetectionDeriv π E) T ≤
          invTotalEffort X volume quadRateDetectionDeriv π T) ∧
      (∃ T₀ > 0, ∀ T ≥ T₀, 1 / 4 ≤ posteriorDensity X volume quadRateDetection π
          (stoneSearchPlan X volume quadRateDetectionDeriv π E) T x₀) ∧
      ¬ Tendsto
        (fun T ↦ posteriorDensity X volume quadRateDetection π
          (stoneSearchPlan X volume quadRateDetectionDeriv π E) T x₀)
        atTop (𝓝 0) := by
  intro X π E x₀
  have hX : MeasurableSet X := measurableSet_Ioi_one_fin1
  have hX_pos : ∀ x ∈ X, 0 < x 0 := fun _ hx ↦ zero_lt_one.trans hx
  have hd := isRegularDetection_quadRateDetection_Ioi_one
  have hπ := isTargetPDF_exp_Ioi_one
  have hsupp_eq : {x ∈ X | 0 < π x} = X :=
    Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, Real.exp_pos _⟩⟩
  have hcont_π : ContinuousOn π X :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(x 0 - 1))).continuousOn
  have hx₀_mem : x₀ ∈ X := by simp [X, x₀]
  have hdenom_le : ∀ T > 0, posteriorDenom X volume quadRateDetection π
          (stoneSearchPlan X volume quadRateDetectionDeriv π E) T ≤
        invTotalEffort X volume quadRateDetectionDeriv π T := by
    intro T hT
    let lam : ℝ := invTotalEffort X volume quadRateDetectionDeriv π T
    have hlam : 0 < lam := invTotalEffort_pos hX hd hπ hT
    have hinv_sq := integrableOn_and_integral_Ioi_one_inv_sq
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ lam * (1 / (x 0) ^ 2)
    have hg_eq : ∫ x in X, g x = lam := by
      rw [show X = euclideanFin1Equiv ⁻¹' Set.Ioi 1 from set_Ioi_one_fin1_eq,
        setIntegral_fin1_eq (Set.Ioi 1) (fun u : ℝ ↦ lam * (1 / u ^ 2)),
        integral_const_mul, hinv_sq.2, mul_one]
    have hg_int : IntegrableOn g X volume := by
      rw [show X = euclideanFin1Equiv ⁻¹' Set.Ioi 1 from set_Ioi_one_fin1_eq]
      exact (integrableOn_fin1_iff (Set.Ioi 1) (fun u : ℝ ↦ lam * (1 / u ^ 2))).mpr
        (hinv_sq.1.const_mul lam)
    have halloc := (stoneSearchPlan_isBudgetSearchPlan hX hd hπ (fun _ _ _ _ hle ↦ hle)
        (fun _ ht ↦ ht)).isSearchPlan.isAllocation hT.le
    have hf_int : IntegrableOn (fun x ↦ (1 - quadRateDetection x
            (stoneSearchPlan X volume quadRateDetectionDeriv π E x T)) * π x) X volume :=
      (hπ.integrableOn.sub (detectionProb_integrableOn hX hd hπ halloc)).congr_fun
        (fun x _ ↦ by dsimp; ring) hX
    have hpt : ∀ x ∈ X, (1 - quadRateDetection x
            (stoneSearchPlan X volume quadRateDetectionDeriv π E x T)) * π x ≤ g x := by
      intro x hx
      have hx0 : 0 < x 0 := hX_pos x hx
      have hxsq : 0 < (x 0) ^ 2 := sq_pos_of_pos hx0
      rw [stoneSearchPlan_apply_pos hT]
      change (1 - quadRateDetection x
          (invMarginalAttractiveness quadRateDetectionDeriv π x lam)) * π x ≤
        lam * (1 / (x 0) ^ 2)
      rw [invMarginalAttractiveness_quadRateDetection π x hx0 (hπ.nonneg hx) hlam]
      split_ifs with hle
      · have hπ_pos : 0 < π x := pos_of_mul_pos_right (hlam.trans_le hle) hxsq.le
        rw [quadRateDetection_apply]
        have hexp_arg : -(x 0) ^ 2 * ((-Real.log lam + Real.log ((x 0) ^ 2 * π x)) / (x 0) ^ 2) =
              Real.log (lam / ((x 0) ^ 2 * π x)) := by
          rw [Real.log_div hlam.ne' (by positivity)]; field_simp; ring
        rw [hexp_arg, Real.exp_log (div_pos hlam (by positivity)),
          show (1 - (1 - lam / ((x 0) ^ 2 * π x))) * π x = lam * (1 / (x 0) ^ 2) by
            field_simp; ring]
      · have hlt : (x 0) ^ 2 * π x < lam := not_le.mp hle
        simp only [quadRateDetection_apply, mul_zero, Real.exp_zero, sub_self, sub_zero, one_mul]
        rw [mul_one_div, le_div_iff₀ hxsq]; linarith
    have hlam_eq : invTotalEffort X volume quadRateDetectionDeriv π T = lam := rfl
    rw [posteriorDenom_def, hlam_eq, ← hg_eq]
    exact setIntegral_mono_on hf_int hg_int hX hpt
  have hlower : ∃ T₀ > 0, ∀ T ≥ T₀, 1 / 4 ≤ posteriorDensity X volume quadRateDetection π
          (stoneSearchPlan X volume quadRateDetectionDeriv π E) T x₀ := by
    refine ⟨1, zero_lt_one, fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := zero_lt_one.trans_le hT
    rw [quadRateDetection_posterior_formula_of_pos hX hX_pos hπ hT_pos
      (mem_searchedRegion_quadRate_two hT), show (x₀ 0) ^ 2 = 4 from by simp [x₀]; norm_num]
    have hZ_pos : 0 < posteriorDenom X volume quadRateDetection π
        (stoneSearchPlan X volume quadRateDetectionDeriv π E) T :=
      posteriorDenom_stoneSearchPlan_pos hX hd hπ (fun _ _ _ _ hle ↦ hle)
        (fun _ ht ↦ ht) hT_pos.le
    have hlam_pos : 0 < invTotalEffort X volume quadRateDetectionDeriv π T :=
      invTotalEffort_pos hX hd hπ hT_pos
    calc (1 : ℝ) / 4 = (invTotalEffort X volume quadRateDetectionDeriv π T / 4) /
            invTotalEffort X volume quadRateDetectionDeriv π T := by field_simp
      _ ≤ (invTotalEffort X volume quadRateDetectionDeriv π T / 4) /
            posteriorDenom X volume quadRateDetection π
              (stoneSearchPlan X volume quadRateDetectionDeriv π E) T :=
          div_le_div_of_nonneg_left (by positivity) hZ_pos (hdenom_le T hT_pos)
  refine ⟨volume_Ioi_one_fin1, by rw [hsupp_eq]; exact volume_Ioi_one_fin1, hπ, hcont_π, hd,
    tendsto_id, hx₀_mem, hdenom_le, hlower, fun htend ↦ ?_⟩
  obtain ⟨T₀, _, hT₀⟩ := hlower
  linarith [ge_of_tendsto htend (eventually_atTop.mpr ⟨T₀, hT₀⟩)]

/-- At finite time `T = 1` on `{x : EuclideanSpace ℝ (Fin 1) | 1 < x 0}` with
`π x = Real.exp (-(x 0 - 1))` and `E t = t`, the non-detection denominator `Z_1` is strictly less
than `invTotalEffort ... 1`, so the posterior density at `x₀ = euclideanFin1Equiv.symm 2` strictly
exceeds `(1 / (x₀ 0) ^ 2) / (∫ x in X, 1 / (x 0) ^ 2)`. -/
theorem remark_3_3_finite_T_strict_gt :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < x 0}
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-(x 0 - 1))
    let E : ℝ → ℝ := fun t ↦ t
    let x₀ : EuclideanSpace ℝ (Fin 1) := euclideanFin1Equiv.symm 2
    posteriorDenom X volume quadRateDetection π
        (stoneSearchPlan X volume quadRateDetectionDeriv π E) 1 <
      invTotalEffort X volume quadRateDetectionDeriv π 1 ∧
    (1 / (x₀ 0) ^ 2) / (∫ x in X, 1 / (x 0) ^ 2) <
      posteriorDensity X volume quadRateDetection π
        (stoneSearchPlan X volume quadRateDetectionDeriv π E) 1 x₀ := by
  intro X π E x₀
  have hX : MeasurableSet X := measurableSet_Ioi_one_fin1
  have hX_pos : ∀ x ∈ X, 0 < x 0 := fun _ hx ↦ zero_lt_one.trans hx
  have hd := isRegularDetection_quadRateDetection_Ioi_one
  have hπ := isTargetPDF_exp_Ioi_one
  let lam : ℝ := invTotalEffort X volume quadRateDetectionDeriv π 1
  have hlam : 0 < lam := invTotalEffort_pos hX hd hπ zero_lt_one
  have hinv_sq := integrableOn_and_integral_Ioi_one_inv_sq
  have hint_X_inv_sq : (∫ x in X, 1 / (x 0) ^ 2) = 1 := by
    rw [show X = euclideanFin1Equiv ⁻¹' Set.Ioi 1 from set_Ioi_one_fin1_eq,
      setIntegral_fin1_eq (Set.Ioi 1) (fun u : ℝ ↦ 1 / u ^ 2), hinv_sq.2]
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    (1 - quadRateDetection x (stoneSearchPlan X volume quadRateDetectionDeriv π E x 1)) * π x
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ lam * (1 / (x 0) ^ 2)
  have hg_eq : ∫ x in X, g x = lam := by
    rw [show X = euclideanFin1Equiv ⁻¹' Set.Ioi 1 from set_Ioi_one_fin1_eq,
      setIntegral_fin1_eq (Set.Ioi 1) (fun u : ℝ ↦ lam * (1 / u ^ 2)),
      integral_const_mul, hinv_sq.2, mul_one]
  have hg_int : IntegrableOn g X volume := by
    rw [show X = euclideanFin1Equiv ⁻¹' Set.Ioi 1 from set_Ioi_one_fin1_eq]
    exact (integrableOn_fin1_iff (Set.Ioi 1) (fun u : ℝ ↦ lam * (1 / u ^ 2))).mpr
      (hinv_sq.1.const_mul lam)
  have halloc := (stoneSearchPlan_isBudgetSearchPlan hX hd hπ (fun _ _ _ _ hle ↦ hle)
      (fun _ ht ↦ ht)).isSearchPlan.isAllocation zero_le_one
  have hf_int : IntegrableOn f X volume :=
    (hπ.integrableOn.sub (detectionProb_integrableOn hX hd hπ halloc)).congr_fun
      (fun x _ ↦ by dsimp [f]; ring) hX
  have hpt : ∀ x ∈ X, f x ≤ g x := by
    intro x hx
    have hx0 : 0 < x 0 := hX_pos x hx
    have hxsq : 0 < (x 0) ^ 2 := sq_pos_of_pos hx0
    dsimp [f, g]
    rw [stoneSearchPlan_apply_pos zero_lt_one]
    change (1 - quadRateDetection x
        (invMarginalAttractiveness quadRateDetectionDeriv π x lam)) * π x ≤
      lam * (1 / (x 0) ^ 2)
    rw [invMarginalAttractiveness_quadRateDetection π x hx0 (hπ.nonneg hx) hlam]
    split_ifs with hle
    · have hπ_pos : 0 < π x := pos_of_mul_pos_right (hlam.trans_le hle) hxsq.le
      rw [quadRateDetection_apply]
      have hexp_arg : -(x 0) ^ 2 * ((-Real.log lam + Real.log ((x 0) ^ 2 * π x)) / (x 0) ^ 2) =
            Real.log (lam / ((x 0) ^ 2 * π x)) := by
        rw [Real.log_div hlam.ne' (by positivity)]; field_simp; ring
      rw [hexp_arg, Real.exp_log (div_pos hlam (by positivity)),
        show (1 - (1 - lam / ((x 0) ^ 2 * π x))) * π x = lam * (1 / (x 0) ^ 2) by
          field_simp; ring]
    · have hlt : (x 0) ^ 2 * π x < lam := not_le.mp hle
      simp only [quadRateDetection_apply, mul_zero, Real.exp_zero, sub_self, sub_zero, one_mul]
      rw [mul_one_div, le_div_iff₀ hxsq]; linarith
  have htend_u : Tendsto (fun u : ℝ ↦ Real.exp 1 * (u ^ 2 * Real.exp (-u))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.exp 1)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
  have hev_u : ∀ᶠ u in atTop, Real.exp 1 * (u ^ 2 * Real.exp (-u)) < lam :=
    htend_u (Iio_mem_nhds hlam)
  rw [eventually_atTop] at hev_u
  obtain ⟨M₀, hM₀⟩ := hev_u
  let M : ℝ := max 1 M₀
  have hM_ge1 : 1 ≤ M := le_max_left 1 M₀
  have hM_geM₀ : M₀ ≤ M := le_max_right 1 M₀
  let B : Set (EuclideanSpace ℝ (Fin 1)) := euclideanFin1Equiv ⁻¹' Set.Ioi M
  have hB_sub_X : B ⊆ X := fun _ hx ↦ hM_ge1.trans_lt hx
  have hB_sub_supp : B ⊆ Function.support (g - f) ∩ X := by
    intro x hx
    have hxX : x ∈ X := hB_sub_X hx
    refine ⟨?_, hxX⟩
    have hx0 : 0 < x 0 := hX_pos x hxX
    have hxsq : 0 < (x 0) ^ 2 := sq_pos_of_pos hx0
    have hxM : M < x 0 := hx
    have hlt_lam : (x 0) ^ 2 * π x < lam := by
      have hexp_eq : (x 0) ^ 2 * π x = Real.exp 1 * ((x 0) ^ 2 * Real.exp (-(x 0))) := by
        dsimp [π]
        have harg : -(x 0 - 1) = 1 + -(x 0) := by ring
        rw [harg, Real.exp_add]
        ring
      rw [hexp_eq]
      exact hM₀ (x 0) (hM_geM₀.trans hxM.le)
    have hfx_eq : f x = π x := by
      dsimp [f]
      rw [stoneSearchPlan_apply_pos zero_lt_one]
      change (1 - quadRateDetection x
          (invMarginalAttractiveness quadRateDetectionDeriv π x lam)) * π x = π x
      rw [invMarginalAttractiveness_quadRateDetection π x hx0 (hπ.nonneg hxX) hlam,
        ite_eq_right (not_le.mpr hlt_lam)]
      simp
    have hfx_lt_gx : f x < g x := by
      rw [hfx_eq]
      dsimp [g]
      rw [mul_one_div, lt_div_iff₀ hxsq]
      linarith
    rw [Function.mem_support, Pi.sub_apply]
    linarith
  have hB_pos : 0 < volume B := by
    have hvol : volume B = volume (Set.Ioi M) := volume_preimage_fin1 measurableSet_Ioi
    rw [hvol, Real.volume_Ioi]
    exact bot_lt_top
  have hsupp_pos : 0 < volume (Function.support (g - f) ∩ X) :=
    hB_pos.trans_le (measure_mono hB_sub_supp)
  have hdiff_nn : 0 ≤ᵐ[volume.restrict X] (g - f) :=
    ae_restrict_of_forall_mem hX fun x hx ↦ sub_nonneg.mpr (hpt x hx)
  have hdiff_pos : 0 < ∫ x in X, (g - f) x :=
    (setIntegral_pos_iff_support_of_nonneg_ae hdiff_nn (hg_int.sub hf_int)).mpr hsupp_pos
  have hint_sub : (∫ x in X, (g - f) x) = (∫ x in X, g x) - ∫ x in X, f x :=
    integral_sub hg_int hf_int
  have hZ_lt : posteriorDenom X volume quadRateDetection π
      (stoneSearchPlan X volume quadRateDetectionDeriv π E) 1 < lam := by
    rw [posteriorDenom_def]
    change ∫ x in X, f x < lam
    linarith
  refine ⟨hZ_lt, ?_⟩
  have hZ_pos : 0 < posteriorDenom X volume quadRateDetection π
      (stoneSearchPlan X volume quadRateDetectionDeriv π E) 1 :=
    posteriorDenom_stoneSearchPlan_pos hX hd hπ (fun _ _ _ _ hle ↦ hle) (fun _ ht ↦ ht) zero_le_one
  rw [quadRateDetection_posterior_formula_of_pos hX hX_pos hπ zero_lt_one
    (mem_searchedRegion_quadRate_two le_rfl), hint_X_inv_sq, div_one]
  have hx₀_sq : 0 < (x₀ 0) ^ 2 := by simp [x₀]
  have hnum_pos : 0 < lam / (x₀ 0) ^ 2 := div_pos hlam hx₀_sq
  calc 1 / (x₀ 0) ^ 2 = (lam / (x₀ 0) ^ 2) / lam := by field_simp
    _ < (lam / (x₀ 0) ^ 2) / posteriorDenom X volume quadRateDetection π
          (stoneSearchPlan X volume quadRateDetectionDeriv π E) 1 :=
        div_lt_div_of_pos_left hnum_pos hZ_pos hZ_lt

private theorem isTargetPDF_exp_Ioi_zero :
    IsTargetPDF {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} volume
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(x 0))) := by
  refine IsTargetPDF.of_measurable (by fun_prop) (fun _ _ ↦ (Real.exp_pos _).le) ?_
  have hset : ({x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} : Set (EuclideanSpace ℝ (Fin 1))) =
      euclideanFin1Equiv ⁻¹' Set.Ioi 0 := by ext x; simp
  rw [hset, setIntegral_fin1_eq (Set.Ioi 0) (fun u ↦ Real.exp (-u)),
    integral_exp_neg_Ioi_zero]

private theorem sq_mul_exp_neg_le {u : ℝ} (hu : 0 < u) :
    u ^ 2 * Real.exp (-u) ≤ 4 * Real.exp (-2) := by
  have h1 : u / 2 ≤ Real.exp (u / 2 - 1) := by
    linarith [Real.add_one_le_exp (u / 2 - 1)]
  have h2 : (u / 2) ^ 2 ≤ (Real.exp (u / 2 - 1)) ^ 2 :=
    sq_le_sq' (by linarith) h1
  have hexp : (Real.exp (u / 2 - 1)) ^ 2 = Real.exp (u - 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp] at h2
  have hmul : 4 * Real.exp (-u) * (u / 2) ^ 2 ≤ 4 * Real.exp (-u) * Real.exp (u - 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hlhs : 4 * Real.exp (-u) * (u / 2) ^ 2 = u ^ 2 * Real.exp (-u) := by ring
  have hrhs : 4 * Real.exp (-u) * Real.exp (u - 2) = 4 * Real.exp (-2) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  linarith

private theorem lintegral_Ioi_zero_inv_sq_eq_top :
    (∫⁻ x in ({x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} : Set (EuclideanSpace ℝ (Fin 1))),
      ENNReal.ofReal (1 / (x 0) ^ 2)) = ⊤ := by
  have hset : ({x : EuclideanSpace ℝ (Fin 1) | 0 < x 0} : Set (EuclideanSpace ℝ (Fin 1))) =
      euclideanFin1Equiv ⁻¹' Set.Ioi 0 := by ext x; simp
  rw [hset]
  have hcomp := volume_preserving_euclideanFin1Equiv.setLIntegral_comp_preimage_emb
    euclideanFin1Equiv.measurableEmbedding (fun u : ℝ ↦ ENNReal.ofReal (1 / u ^ 2)) (Set.Ioi 0)
  simp only [euclideanFin1Equiv_apply] at hcomp
  rw [hcomp]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let a : ℝ := 1 / ((r : ℝ) + 1)
  have ha_pos : 0 < a := by positivity
  have hsub : Set.Ioo (0 : ℝ) a ⊆ Set.Ioi 0 := fun _ hu ↦ hu.1
  have hle_pt : ∀ u ∈ Set.Ioo (0 : ℝ) a,
      ENNReal.ofReal (1 / a ^ 2) ≤ ENNReal.ofReal (1 / u ^ 2) := by
    intro u hu
    refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (sq_pos_of_pos hu.1) ?_)
    exact sq_le_sq' (by linarith [hu.1]) hu.2.le
  have hconst : (∫⁻ _ in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (1 / a ^ 2)) =
      ENNReal.ofReal ((r : ℝ) + 1) := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [a]
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    field_simp
  have hcoe : (r : ENNReal) = ENNReal.ofReal (r : ℝ) := by simp
  calc
    (r : ENNReal) = ENNReal.ofReal (r : ℝ) := hcoe
    _ ≤ ENNReal.ofReal ((r : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ _ in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (1 / a ^ 2) := hconst.symm
    _ ≤ ∫⁻ u in Set.Ioo (0 : ℝ) a, ENNReal.ofReal (1 / u ^ 2) :=
        setLIntegral_mono' measurableSet_Ioo hle_pt
    _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / u ^ 2) := lintegral_mono_set hsub

/-- On `X = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}` — whose closure contains the origin `0` and
on which `1 / (x 0) ^ 2` has infinite Lebesgue integral — with prior `π x = Real.exp (-(x 0))` and
effort budget `E t = t`, the searched region `D_T` is nonempty for every `T > 0` and the posterior
density `π_T x` is strictly positive throughout `D_T`. -/
theorem remark_3_3_origin_closure_pos :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0}
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-(x 0))
    let E : ℝ → ℝ := fun t ↦ t
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure X ∧
      (∫⁻ x in X, ENNReal.ofReal (1 / (x 0) ^ 2)) = ⊤ ∧
      ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 / (x 0) ^ 2) X volume ∧
      IsTargetPDF X volume π ∧
      IsRegularDetection X quadRateDetection quadRateDetectionDeriv ∧
      (∀ T > 0, (searchedRegion X volume quadRateDetectionDeriv π E T).Nonempty) ∧
      ∀ T > 0, ∀ x ∈ searchedRegion X volume quadRateDetectionDeriv π E T,
        0 < posteriorDensity X volume quadRateDetection π
          (stoneSearchPlan X volume quadRateDetectionDeriv π E) T x := by
  intro X π E
  have hX : MeasurableSet X :=
    measurableSet_lt measurable_const (continuous_coord1 0).measurable
  have hX_pos : ∀ x ∈ X, 0 < x 0 := fun _ hx ↦ hx
  have hd := isRegularDetection_quadRateDetection
  have hπ := isTargetPDF_exp_Ioi_zero
  have hzero_cl : (0 : EuclideanSpace ℝ (Fin 1)) ∈ closure X := by
    let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ euclideanFin1Equiv.symm (1 / (n + 1 : ℝ))
    have hu_mem : ∀ n : ℕ, u n ∈ X := fun n ↦ by
      change 0 < (u n) 0
      simp only [u, euclideanFin1Equiv_symm_apply_zero]
      positivity
    have hu_tend : Tendsto u atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
      have h0 : euclideanFin1Equiv.symm (0 : ℝ) = (0 : EuclideanSpace ℝ (Fin 1)) := by
        ext i
        fin_cases i
        simp
      rw [← h0]
      exact (continuous_euclideanFin1Equiv_symm.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact mem_closure_of_tendsto hu_tend (Eventually.of_forall hu_mem)
  have hlint_top : (∫⁻ x in X, ENNReal.ofReal (1 / (x 0) ^ 2)) = ⊤ :=
    lintegral_Ioi_zero_inv_sq_eq_top
  have hnot_int : ¬ IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 / (x 0) ^ 2) X volume := by
    intro hint
    have hmeas : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 / (x 0) ^ 2) (volume.restrict X) :=
      (measurable_const.div ((continuous_coord1 0).measurable.pow_const 2)).aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume.restrict X]
        fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 / (x 0) ^ 2 :=
      ae_of_all _ fun _ ↦ by positivity
    have hne : (∫⁻ x in X, ENNReal.ofReal (1 / (x 0) ^ 2)) ≠ ⊤ :=
      (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mpr hint
    exact hne hlint_top
  have hne_region : ∀ T > 0, (searchedRegion X volume quadRateDetectionDeriv π E T).Nonempty := by
    intro T hT
    refine ⟨euclideanFin1Equiv.symm 2, ?_⟩
    rw [mem_searchedRegion_quadRate_iff]
    refine ⟨by simp [X], ?_⟩
    let lam : ℝ := invTotalEffort X volume quadRateDetectionDeriv π (E T)
    have hlam_pos : 0 < lam := invTotalEffort_pos hX hd hπ hT
    have hlam_le : lam ≤ 4 * Real.exp (-2) := by
      by_contra! hgt
      have hzero_pt : ∀ x ∈ X, invMarginalAttractiveness quadRateDetectionDeriv π x lam = 0 := by
        intro x hx
        have hlt_x : (x 0) ^ 2 * π x < lam :=
          (sq_mul_exp_neg_le (hX_pos x hx)).trans_lt hgt
        rw [invMarginalAttractiveness_quadRateDetection π x (hX_pos x hx) (hπ.nonneg hx) hlam_pos,
          ite_eq_right (not_le.mpr hlt_x)]
      have htot_zero : totalEffort X volume quadRateDetectionDeriv π lam = 0 := by
        rw [totalEffort_def, setIntegral_congr_fun hX hzero_pt, integral_zero]
      have htot_eq : totalEffort X volume quadRateDetectionDeriv π lam = T :=
        totalEffort_invTotalEffort hX hd hπ hT
      linarith
    have hrhs : ((euclideanFin1Equiv.symm 2) 0) ^ 2 * π (euclideanFin1Equiv.symm 2) =
        4 * Real.exp (-2) := by
      simp only [π, euclideanFin1Equiv_symm_apply_zero]
      norm_num
    exact hlam_le.trans_eq hrhs.symm
  refine ⟨hzero_cl, hlint_top, hnot_int, hπ, hd, hne_region, fun T hT x hx ↦ ?_⟩
  rw [quadRateDetection_posterior_formula_of_pos hX hX_pos hπ hT hx]
  have hxX : x ∈ X := (mem_searchedRegion_quadRate_iff.mp hx).1
  have hlam_pos : 0 < invTotalEffort X volume quadRateDetectionDeriv π (E T) :=
    invTotalEffort_pos hX hd hπ hT
  have hxsq : 0 < (x 0) ^ 2 := sq_pos_of_pos (hX_pos x hxX)
  have hZ_pos : 0 < posteriorDenom X volume quadRateDetection π
      (stoneSearchPlan X volume quadRateDetectionDeriv π E) T :=
    posteriorDenom_stoneSearchPlan_pos hX hd hπ (fun _ _ _ _ hle ↦ hle) (fun _ ht ↦ ht) hT.le
  positivity

/-- For quadratic-rate regular detection `quadRateDetection` on a measurable set
`X ⊆ {x | 0 < x 0}`, the additional effort density accumulated over `[T, T + t]` at any
`x ∈ searchedRegion ... T` equals `-(1 / (x 0) ^ 2) * Real.log (lam₂ / lam₁)`, which depends
explicitly on `x 0`. -/
theorem remark_3_4_additionalEffort_formula
    {X : Set (EuclideanSpace ℝ (Fin 1))} (hX : MeasurableSet X)
    (hX_pos : ∀ x ∈ X, 0 < x 0) {π : EuclideanSpace ℝ (Fin 1) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (hET : 0 < E T) {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ searchedRegion X volume quadRateDetectionDeriv π E T) :
    additionalEffort (stoneSearchPlan X volume quadRateDetectionDeriv π E) T t x =
      -(1 / (x 0) ^ 2) * Real.log
        (invTotalEffort X volume quadRateDetectionDeriv π (E (T + t)) /
          invTotalEffort X volume quadRateDetectionDeriv π (E T)) := by
  have hd := isRegularDetection_quadRateDetection_of_pos hX_pos
  have hET_le : E T ≤ E (T + t) := hE_mono hT (add_nonneg hT ht) (le_add_of_nonneg_right ht)
  have hETt : 0 < E (T + t) := hET.trans_le hET_le
  let lam₁ : ℝ := invTotalEffort X volume quadRateDetectionDeriv π (E T)
  let lam₂ : ℝ := invTotalEffort X volume quadRateDetectionDeriv π (E (T + t))
  have hlam₁ : 0 < lam₁ := invTotalEffort_pos hX hd hπ hET
  have hlam₂ : 0 < lam₂ := invTotalEffort_pos hX hd hπ hETt
  have hlam_le : lam₂ ≤ lam₁ := (invTotalEffort_strictAntiOn hX hd hπ).antitoneOn hET hETt hET_le
  obtain ⟨hxX, hle₁⟩ := mem_searchedRegion_quadRate_iff.mp hx
  rw [additionalEffort_apply, stoneSearchPlan_apply_pos hETt, stoneSearchPlan_apply_pos hET,
    invMarginalAttractiveness_quadRateDetection π x (hX_pos x hxX) (hπ.nonneg hxX) hlam₂,
    invMarginalAttractiveness_quadRateDetection π x (hX_pos x hxX) (hπ.nonneg hxX) hlam₁,
    ite_eq_left (hlam_le.trans hle₁), ite_eq_left hle₁, Real.log_div hlam₂.ne' hlam₁.ne']
  ring

/-- For quadratic-rate regular detection `quadRateDetection`, the additional effort density over
`[T, T + t]` (`t > 0`) is not spatially constant across `searchedRegion ... T`. -/
theorem remark_3_4_nonconst_on_searched :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < x 0}
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-(x 0 - 1))
    let E : ℝ → ℝ := fun t ↦ t
    ∃ T > 0, ∃ t > 0, ∃ x₁ ∈ searchedRegion X volume quadRateDetectionDeriv π E T,
        ∃ x₂ ∈ searchedRegion X volume quadRateDetectionDeriv π E T,
          additionalEffort (stoneSearchPlan X volume quadRateDetectionDeriv π E) T t x₁ ≠
            additionalEffort (stoneSearchPlan X volume quadRateDetectionDeriv π E) T t x₂ := by
  intro X π E
  have hX : MeasurableSet X := measurableSet_Ioi_one_fin1
  have hX_pos : ∀ x ∈ X, 0 < x 0 := fun _ hx ↦ zero_lt_one.trans hx
  have hd := isRegularDetection_quadRateDetection_Ioi_one
  have hπ := isTargetPDF_exp_Ioi_one
  refine ⟨1, zero_lt_one, 1, zero_lt_one,
    euclideanFin1Equiv.symm 2, mem_searchedRegion_quadRate_two le_rfl,
    euclideanFin1Equiv.symm 3, mem_searchedRegion_quadRate_three le_rfl, ?_⟩
  have hmono : MonotoneOn E (Set.Ici 0) := fun _ _ _ _ hle ↦ hle
  rw [remark_3_4_additionalEffort_formula hX hX_pos hπ hmono zero_le_one zero_le_one
      zero_lt_one (mem_searchedRegion_quadRate_two le_rfl),
    remark_3_4_additionalEffort_formula hX hX_pos hπ hmono zero_le_one zero_le_one
      zero_lt_one (mem_searchedRegion_quadRate_three le_rfl)]
  have hlam₁ : 0 < invTotalEffort X volume quadRateDetectionDeriv π (1 + 1) :=
    invTotalEffort_pos hX hd hπ (by norm_num)
  have hlam₂ : 0 < invTotalEffort X volume quadRateDetectionDeriv π 1 :=
    invTotalEffort_pos hX hd hπ zero_lt_one
  have hlam_lt : invTotalEffort X volume quadRateDetectionDeriv π (1 + 1) <
      invTotalEffort X volume quadRateDetectionDeriv π 1 :=
    invTotalEffort_strictAntiOn hX hd hπ zero_lt_one (by norm_num) (by norm_num)
  have hlog_ne : Real.log (invTotalEffort X volume quadRateDetectionDeriv π (1 + 1) /
      invTotalEffort X volume quadRateDetectionDeriv π 1) ≠ 0 :=
    (Real.log_neg (div_pos hlam₁ hlam₂) ((div_lt_one hlam₂).mpr hlam_lt)).ne
  simp only [euclideanFin1Equiv_symm_apply_zero]
  intro heq
  have h1 : -(1 / (2 : ℝ) ^ 2) = -(1 / (3 : ℝ) ^ 2) := mul_right_cancel₀ hlog_ne heq
  linarith

/-- Full three-piece decomposition of the additional effort density over `[T, T + t]` (`t > 0`)
on `D_T`, `D_{T + t} \ D_T`, and `X \ D_{T + t}` for any regular detection pair `(d, dy)`. -/
theorem remark_3_4_regular_pieces {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {d dy : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsTargetPDF X volume π) {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 < t) (hET : 0 < E T) :
    (∀ x ∈ searchedRegion X volume dy π E T,
      additionalEffort (stoneSearchPlan X volume dy π E) T t x =
        invMarginalAttractiveness dy π x (invTotalEffort X volume dy π (E (T + t))) -
          invMarginalAttractiveness dy π x (invTotalEffort X volume dy π (E T))) ∧
    (∀ x ∈ searchedRegion X volume dy π E (T + t) \ searchedRegion X volume dy π E T,
      additionalEffort (stoneSearchPlan X volume dy π E) T t x =
        invMarginalAttractiveness dy π x (invTotalEffort X volume dy π (E (T + t)))) ∧
    (∀ x ∈ X \ searchedRegion X volume dy π E (T + t),
      additionalEffort (stoneSearchPlan X volume dy π E) T t x = 0) := by
  have hET_le : E T ≤ E (T + t) := hE_mono hT (add_nonneg hT ht.le) (le_add_of_nonneg_right ht.le)
  have hETt : 0 < E (T + t) := hET.trans_le hET_le
  let lam₁ : ℝ := invTotalEffort X volume dy π (E T)
  let lam₂ : ℝ := invTotalEffort X volume dy π (E (T + t))
  have hlam_le : lam₂ ≤ lam₁ :=
    (invTotalEffort_strictAntiOn hX hd hπ).antitoneOn hET hETt hET_le
  refine ⟨fun x _ ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [additionalEffort_apply, stoneSearchPlan_apply_pos hETt, stoneSearchPlan_apply_pos hET]
  · have hxX : x ∈ X := searchedRegion_subset X volume dy π E (T + t) hx.1
    have hx_not₁ := hx.2
    rw [mem_searchedRegion_iff, marginalAttractiveness_apply] at hx_not₁
    have hgt₁ : π x * dy x 0 < lam₁ := by
      by_contra! hle
      exact hx_not₁ ⟨hxX, hle⟩
    rw [additionalEffort_apply, stoneSearchPlan_apply_pos hETt, stoneSearchPlan_apply_pos hET,
      invMarginalAttractiveness_eq_zero_of_gt hd hxX (hπ.nonneg hxX) hgt₁, sub_zero]
  · have hxX : x ∈ X := hx.1
    have hx_not₂ := hx.2
    rw [mem_searchedRegion_iff, marginalAttractiveness_apply] at hx_not₂
    have hgt₂ : π x * dy x 0 < lam₂ := by
      by_contra! hle
      exact hx_not₂ ⟨hxX, hle⟩
    have hgt₁ : π x * dy x 0 < lam₁ := hgt₂.trans_le hlam_le
    rw [additionalEffort_apply, stoneSearchPlan_apply_pos hETt, stoneSearchPlan_apply_pos hET,
      invMarginalAttractiveness_eq_zero_of_gt hd hxX (hπ.nonneg hxX) hgt₂,
      invMarginalAttractiveness_eq_zero_of_gt hd hxX (hπ.nonneg hxX) hgt₁, sub_zero]

/-- Full three-piece logarithmic decomposition of the additional effort density over `[T, T + t]`
(`t > 0`) on `D_T`, `D_{T + t} \ D_T`, and `X \ D_{T + t}` for quadratic-rate regular detection
`quadRateDetection`. -/
theorem remark_3_4_quadRate_pieces
    {X : Set (EuclideanSpace ℝ (Fin 1))} (hX : MeasurableSet X)
    (hX_pos : ∀ x ∈ X, 0 < x 0) {π : EuclideanSpace ℝ (Fin 1) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 < t) (hET : 0 < E T) :
    (∀ x ∈ searchedRegion X volume quadRateDetectionDeriv π E T,
      additionalEffort (stoneSearchPlan X volume quadRateDetectionDeriv π E) T t x =
        -(1 / (x 0) ^ 2) * Real.log
          (invTotalEffort X volume quadRateDetectionDeriv π (E (T + t)) /
            invTotalEffort X volume quadRateDetectionDeriv π (E T))) ∧
    (∀ x ∈ searchedRegion X volume quadRateDetectionDeriv π E (T + t) \
        searchedRegion X volume quadRateDetectionDeriv π E T,
      additionalEffort (stoneSearchPlan X volume quadRateDetectionDeriv π E) T t x =
        (1 / (x 0) ^ 2) *
          (-Real.log (invTotalEffort X volume quadRateDetectionDeriv π (E (T + t))) +
            Real.log ((x 0) ^ 2 * π x))) ∧
    (∀ x ∈ X \ searchedRegion X volume quadRateDetectionDeriv π E (T + t),
      additionalEffort (stoneSearchPlan X volume quadRateDetectionDeriv π E) T t x = 0) := by
  have hd := isRegularDetection_quadRateDetection_of_pos hX_pos
  have hreg := remark_3_4_regular_pieces hX hd hπ hE_mono hT ht hET
  have hET_le : E T ≤ E (T + t) := hE_mono hT (add_nonneg hT ht.le) (le_add_of_nonneg_right ht.le)
  have hETt : 0 < E (T + t) := hET.trans_le hET_le
  let lam₂ : ℝ := invTotalEffort X volume quadRateDetectionDeriv π (E (T + t))
  have hlam₂ : 0 < lam₂ := invTotalEffort_pos hX hd hπ hETt
  refine ⟨fun x hx ↦ remark_3_4_additionalEffort_formula hX hX_pos hπ hE_mono hT ht.le hET hx,
    fun x hx ↦ ?_, hreg.2.2⟩
  obtain ⟨hxX, hle₂⟩ := mem_searchedRegion_quadRate_iff.mp hx.1
  rw [hreg.2.1 x hx,
    invMarginalAttractiveness_quadRateDetection π x (hX_pos x hxX) (hπ.nonneg hxX) hlam₂,
    ite_eq_left hle₂]
  ring

end RegularDetectionRemarks

/-! ### Non-Vacuity Witnesses for Section 3 Properties -/

section NonVacuityWitnesses

private theorem volume_univ_fin2 :
    volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  have hpre : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) =
      euclideanFin2Equiv ⁻¹' (Set.univ ×ˢ Set.univ) := by
    ext x
    simp
  rw [hpre, volume_preserving_euclideanFin2Equiv.measure_preimage
      (MeasurableSet.univ.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_univ, ENNReal.top_mul_top]

private theorem continuousOn_circularNormalPDF_one :
    ContinuousOn (circularNormalPDF 1) Set.univ := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have heq : circularNormalPDF 1 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (2 * Real.pi * 1 ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * 1 ^ 2)) :=
    funext (circularNormalPDF_apply 1)
  rw [heq]
  exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    (1 / (2 * Real.pi * 1 ^ 2)) *
      Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * 1 ^ 2))).continuousOn

private theorem mem_searchedRegion_circularNormal_iff {T : ℝ} (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ searchedRegion Set.univ volume (expDetectionDeriv 1) (circularNormalPDF 1)
        (fun t ↦ t) T ↔
      x 0 ^ 2 + x 1 ^ 2 ≤ 2 * Real.sqrt (T / Real.pi) := by
  rw [mem_searchedRegion_iff, marginalAttractiveness_apply, expDetectionDeriv_apply,
    circularNormal_invTotalEffort_eq zero_lt_one hT, circularNormalPDF_apply]
  simp only [Set.mem_univ, mul_zero, Real.exp_zero, mul_one, one_pow, true_and]
  rw [mul_le_mul_iff_right₀ (by positivity : 0 < 1 / (2 * Real.pi)), Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- Unconditional non-degenerate (`Fin 2`) joint-hypothesis non-vacuity witness instantiating
all Section 3 headline theorems of `Properties.lean` on `X = Set.univ`, `π = circularNormalPDF 1`,
`α = 1`, and `E = fun t ↦ t`. -/
theorem circularNormal_properties_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let π : EuclideanSpace ℝ (Fin 2) → ℝ := circularNormalPDF 1
    let E : ℝ → ℝ := fun t ↦ t
    let x₁ : EuclideanSpace ℝ (Fin 2) := 0
    let x₂ : EuclideanSpace ℝ (Fin 2) := euclideanFin2Equiv.symm (3, 0)
    MeasurableSet X ∧
      IsTargetPDF X volume π ∧
      IsRegularDetection X (expDetection 1) (expDetectionDeriv 1) ∧
      IsExhaustiveDetection X (expDetection 1) ∧
      MonotoneOn E (Set.Ici 0) ∧
      (∀ s ≥ 0, 0 ≤ E s) ∧
      Tendsto E atTop atTop ∧
      IsPreconnected X ∧
      volume X = ⊤ ∧
      volume {x ∈ X | 0 < π x} = ⊤ ∧
      ContinuousOn π X ∧
      (∃ a ∈ X, ∃ b ∈ X, π a ≠ π b) ∧
      x₁ ∈ searchedRegion X volume (expDetectionDeriv 1) π E 1 ∧
      x₂ ∈ X \ searchedRegion X volume (expDetectionDeriv 1) π E 1 ∧
      0 < volume (searchedRegion X volume (expDetectionDeriv 1) π E 1) ∧
      Tendsto
        (fun s ↦ detectionProb X volume (expDetection 1) π
          (fun x ↦ stoneSearchPlan X volume (expDetectionDeriv 1) π E x s))
        atTop (𝓝 1) ∧
      (∀ α > (0 : ℝ), Tendsto
        (fun s ↦ detectionProb X volume (expDetection α) π
          (fun x ↦ stoneSearchPlan X volume (expDetectionDeriv α) π E x s))
        atTop (𝓝 1)) ∧
      posteriorDensity X volume (expDetection 1) π
          (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 x₁ =
        (invTotalEffort X volume (expDetectionDeriv 1) π (E 1) / 1) /
          posteriorDenom X volume (expDetection 1) π
            (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 ∧
      (∀ y ∈ searchedRegion X volume (expDetectionDeriv 1) π E 1,
        posteriorDensity X volume (expDetection 1) π
            (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 x₁ =
          posteriorDensity X volume (expDetection 1) π
            (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 y) ∧
      ((X \ searchedRegion X volume (expDetectionDeriv 1) π E 1).Nonempty ∧
        ∃ y₁ ∈ X \ searchedRegion X volume (expDetectionDeriv 1) π E 1,
          ∃ y₂ ∈ X \ searchedRegion X volume (expDetectionDeriv 1) π E 1,
            posteriorDensity X volume (expDetection 1) π
                (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 y₁ ≠
              posteriorDensity X volume (expDetection 1) π
                (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 y₂) ∧
      (posteriorDensity X volume (expDetection 1) π
          (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 x₂ <
        posteriorDensity X volume (expDetection 1) π
          (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 x₁ ∧
        ∀ z ∈ X,
          posteriorDensity X volume (expDetection 1) π
              (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 z ≤
            posteriorDensity X volume (expDetection 1) π
              (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 x₁) ∧
      posteriorDensity X volume (expDetection 1) π
          (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 2 x₁ ≤
        posteriorDensity X volume (expDetection 1) π
          (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 x₁ ∧
      searchedRegion X volume (expDetectionDeriv 1) π E 1 ⊆
        searchedRegion X volume (expDetectionDeriv 1) π E 2 ∧
      Tendsto (fun s ↦ volume (searchedRegion X volume (expDetectionDeriv 1) π E s))
        atTop (𝓝 ⊤) ∧
      (∀ z ∈ X,
        ENNReal.ofReal (posteriorDensity X volume (expDetection 1) π
          (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 z) ≤
          (volume (searchedRegion X volume (expDetectionDeriv 1) π E 1))⁻¹) ∧
      (∀ z ∈ X,
        Tendsto
          (fun s ↦ posteriorDensity X volume (expDetection 1) π
            (stoneSearchPlan X volume (expDetectionDeriv 1) π E) s z)
          atTop (𝓝 0)) ∧
      additionalEffort (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 1 x₁ =
        -(1 / (1 : ℝ)) * Real.log
          (invTotalEffort X volume (expDetectionDeriv 1) π (E (1 + 1)) /
            invTotalEffort X volume (expDetectionDeriv 1) π (E 1)) ∧
      (∀ y ∈ searchedRegion X volume (expDetectionDeriv 1) π E 1,
        additionalEffort (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 1 x₁ =
          additionalEffort (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 1 y) ∧
      ((∀ z ∈ searchedRegion X volume (expDetectionDeriv 1) π E 1,
        additionalEffort (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 1 z =
          -(1 / (1 : ℝ)) * Real.log
            (invTotalEffort X volume (expDetectionDeriv 1) π (E (1 + 1)) /
              invTotalEffort X volume (expDetectionDeriv 1) π (E 1))) ∧
      (∀ z ∈ searchedRegion X volume (expDetectionDeriv 1) π E (1 + 1) \
          searchedRegion X volume (expDetectionDeriv 1) π E 1,
        additionalEffort (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 1 z =
          (1 / (1 : ℝ)) * (-Real.log (invTotalEffort X volume (expDetectionDeriv 1) π (E (1 + 1))) +
            Real.log ((1 : ℝ) * π z))) ∧
      (∀ z ∈ X \ searchedRegion X volume (expDetectionDeriv 1) π E (1 + 1),
        additionalEffort (stoneSearchPlan X volume (expDetectionDeriv 1) π E) 1 1 z = 0)) := by
  intro X π E x₁ x₂
  have hX : MeasurableSet X := MeasurableSet.univ
  have hπ : IsTargetPDF X volume π := isTargetPDF_circularNormalPDF zero_lt_one
  have hd : IsRegularDetection X (expDetection 1) (expDetectionDeriv 1) :=
    isRegularDetection_expDetection X zero_lt_one
  have hd_exh : IsExhaustiveDetection X (expDetection 1) :=
    isExhaustiveDetection_expDetection X zero_lt_one
  have hE_mono : MonotoneOn E (Set.Ici 0) := fun _ _ _ _ hle ↦ hle
  have hE_nn : ∀ s ≥ 0, 0 ≤ E s := fun _ hs ↦ hs
  have hE_tend : Tendsto E atTop atTop := tendsto_id
  have hX_conn : IsPreconnected X := convex_univ.isPreconnected
  have hX_inf : volume X = ⊤ := volume_univ_fin2
  have hPosSupp : volume {x ∈ X | 0 < π x} = ⊤ := by
    have heq : {x ∈ X | 0 < π x} = X := by
      ext x
      simp only [X, Set.mem_univ, mem_ofPred_eq, true_and, iff_true, π, circularNormalPDF_apply]
      positivity
    rw [heq]
    exact hX_inf
  have hπ_cont : ContinuousOn π X := continuousOn_circularNormalPDF_one
  have hπ_nonconst : ∃ a ∈ X, ∃ b ∈ X, π a ≠ π b := by
    refine ⟨x₁, Set.mem_univ _, x₂, Set.mem_univ _, ?_⟩
    simp only [x₁, x₂, π, circularNormalPDF_apply, PiLp.zero_apply,
      euclideanFin2Equiv_symm_apply_zero, euclideanFin2Equiv_symm_apply_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_zero,
      zero_div, Real.exp_zero, mul_one]
    have hexp_lt : Real.exp (-((3 : ℝ) ^ 2 + (0 : ℝ) ^ 2) / (2 * 1 ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    have hpos : (0 : ℝ) < 1 / (2 * Real.pi * 1 ^ 2) := by positivity
    nlinarith
  have hx₁ : x₁ ∈ searchedRegion X volume (expDetectionDeriv 1) π E 1 := by
    rw [mem_searchedRegion_circularNormal_iff zero_lt_one]
    simp only [x₁, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    positivity
  have hx₁_2 : x₁ ∈ searchedRegion X volume (expDetectionDeriv 1) π E 2 := by
    rw [mem_searchedRegion_circularNormal_iff (by norm_num)]
    simp only [x₁, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    positivity
  have hx₂ : x₂ ∈ X \ searchedRegion X volume (expDetectionDeriv 1) π E 1 := by
    refine ⟨Set.mem_univ _, fun hmem ↦ ?_⟩
    rw [mem_searchedRegion_circularNormal_iff zero_lt_one] at hmem
    simp only [x₂, euclideanFin2Equiv_symm_apply_zero, euclideanFin2Equiv_symm_apply_one] at hmem
    have hsqrt_le : Real.sqrt (1 / Real.pi) ≤ 1 :=
      Real.sqrt_le_one.mpr (div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) Real.pi_pos.le)
    linarith
  have hDT_pos : 0 < volume (searchedRegion X volume (expDetectionDeriv 1) π E 1) := by
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
        searchedRegion X volume (expDetectionDeriv 1) π E 1 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have h0 : |x 0| < 1 / 2 := (PiLp.norm_apply_le x 0).trans_lt hx
      have h1 : |x 1| < 1 / 2 := (PiLp.norm_apply_le x 1).trans_lt hx
      have h0_sq : x 0 ^ 2 < 1 / 4 := by
        have habs : |x 0| ^ 2 < (1 / 2 : ℝ) ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg (x 0)]) h0
        rw [sq_abs] at habs
        linarith
      have h1_sq : x 1 ^ 2 < 1 / 4 := by
        have habs : |x 1| ^ 2 < (1 / 2 : ℝ) ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg (x 1)]) h1
        rw [sq_abs] at habs
        linarith
      have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 / Real.pi) := by
        have hdiv : (1 / 4 : ℝ) ≤ 1 / Real.pi :=
          one_div_le_one_div_of_le Real.pi_pos (by linarith [Real.pi_lt_four])
        have hsq : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (1 / Real.pi) := Real.sqrt_le_sqrt hdiv
        have hhalf : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      rw [mem_searchedRegion_circularNormal_iff zero_lt_one]
      linarith
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num)).trans_le
      (measure_mono hball_sub)
  have hE1 : 0 < E 1 := zero_lt_one
  refine ⟨hX, hπ, hd, hd_exh, hE_mono, hE_nn, hE_tend, hX_conn, hX_inf, hPosSupp, hπ_cont,
    hπ_nonconst, hx₁, hx₂, hDT_pos,
    theorem_3_1 hX hd hd_exh hπ hE_tend,
    fun α hα ↦ theorem_3_1_expDetection hX hα hπ hE_tend,
    theorem_3_2_i hX zero_lt_one hπ hE1 hx₁,
    fun y hy ↦ theorem_3_2_i_const hX zero_lt_one hπ hE1 hx₁ hy,
    theorem_3_2_ii_connected hX zero_lt_one hπ hE_mono hE_nn zero_le_one hE1 hX_conn hX_inf
      hπ_cont hπ_nonconst,
    theorem_3_3_flattening_max hX zero_lt_one hπ hE1 hx₁ hx₂,
    theorem_3_3_plateau_antitone hX zero_lt_one hπ hE_mono zero_le_one (by norm_num) hE1 hx₁ hx₁_2,
    theorem_3_3_spreading hX zero_lt_one hπ hE_mono zero_le_one (by norm_num) hE1,
    theorem_3_3_searchedRegion_tendsto_top hX zero_lt_one hπ hPosSupp hE_tend,
    theorem_3_3_uniform_bound hX zero_lt_one hπ hE1 hDT_pos,
    theorem_3_3_vanishing hX zero_lt_one hπ hPosSupp hE_tend,
    theorem_3_4 hX zero_lt_one hπ hE_mono zero_le_one zero_le_one hE1 hx₁,
    fun y hy ↦ theorem_3_4_const hX zero_lt_one hπ hE_mono zero_le_one zero_le_one hE1 hx₁ hy,
    theorem_3_4_pieces hX zero_lt_one hπ hE_mono zero_le_one zero_lt_one hE1⟩

end NonVacuityWitnesses

end Papers.arxiv_2206_06450
