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
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Boundary Counterexamples for Uniformly Optimal Search Plans

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of explicit
counterexamples demonstrating the necessity of the hypotheses in Section 3 of Liang Hong (2022),
*On several properties of uniformly optimal search plans* (`arXiv:2206.06450v1`):

1. **Exhaustiveness in Theorem 3.1**: `stdNormal1DPDF`, `halfExpDetection`,
   `halfExpDetectionDeriv`, `counterexample_theorem_3_1` — non-exhaustive regular detection
   `d(x, y) = (1 / 2) * (1 - exp (-y))` with standard normal prior and unbounded linear effort
   fails asymptotic certainty of detection.
2. **Normalization and scaling in Theorem 3.2(i)**: `counterexample_theorem_3_2_i` — circular
   normal prior `circularNormalPDF 1` on `Set.univ : Set (EuclideanSpace ℝ (Fin 2))` with
   `E t = Real.pi * t` at `T = 1` and `x₀ = 0 ∈ D_1` has
   `posteriorDensity ... 1 x₀ = 1 / (4 * Real.pi) ≠ Real.exp (-1) / (2 * Real.pi)`.
3. **Complement non-uniformity in Theorem 3.2(ii)**: `pwLinearPDF`, `linRateDetection`,
   `linRateDetectionDeriv`, `counterexample_theorem_3_2_ii` — continuous piecewise-linear
   non-uniform prior on `[0, 1]` with regular detection `d(x, y) = 1 - exp (-(1 + x 0) * y)`
   produces a spatially constant posterior density across the nonempty unsearched region `X \ D_1`.
4. **Infinite positive support and unbounded effort in Theorem 3.3**: `tentPDF`,
   `counterexample_theorem_3_3_support`, `laplacePDF`, `counterexample_theorem_3_3_budget` —
   non-vanishing pointwise posterior densities on `Set.univ` when either `{x | 0 < π x}` has finite
   Lebesgue measure or the cumulative effort budget `E` is bounded (`1 - exp (-t)`).

## Source correspondence

Read against `MOR2022-035_Rv1.tex` (Section 3):

- **Counterexample to `\label{thm:3.1}` without exhaustiveness**: `counterexample_theorem_3_1`.
- **Counterexamples to `\label{thm:3.2}` without normalization/complement variation**:
  `counterexample_theorem_3_2_i`, `counterexample_theorem_3_2_ii`.
- **Counterexamples to `\label{thm:3.3}` without infinite positive support or unbounded effort**:
  `counterexample_theorem_3_3_support`, `counterexample_theorem_3_3_budget`.

## Formalization notes

See `README.md#formalization-notes` for full documentation of the source discrepancies
illustrated by `counterexample_theorem_3_1`, `counterexample_theorem_3_2_i`,
`counterexample_theorem_3_2_ii`, `counterexample_theorem_3_3_support`, and
`counterexample_theorem_3_3_budget`.
-/

@[expose] public section

namespace Papers.arxiv_2206_06450

open Filter MeasureTheory Set Optimization
open scoped Topology

/-! ### Private analytic and measure-theoretic helpers -/

private theorem continuous_coord1 (i : Fin 1) :
    Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) i

private theorem continuous_fin1_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0) := hf.comp (continuous_coord1 0)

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

private theorem volume_preimage_fin1 {S : Set ℝ} (hS : MeasurableSet S) :
    volume (euclideanFin1Equiv ⁻¹' S : Set (EuclideanSpace ℝ (Fin 1))) = volume S :=
  volume_preserving_euclideanFin1Equiv.measure_preimage hS.nullMeasurableSet

private theorem integral_linear_sub (a b c : ℝ) :
    ∫ t in a..b, (c - t) = (b - a) * c - (b ^ 2 - a ^ 2) / 2 := by
  have hsub : (∫ t in a..b, (c - t)) = (∫ _ in a..b, c) - ∫ t in a..b, t :=
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable a b)
  rw [hsub, intervalIntegral.integral_const, smul_eq_mul, integral_id]

private theorem volume_univ_fin1 :
    volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ := by
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = euclideanFin1Equiv ⁻¹' Set.univ := rfl
  rw [huniv, volume_preimage_fin1 MeasurableSet.univ, Real.volume_univ]

/-! ### Boundary Counterexamples for Section 3 Statements -/

section Section3Counterexamples

/-- Standard one-dimensional normal probability density function on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def stdNormal1DPDF (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x 0) ^ 2 / 2)

/-- Definitional unfolding of `stdNormal1DPDF`. -/
theorem stdNormal1DPDF_def (x : EuclideanSpace ℝ (Fin 1)) :
    stdNormal1DPDF x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x 0) ^ 2 / 2) := rfl

/-- Evaluation of `stdNormal1DPDF`. -/
@[simp, grind =]
theorem stdNormal1DPDF_apply (x : EuclideanSpace ℝ (Fin 1)) :
    stdNormal1DPDF x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x 0) ^ 2 / 2) := rfl

/-- Non-exhaustive regular detection function `d(x, y) := (1 / 2) * (1 - exp (-y))` bounded
strictly below `1 / 2` for all effort densities `y ≥ 0`. -/
noncomputable def halfExpDetection (_ : EuclideanSpace ℝ (Fin 1)) (y : ℝ) : ℝ :=
  (1 / 2) * (1 - Real.exp (-y))

/-- Definitional unfolding of `halfExpDetection`. -/
theorem halfExpDetection_def (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    halfExpDetection x y = (1 / 2) * (1 - Real.exp (-y)) := rfl

/-- Evaluation of `halfExpDetection`. -/
@[simp, grind =]
theorem halfExpDetection_apply (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    halfExpDetection x y = (1 / 2) * (1 - Real.exp (-y)) := rfl

/-- Effort derivative `(1 / 2) * exp (-y)` of `halfExpDetection`. -/
noncomputable def halfExpDetectionDeriv (_ : EuclideanSpace ℝ (Fin 1)) (y : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-y)

/-- Definitional unfolding of `halfExpDetectionDeriv`. -/
theorem halfExpDetectionDeriv_def (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    halfExpDetectionDeriv x y = (1 / 2) * Real.exp (-y) := rfl

/-- Evaluation of `halfExpDetectionDeriv`. -/
@[simp, grind =]
theorem halfExpDetectionDeriv_apply (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    halfExpDetectionDeriv x y = (1 / 2) * Real.exp (-y) := rfl

private theorem continuous_stdNormal1DPDF : Continuous stdNormal1DPDF :=
  continuous_fin1_comp
    (f := fun u : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2)) (by fun_prop)

private theorem isTargetPDF_stdNormal1DPDF : IsTargetPDF Set.univ volume stdNormal1DPDF := by
  refine IsTargetPDF.of_measurable continuous_stdNormal1DPDF.measurable
    (fun x _ ↦ by rw [stdNormal1DPDF_apply]; positivity) ?_
  rw [setIntegral_univ, ← volume_preserving_euclideanFin1Equiv.symm.integral_comp']
  have heq : (∫ u : ℝ, stdNormal1DPDF (euclideanFin1Equiv.symm u)) =
        ∫ u : ℝ, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) :=
    integral_congr_ae (ae_of_all _ fun u ↦ by
      simp only [stdNormal1DPDF_apply, euclideanFin1Equiv_symm_apply_zero]; ring_nf)
  rw [heq, integral_const_mul, integral_gaussian (1 / 2 : ℝ),
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi from by ring]
  exact one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem isRegularDetection_halfExpDetection :
    IsRegularDetection Set.univ halfExpDetection halfExpDetectionDeriv := by
  rw [isRegularDetection_iff]
  refine ⟨?_, fun _ _ ↦ by simp, fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const,
    fun _ _ ↦ (by fun_prop : Continuous fun y : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-y)).continuousOn,
    fun x _ y _ ↦ ?_, fun _ _ y _ ↦ by simp only [halfExpDetectionDeriv_apply]; positivity,
    fun _ _ y₁ _ y₂ _ hlt ↦
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)⟩
  · intro _ _ y hy
    simp only [halfExpDetection_apply]
    exact ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith : -y ≤ 0)],
      by linarith [Real.exp_pos (-y)]⟩
  · have h1 := ((hasDerivAt_neg y).exp.const_sub 1).const_mul (1 / 2 : ℝ)
    have hf : halfExpDetection x = fun t : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.exp (-t)) := rfl
    have hd : halfExpDetectionDeriv x y = (1 / 2 : ℝ) * -(Real.exp (-y) * -1) := by
      simp only [halfExpDetectionDeriv_apply]; ring
    rw [hf, hd]; exact h1.hasDerivWithinAt

/-- Without exhaustiveness `lim_{y → ∞} d(x, y) = 1`, asymptotic certainty of detection fails:
the standard normal density `stdNormal1DPDF`, regular non-exhaustive detection `halfExpDetection`,
and linear effort budget `E t = t` satisfy every hypothesis except exhaustiveness, yet the Stone
uniformly optimal search plan has detection probability at most `1 / 2` for every `T`. -/
theorem counterexample_theorem_3_1 :
    let E : ℝ → ℝ := fun t ↦ t
    ContinuousOn stdNormal1DPDF Set.univ ∧
      IsTargetPDF Set.univ volume stdNormal1DPDF ∧
      IsRegularDetection Set.univ halfExpDetection halfExpDetectionDeriv ∧
      MonotoneOn E (Set.Ici 0) ∧
      Tendsto E atTop atTop ∧
      IsUniformlyOptimal Set.univ volume halfExpDetection stdNormal1DPDF E
        (stoneSearchPlan Set.univ volume halfExpDetectionDeriv stdNormal1DPDF E) ∧
      (∀ T : ℝ, detectionProb Set.univ volume halfExpDetection stdNormal1DPDF
          (fun x ↦ stoneSearchPlan Set.univ volume halfExpDetectionDeriv stdNormal1DPDF E x T) ≤
          1 / 2) ∧
      ¬ Tendsto
        (fun T : ℝ ↦
          detectionProb Set.univ volume halfExpDetection stdNormal1DPDF
            (fun x ↦ stoneSearchPlan Set.univ volume halfExpDetectionDeriv stdNormal1DPDF E x T))
        atTop (𝓝 1) := by
  intro E
  have hπ := isTargetPDF_stdNormal1DPDF
  have hd := isRegularDetection_halfExpDetection
  have hmono : MonotoneOn E (Set.Ici 0) := fun _ _ _ _ hle ↦ hle
  have hnn : ∀ t ≥ 0, 0 ≤ E t := fun _ ht ↦ ht
  have hopt := stoneSearchPlan_isUniformlyOptimal MeasurableSet.univ hd hπ hmono hnn
  have hbound : ∀ T : ℝ, detectionProb Set.univ volume halfExpDetection stdNormal1DPDF
        (fun x ↦ stoneSearchPlan Set.univ volume halfExpDetectionDeriv stdNormal1DPDF E x T) ≤
        1 / 2 := by
    intro T
    have halloc : IsAllocation Set.univ volume
        (fun x ↦ stoneSearchPlan Set.univ volume halfExpDetectionDeriv stdNormal1DPDF E x T) := by
      rcases le_or_gt 0 T with hT | hT
      · exact hopt.isBudgetSearchPlan.isSearchPlan.isAllocation hT
      · rw [show (fun x ↦
            stoneSearchPlan Set.univ volume halfExpDetectionDeriv stdNormal1DPDF E x T) =
            0 from funext fun x ↦ stoneSearchPlan_apply_nonpos hT.le]
        exact isAllocation_zero Set.univ volume
    rw [detectionProb_def]
    calc ∫ x in Set.univ, halfExpDetection x
            (stoneSearchPlan Set.univ volume halfExpDetectionDeriv stdNormal1DPDF E x T) *
            stdNormal1DPDF x
        ≤ ∫ x in Set.univ, (1 / 2 : ℝ) * stdNormal1DPDF x := by
          refine setIntegral_mono_on (detectionProb_integrableOn MeasurableSet.univ hd hπ halloc)
            (hπ.integrableOn.const_mul (1 / 2)) MeasurableSet.univ fun x hx ↦ ?_
          have hd_le : halfExpDetection x
                (stoneSearchPlan Set.univ volume halfExpDetectionDeriv stdNormal1DPDF E x T) ≤
                1 / 2 := by
            rw [halfExpDetection_apply]
            linarith [Real.exp_pos
              (-(stoneSearchPlan Set.univ volume halfExpDetectionDeriv stdNormal1DPDF E x T))]
          exact mul_le_mul_of_nonneg_right hd_le (hπ.nonneg hx)
      _ = (1 / 2 : ℝ) * ∫ x in Set.univ, stdNormal1DPDF x := integral_const_mul _ _
      _ = 1 / 2 := by rw [hπ.integral_eq_one, mul_one]
  refine ⟨continuous_stdNormal1DPDF.continuousOn, hπ, hd, hmono, tendsto_id, hopt, hbound,
    fun htend ↦ ?_⟩
  linarith [le_of_tendsto htend (Eventually.of_forall hbound)]

/-- The claimed unnormalized posterior density equality fails: for the circular normal prior
`circularNormalPDF 1` on `Set.univ : Set (EuclideanSpace ℝ (Fin 2))` with unit-rate exponential
detection `expDetection 1` and effort budget `E t = Real.pi * t` at `T = 1` (`E 1 = Real.pi`), the
origin `x₀ = 0` lies in `D_1`, yet
`posteriorDensity ... 1 x₀ = 1 / (4 * Real.pi) ≠ Real.exp (-1) / (2 * Real.pi)`. -/
theorem counterexample_theorem_3_2_i :
    let E : ℝ → ℝ := fun t ↦ Real.pi * t
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    ContinuousOn (circularNormalPDF 1) Set.univ ∧
      IsTargetPDF Set.univ volume (circularNormalPDF 1) ∧
      MonotoneOn E (Set.Ici 0) ∧
      IsUniformlyOptimal Set.univ volume (expDetection 1) (circularNormalPDF 1) E
        (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) (circularNormalPDF 1) E) ∧
      0 < E 1 ∧
      x₀ ∈ searchedRegion Set.univ volume (expDetectionDeriv 1) (circularNormalPDF 1) E 1 ∧
      posteriorDensity Set.univ volume (expDetection 1) (circularNormalPDF 1)
          (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) (circularNormalPDF 1) E) 1 x₀ ≠
        invTotalEffort Set.univ volume (expDetectionDeriv 1) (circularNormalPDF 1) (E 1) := by
  intro E x₀
  have hπ := isTargetPDF_circularNormalPDF zero_lt_one
  have hd := isRegularDetection_expDetection (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) zero_lt_one
  have hcont_all : Continuous (circularNormalPDF 1) := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have heq : circularNormalPDF 1 =
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          (1 / (2 * Real.pi * 1 ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * 1 ^ 2)) :=
      funext (circularNormalPDF_apply 1)
    rw [heq]
    fun_prop
  have hcont : ContinuousOn (circularNormalPDF 1) Set.univ := hcont_all.continuousOn
  have hmono : MonotoneOn E (Set.Ici 0) := fun _ _ _ _ hle ↦ by dsimp [E]; gcongr
  have hnn : ∀ t ≥ 0, 0 ≤ E t := fun _ ht ↦ by dsimp [E]; positivity
  have hopt := stoneSearchPlan_isUniformlyOptimal MeasurableSet.univ hd hπ hmono hnn
  have hE1 : E 1 = Real.pi := mul_one Real.pi
  have hB_pos : 0 < E 1 := by rw [hE1]; exact Real.pi_pos
  have hinv_eq : invTotalEffort Set.univ volume (expDetectionDeriv 1) (circularNormalPDF 1) (E 1) =
        Real.exp (-1) / (2 * Real.pi) := by
    have hdiv1 : Real.pi / (Real.pi * 1 ^ 2) = 1 := by simp [Real.pi_ne_zero]
    rw [hE1, circularNormal_invTotalEffort_eq zero_lt_one Real.pi_pos, hdiv1, Real.sqrt_one]
    ring
  have hx₀_mem :
      x₀ ∈ searchedRegion Set.univ volume (expDetectionDeriv 1) (circularNormalPDF 1) E 1 := by
    rw [mem_searchedRegion_iff, marginalAttractiveness_apply, expDetectionDeriv_apply, hinv_eq,
      circularNormalPDF_apply]
    simp only [x₀, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, neg_zero, zero_div, Real.exp_zero, mul_one, mul_zero, Set.mem_univ, true_and]
    have hexp_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [one_pow, mul_one]
    exact div_le_div_of_nonneg_right hexp_le (mul_nonneg zero_le_two Real.pi_pos.le)
  have hE_eq : E = fun t ↦ Real.pi * 1 * t := by ext t; dsimp [E]; ring
  have hH : circularNormalH Real.pi 1 1 = 1 := by
    have hdiv2 : Real.pi * 1 / (Real.pi * 1 ^ 2) = 1 := by simp [Real.pi_ne_zero]
    rw [circularNormalH_def, hdiv2, Real.sqrt_one]
  have hRsq : circularNormalRadiusSq Real.pi 1 1 1 = 2 := by
    rw [circularNormalRadiusSq_def, hH, Real.sqrt_one]; ring
  have hpost_eq : posteriorDensity Set.univ volume (expDetection 1) (circularNormalPDF 1)
          (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) (circularNormalPDF 1) E) 1 x₀ =
        1 / (4 * Real.pi) := by
    rw [hE_eq,
      circularNormal_posteriorDensity_eq zero_lt_one Real.pi_pos zero_lt_one zero_le_one x₀]
    have hrad : x₀ 0 ^ 2 + x₀ 1 ^ 2 ≤ circularNormalRadiusSq Real.pi 1 1 1 := by
      simp [x₀, hRsq]
    rw [ite_eq_left hrad, hH, Real.sqrt_one]
    ring
  refine ⟨hcont, hπ, hmono, hopt, hB_pos, hx₀_mem, fun heq ↦ ?_⟩
  rw [hpost_eq, hinv_eq] at heq
  have hexp_eq : Real.exp (-1) = 1 / 2 := by
    have hmul := congrArg (fun z : ℝ ↦ z * (2 * Real.pi)) heq
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at hmul
    linarith
  have hexp_gt : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ from by norm_num]
    exact inv_strictAnti₀ (by norm_num) hexp_gt
  linarith

/-- Continuous piecewise-linear non-uniform target probability density on `[0, 1]` in
`EuclideanSpace ℝ (Fin 1)`, constant equal to `3 / 4` on `[0, 1 / 2]` and linear `2 * x₀ - 1 / 4`
on `[1 / 2, 1]`. -/
noncomputable def pwLinearPDF (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x 0 ≤ 1 / 2 then 3 / 4 else 2 * x 0 - 1 / 4

/-- Definitional unfolding of `pwLinearPDF`. -/
theorem pwLinearPDF_def (x : EuclideanSpace ℝ (Fin 1)) :
    pwLinearPDF x = if x 0 ≤ 1 / 2 then 3 / 4 else 2 * x 0 - 1 / 4 := rfl

/-- Evaluation of `pwLinearPDF`. -/
@[simp, grind =]
theorem pwLinearPDF_apply (x : EuclideanSpace ℝ (Fin 1)) :
    pwLinearPDF x = if x 0 ≤ 1 / 2 then 3 / 4 else 2 * x 0 - 1 / 4 := rfl

/-- Spatially varying linear-rate regular detection function
`d(x, y) := 1 - exp (-(1 + x 0) * y)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def linRateDetection (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) : ℝ :=
  1 - Real.exp (-(1 + x 0) * y)

/-- Definitional unfolding of `linRateDetection`. -/
theorem linRateDetection_def (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    linRateDetection x y = 1 - Real.exp (-(1 + x 0) * y) := rfl

/-- Evaluation of `linRateDetection`. -/
@[simp, grind =]
theorem linRateDetection_apply (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    linRateDetection x y = 1 - Real.exp (-(1 + x 0) * y) := rfl

/-- Effort derivative `(1 + x 0) * exp (-(1 + x 0) * y)` of `linRateDetection`. -/
noncomputable def linRateDetectionDeriv (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) : ℝ :=
  (1 + x 0) * Real.exp (-(1 + x 0) * y)

/-- Definitional unfolding of `linRateDetectionDeriv`. -/
theorem linRateDetectionDeriv_def (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    linRateDetectionDeriv x y = (1 + x 0) * Real.exp (-(1 + x 0) * y) := rfl

/-- Evaluation of `linRateDetectionDeriv`. -/
@[simp, grind =]
theorem linRateDetectionDeriv_apply (x : EuclideanSpace ℝ (Fin 1)) (y : ℝ) :
    linRateDetectionDeriv x y = (1 + x 0) * Real.exp (-(1 + x 0) * y) := rfl

private theorem continuous_pwLinearPDF : Continuous pwLinearPDF :=
  continuous_fin1_comp
    (Continuous.if_le continuous_const (by fun_prop : Continuous fun u : ℝ ↦ 2 * u - 1 / 4)
      (continuous_id : Continuous fun u : ℝ ↦ u) continuous_const fun u h ↦ by subst h; norm_num)

private theorem set_Icc_unit_fin1_eq :
    ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} :
        Set (EuclideanSpace ℝ (Fin 1))) =
      euclideanFin1Equiv ⁻¹' Set.Icc (0 : ℝ) 1 := by ext x; simp

private theorem measurableSet_Icc_unit_fin1 :
    MeasurableSet ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} :
      Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [set_Icc_unit_fin1_eq]; exact measurableSet_Icc.preimage euclideanFin1Equiv.measurable

private theorem isTargetPDF_pwLinearPDF :
    IsTargetPDF {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1} volume pwLinearPDF := by
  refine IsTargetPDF.of_measurable continuous_pwLinearPDF.measurable (fun x hx ↦ by
    rw [pwLinearPDF_apply]; split_ifs <;> linarith [hx.1]) ?_
  let g : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then 3 / 4 else 2 * u - 1 / 4
  have heq_coord :
      (∫ x in {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1}, pwLinearPDF x) =
        ∫ u in Set.Icc (0 : ℝ) 1, g u := by
    rw [set_Icc_unit_fin1_eq, ← setIntegral_fin1_eq (Set.Icc 0 1) g]; rfl
  have heq1 : Set.EqOn (fun _ : ℝ ↦ (3 / 4 : ℝ)) g (Set.uIcc 0 (1 / 2)) := by
    intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu; exact (ite_eq_left hu.2).symm
  have heq2 : Set.EqOn (fun u : ℝ ↦ 2 * u - 1 / 4) g (Set.uIcc (1 / 2) 1) := by
    intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
    dsimp [g]; split_ifs <;> linarith [hu.1]
  have h1 : ∫ u in (0 : ℝ)..(1 / 2), g u = 3 / 8 := by
    rw [← intervalIntegral.integral_congr heq1, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have h2 : ∫ u in (1 / 2 : ℝ)..1, g u = 5 / 8 := by
    rw [← intervalIntegral.integral_congr heq2, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).intervalIntegrable (1 / 2) 1)
        (continuous_const.intervalIntegrable (1 / 2) 1),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    norm_num
  have hint1 : IntervalIntegrable g volume 0 (1 / 2) := by
    refine ((continuous_const : Continuous fun _ : ℝ ↦ (3 / 4 : ℝ)).intervalIntegrable 0
      (1 / 2)).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hu; exact (ite_eq_left hu.2).symm
  have hint2 : IntervalIntegrable g volume (1 / 2) 1 := by
    refine ((by fun_prop : Continuous fun u : ℝ ↦ 2 * u - 1 / 4).intervalIntegrable (1 / 2)
      1).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hu; exact (ite_eq_right (not_le.mpr hu.1)).symm
  rw [heq_coord, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
  norm_num

/-- Non-constancy of the posterior density outside `D_T` fails for regular detection even when
`X` is compact and connected and `π` is continuous and non-uniform: on `[0, 1]` with `pwLinearPDF`
and `linRateDetection`, the unsearched region `X \ D_1 = [0, 1 / 3)` is nonempty and `π_1` is
spatially constant across `X \ D_1`. -/
theorem counterexample_theorem_3_2_ii :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let E : ℝ → ℝ := fun t ↦
      t * totalEffort X volume linRateDetectionDeriv pwLinearPDF 1
    IsPreconnected X ∧
      volume X = 1 ∧
      ContinuousOn pwLinearPDF X ∧
      IsTargetPDF X volume pwLinearPDF ∧
      (∃ x₁ ∈ X, ∃ x₂ ∈ X, pwLinearPDF x₁ ≠ pwLinearPDF x₂) ∧
      IsRegularDetection X linRateDetection linRateDetectionDeriv ∧
      0 < E 1 ∧
      (X \ searchedRegion X volume linRateDetectionDeriv pwLinearPDF E 1).Nonempty ∧
      (∀ x₁ ∈ X \ searchedRegion X volume linRateDetectionDeriv pwLinearPDF E 1,
        ∀ x₂ ∈ X \ searchedRegion X volume linRateDetectionDeriv pwLinearPDF E 1,
          posteriorDensity X volume linRateDetection pwLinearPDF
              (stoneSearchPlan X volume linRateDetectionDeriv pwLinearPDF E) 1 x₁ =
            posteriorDensity X volume linRateDetection pwLinearPDF
              (stoneSearchPlan X volume linRateDetectionDeriv pwLinearPDF E) 1 x₂) := by
  intro X E
  have hX_conn : IsPreconnected X := by
    have heq : X = euclideanFin1Equiv.symm '' Set.Icc 0 1 := by
      ext x; simp only [X, mem_ofPred_eq, mem_Icc, mem_image]
      refine ⟨fun hx ↦ ⟨x 0, hx, euclideanFin1Equiv.symm_apply_apply x⟩, ?_⟩
      rintro ⟨u, hu, rfl⟩; simpa using hu
    rw [heq]
    exact isPreconnected_Icc.image euclideanFin1Equiv.symm
      continuous_euclideanFin1Equiv_symm.continuousOn
  have hX_vol : volume X = 1 := by
    rw [show X = euclideanFin1Equiv ⁻¹' Set.Icc 0 1 from set_Icc_unit_fin1_eq,
      volume_preimage_fin1 measurableSet_Icc, Real.volume_Icc]
    norm_num
  have hπ := isTargetPDF_pwLinearPDF
  have hd : IsRegularDetection X linRateDetection linRateDetectionDeriv :=
    isRegularDetection_of_rate (measurable_const.add (continuous_coord1 0).measurable)
      fun x hx ↦ by linarith [hx.1]
  have hnonconst : ∃ x₁ ∈ X, ∃ x₂ ∈ X, pwLinearPDF x₁ ≠ pwLinearPDF x₂ :=
    ⟨euclideanFin1Equiv.symm 0, by simp [X], euclideanFin1Equiv.symm 1, by simp [X], by
      simp [pwLinearPDF_apply]; norm_num⟩
  have hQ1_pos : 0 < totalEffort X volume linRateDetectionDeriv pwLinearPDF 1 := by
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ invMarginalAttractiveness linRateDetectionDeriv pwLinearPDF x 1
    have hf_int : Integrable f (volume.restrict X) :=
      integrableOn_invMarginalAttractiveness measurableSet_Icc_unit_fin1 hd hπ zero_lt_one
    have hf_nn : 0 ≤ᵐ[volume.restrict X] f :=
      ae_of_all _ fun x ↦ invMarginalAttractiveness_nonneg _ _ _ _
    rw [totalEffort_def, integral_pos_iff_support_of_nonneg_ae hf_nn hf_int]
    let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (3 / 4 : ℝ) 1}
    have hB_sub_X : B ⊆ X := fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
    have hB_sub_supp : B ⊆ Function.support f := by
      intro x hx
      have hrx : 0 < 1 + x 0 := by linarith [hx.1]
      have hπx : 0 ≤ pwLinearPDF x := hπ.nonneg (hB_sub_X hx)
      have hfx : f x = invMarginalAttractiveness (fun z y ↦ (1 + z 0) * Real.exp (-(1 + z 0) * y))
            pwLinearPDF x 1 := rfl
      rw [Function.mem_support, hfx,
        invMarginalAttractiveness_of_rate (fun z ↦ 1 + z 0) pwLinearPDF x hrx hπx zero_lt_one]
      have hpw : pwLinearPDF x = 2 * x 0 - 1 / 4 := by
        rw [pwLinearPDF_apply]; exact ite_eq_right (not_le.mpr (by linarith [hx.1]))
      have hgt : 1 < (1 + x 0) * pwLinearPDF x := by rw [hpw]; nlinarith [hx.1, hx.2]
      rw [ite_eq_left hgt.le, Real.log_one, neg_zero, zero_add]
      exact (div_pos (Real.log_pos hgt) hrx).ne'
    have hB_pos : 0 < (volume.restrict X) B := by
      rw [Measure.restrict_apply', Set.inter_eq_left.mpr hB_sub_X]
      · have hB_eq : B = euclideanFin1Equiv ⁻¹' Set.Ioo (3 / 4 : ℝ) 1 := by ext x; simp [B]
        rw [hB_eq, volume_preimage_fin1 measurableSet_Ioo, Real.volume_Ioo]; norm_num
      · exact measurableSet_Icc_unit_fin1
    exact hB_pos.trans_le (measure_mono hB_sub_supp)
  have hE1 : E 1 = totalEffort X volume linRateDetectionDeriv pwLinearPDF 1 := one_mul _
  have hinv1 : invTotalEffort X volume linRateDetectionDeriv pwLinearPDF (E 1) = 1 :=
    hE1 ▸ invTotalEffort_totalEffort measurableSet_Icc_unit_fin1 hd hπ zero_lt_one hQ1_pos
  have hx₀_compl : euclideanFin1Equiv.symm 0 ∈
        X \ searchedRegion X volume linRateDetectionDeriv pwLinearPDF E 1 := by
    refine ⟨by simp [X], fun hmem ↦ ?_⟩
    rw [mem_searchedRegion_iff, marginalAttractiveness_apply, linRateDetectionDeriv_apply, hinv1]
      at hmem
    simp [pwLinearPDF_apply] at hmem; linarith
  have hcompl_eq : ∀ x ∈ X \ searchedRegion X volume linRateDetectionDeriv pwLinearPDF E 1,
        pwLinearPDF x = 3 / 4 := by
    intro x hx
    have hnot := hx.2
    rw [mem_searchedRegion_iff, marginalAttractiveness_apply, linRateDetectionDeriv_apply, hinv1]
      at hnot
    simp only [mul_zero, Real.exp_zero, mul_one, not_and, not_le] at hnot
    have hlt : pwLinearPDF x * (1 + x 0) < 1 := hnot hx.1
    rw [pwLinearPDF_apply] at hlt ⊢
    split_ifs with hle
    · rfl
    · rw [ite_eq_right hle] at hlt
      have hx0_gt : 1 / 2 < x 0 := not_le.mp hle
      have hge : 9 / 8 ≤ (2 * x 0 - 1 / 4) * (1 + x 0) := by nlinarith
      linarith
  refine ⟨hX_conn, hX_vol, continuous_pwLinearPDF.continuousOn, hπ, hnonconst, hd,
    hE1 ▸ hQ1_pos, ⟨_, hx₀_compl⟩, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [posteriorDensity_stoneSearchPlan_eq_on_compl hd hπ E 1 hx₁,
    posteriorDensity_stoneSearchPlan_eq_on_compl hd hπ E 1 hx₂,
    hcompl_eq x₁ hx₁, hcompl_eq x₂ hx₂]

/-- Tent target probability density `π(x) := max 0 (1 - |x 0|)` supported on the compact
interval `[-1, 1]` inside `Set.univ : Set (EuclideanSpace ℝ (Fin 1))`. -/
noncomputable def tentPDF (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max 0 (1 - |x 0|)

/-- Definitional unfolding of `tentPDF`. -/
theorem tentPDF_def (x : EuclideanSpace ℝ (Fin 1)) :
    tentPDF x = max 0 (1 - |x 0|) := rfl

/-- Evaluation of `tentPDF`. -/
@[simp, grind =]
theorem tentPDF_apply (x : EuclideanSpace ℝ (Fin 1)) :
    tentPDF x = max 0 (1 - |x 0|) := rfl

private theorem isTargetPDF_tentPDF : IsTargetPDF Set.univ volume tentPDF := by
  have hcont : Continuous tentPDF :=
    continuous_fin1_comp (f := fun u : ℝ ↦ max 0 (1 - |u|)) (by fun_prop)
  refine IsTargetPDF.of_measurable hcont.measurable (fun x _ ↦ le_max_left 0 _) ?_
  rw [setIntegral_univ, ← volume_preserving_euclideanFin1Equiv.symm.integral_comp']
  have heq : (∫ u : ℝ, tentPDF (euclideanFin1Equiv.symm u)) =
        ∫ u : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun t : ℝ ↦ 1 - |t|) u := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [tentPDF_apply, euclideanFin1Equiv_symm_apply_zero, Set.indicator_apply]
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · rw [ite_eq_left hu]; exact max_eq_right (by linarith [abs_le.mpr hu])
    · rw [ite_eq_right hu]
      have habs : 1 < |u| := by by_contra! hle; exact hu (abs_le.mp hle)
      exact max_eq_left (by linarith)
  have heq1 : Set.EqOn (fun u : ℝ ↦ 1 + u) (fun u : ℝ ↦ 1 - |u|) (Set.uIcc (-1) 0) := by
    intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
    dsimp; rw [abs_of_nonpos hu.2, sub_neg_eq_add]
  have heq2 : Set.EqOn (fun u : ℝ ↦ 1 - u) (fun u : ℝ ↦ 1 - |u|) (Set.uIcc 0 1) := by
    intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
    dsimp; rw [abs_of_nonneg hu.1]
  have h1 : ∫ u in (-1 : ℝ)..0, (1 - |u|) = 1 / 2 := by
    have hadd : (∫ u in (-1 : ℝ)..0, (1 + u)) =
          (∫ _ in (-1 : ℝ)..0, (1 : ℝ)) + ∫ u in (-1 : ℝ)..0, u :=
      intervalIntegral.integral_add (continuous_const.intervalIntegrable (-1) 0)
        ((by fun_prop : Continuous fun u : ℝ ↦ u).intervalIntegrable (-1) 0)
    rw [← intervalIntegral.integral_congr heq1, hadd, intervalIntegral.integral_const,
      smul_eq_mul, integral_id]
    norm_num
  have h2 : ∫ u in (0 : ℝ)..1, (1 - |u|) = 1 / 2 := by
    rw [← intervalIntegral.integral_congr heq2, integral_linear_sub]
    norm_num
  have hcont_abs : Continuous fun u : ℝ ↦ 1 - |u| := by fun_prop
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable (-1) 0) (hcont_abs.intervalIntegrable 0 1), h1, h2]
  norm_num

/-- Even when `volume X = ⊤` and `E t → ∞`, if the positive support `{x ∈ X | 0 < π x}` has
finite Lebesgue measure, `π_T` need not vanish pointwise: for `tentPDF` on `Set.univ` with
`volume {x | 0 < tentPDF x} = 2 < ⊤` and `E t = t`, we have `1 / 2 ≤ π_T 0` for all `T > 0`. -/
theorem counterexample_theorem_3_3_support :
    let E : ℝ → ℝ := fun t ↦ t
    let x₀ : EuclideanSpace ℝ (Fin 1) := euclideanFin1Equiv.symm 0
    volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ ∧
      volume {x : EuclideanSpace ℝ (Fin 1) | 0 < tentPDF x} < ⊤ ∧
      ContinuousOn tentPDF Set.univ ∧
      IsTargetPDF Set.univ volume tentPDF ∧
      Tendsto E atTop atTop ∧
      (∀ T > 0, 1 / 2 ≤ posteriorDensity Set.univ volume (expDetection 1) tentPDF
          (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) tentPDF E) T x₀) ∧
      ¬ Tendsto
        (fun T ↦ posteriorDensity Set.univ volume (expDetection 1) tentPDF
          (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) tentPDF E) T x₀)
        atTop (𝓝 0) := by
  intro E x₀
  have hπ := isTargetPDF_tentPDF
  have hsupp_eq : {x : EuclideanSpace ℝ (Fin 1) | 0 < tentPDF x} =
        euclideanFin1Equiv ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp only [mem_ofPred_eq, tentPDF_apply, lt_max_iff, lt_self_iff_false, sub_pos, false_or,
      mem_preimage, euclideanFin1Equiv_apply, mem_Ioo, abs_lt]
  have hsupp_lt : volume {x : EuclideanSpace ℝ (Fin 1) | 0 < tentPDF x} < ⊤ := by
    rw [hsupp_eq, volume_preimage_fin1 measurableSet_Ioo, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hcont : ContinuousOn tentPDF Set.univ :=
    (continuous_fin1_comp (f := fun u : ℝ ↦ max 0 (1 - |u|)) (by fun_prop)).continuousOn
  have hd := isRegularDetection_expDetection (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) zero_lt_one
  have hlower : ∀ T > 0, 1 / 2 ≤ posteriorDensity Set.univ volume (expDetection 1) tentPDF
          (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) tentPDF E) T x₀ := by
    intro T hT
    let lam : ℝ := invTotalEffort Set.univ volume (expDetectionDeriv 1) tentPDF T
    have hlam_pos : 0 < lam := invTotalEffort_pos MeasurableSet.univ hd hπ hT
    have hlam_le : lam ≤ 1 := by
      dsimp [lam]; rw [invTotalEffort_def]
      refine Real.sSup_le ?_ zero_le_one; rintro lam' ⟨_, hle_tot⟩; by_contra! hgt
      have hzero : totalEffort Set.univ volume (expDetectionDeriv 1) tentPDF lam' = 0 := by
        rw [totalEffort_def, setIntegral_univ]
        have hcongr : ∀ x : EuclideanSpace ℝ (Fin 1),
              invMarginalAttractiveness (expDetectionDeriv 1) tentPDF x lam' = 0 := by
          intro x
          refine invMarginalAttractiveness_eq_zero_of_gt hd (Set.mem_univ x)
            (hπ.nonneg (Set.mem_univ x)) ?_
          rw [expDetectionDeriv_apply, mul_zero, Real.exp_zero, mul_one, tentPDF_apply]
          linarith [max_le zero_le_one (by linarith [abs_nonneg (x 0)] : 1 - |x 0| ≤ 1)]
        simp_rw [hcongr, integral_zero]
      linarith
    have hx₀_mem : x₀ ∈ searchedRegion Set.univ volume (expDetectionDeriv 1) tentPDF E T := by
      rw [mem_searchedRegion_iff, marginalAttractiveness_apply, expDetectionDeriv_apply]
      have hpi0 : tentPDF x₀ = 1 := by simp [x₀, tentPDF_apply]
      rw [hpi0]
      simp only [mul_zero, Real.exp_zero, mul_one, Set.mem_univ, true_and]
      exact hlam_le
    rw [theorem_3_2_i MeasurableSet.univ zero_lt_one hπ hT hx₀_mem, div_one]
    have hmono : MonotoneOn E (Set.Ici 0) := fun _ _ _ _ hle ↦ hle
    have hnn : ∀ t ≥ 0, 0 ≤ E t := fun _ ht ↦ ht
    have halloc := (stoneSearchPlan_isBudgetSearchPlan MeasurableSet.univ hd hπ hmono
        hnn).isSearchPlan.isAllocation hT.le
    have hf_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 - expDetection 1 x
              (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) tentPDF E x T)) *
              tentPDF x) Set.univ volume :=
      (hπ.integrableOn.sub (detectionProb_integrableOn MeasurableSet.univ hd hπ halloc)).congr_fun
        (fun x _ ↦ by dsimp; ring) MeasurableSet.univ
    let S : Set (EuclideanSpace ℝ (Fin 1)) := euclideanFin1Equiv ⁻¹' Set.Icc (-1 : ℝ) 1
    have hS_meas : MeasurableSet S := measurableSet_Icc.preimage euclideanFin1Equiv.measurable
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := S.indicator (fun _ ↦ lam)
    have hg_int : IntegrableOn g Set.univ volume := by
      rw [integrableOn_univ]
      exact (integrableOn_const (by
        rw [volume_preimage_fin1 measurableSet_Icc, Real.volume_Icc]
        exact ENNReal.ofReal_ne_top)).integrable_indicator hS_meas
    have hg_eq : ∫ x in (Set.univ : Set (EuclideanSpace ℝ (Fin 1))), g x = 2 * lam := by
      rw [setIntegral_univ, integral_indicator hS_meas, setIntegral_const, smul_eq_mul,
        Measure.real_def, volume_preimage_fin1 measurableSet_Icc, Real.volume_Icc]
      norm_num
    have hpt : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))), (1 - expDetection 1 x
            (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) tentPDF E x T)) *
            tentPDF x ≤ g x := by
      intro x _
      rw [stoneSearchPlan_apply_pos hT]
      by_cases hxS : x ∈ S
      · dsimp [g]; rw [Set.indicator_of_mem hxS]
        rcases le_or_gt lam (tentPDF x * expDetectionDeriv 1 x 0) with hle | hgt
        · have hπ_pos : 0 < tentPDF x := by
            simp only [expDetectionDeriv_apply, mul_zero, Real.exp_zero, mul_one] at hle; linarith
          let y : ℝ := -Real.log lam + Real.log (tentPDF x)
          have hy_nn : 0 ≤ y := by
            simp only [expDetectionDeriv_apply, mul_zero, Real.exp_zero, mul_one] at hle
            have hlog : Real.log lam ≤ Real.log (tentPDF x) := Real.log_le_log hlam_pos hle
            change 0 ≤ -Real.log lam + Real.log (tentPDF x); linarith
          have hexp_y : Real.exp (-1 * y) = lam / tentPDF x := by
            have harg : -1 * y = Real.log (lam / tentPDF x) := by
              rw [Real.log_div hlam_pos.ne' hπ_pos.ne']
              change -1 * (-Real.log lam + Real.log (tentPDF x)) =
                Real.log lam - Real.log (tentPDF x)
              ring
            rw [harg, Real.exp_log (div_pos hlam_pos hπ_pos)]
          have hy_eq_deriv : tentPDF x * expDetectionDeriv 1 x y = lam := by
            rw [expDetectionDeriv_apply, hexp_y]; field_simp
          have hinv := invMarginalAttractiveness_eq_of_eq hd (Set.mem_univ x) hy_nn hlam_pos
            hy_eq_deriv
          change
            (1 - expDetection 1 x
              (invMarginalAttractiveness (expDetectionDeriv 1) tentPDF x lam)) * tentPDF x ≤ lam
          rw [hinv, expDetection_apply, hexp_y]
          have heq : (1 - (1 - lam / tentPDF x)) * tentPDF x = lam := by field_simp; ring
          exact heq.le
        · have hinv := invMarginalAttractiveness_eq_zero_of_gt hd (Set.mem_univ x)
            (hπ.nonneg (Set.mem_univ x)) hgt
          change
            (1 - expDetection 1 x
              (invMarginalAttractiveness (expDetectionDeriv 1) tentPDF x lam)) * tentPDF x ≤ lam
          rw [hinv, expDetection_apply]
          simp only [mul_zero, Real.exp_zero, sub_self, sub_zero, one_mul]
          simp only [expDetectionDeriv_apply, mul_zero, Real.exp_zero, mul_one] at hgt
          exact hgt.le
      · dsimp [g]; rw [Set.indicator_of_notMem hxS]
        have hx_abs : 1 < |x 0| := by by_contra! hle; exact hxS (abs_le.mp hle)
        have hpi0 : tentPDF x = 0 := by rw [tentPDF_apply]; exact max_eq_left (by linarith)
        have hgoal : (1 - expDetection 1 x
              (invMarginalAttractiveness (expDetectionDeriv 1) tentPDF x
                (invTotalEffort Set.univ volume (expDetectionDeriv 1) tentPDF (E T)))) *
              tentPDF x ≤ 0 := by rw [hpi0, mul_zero]
        exact hgoal
    have hZ_pos : 0 < posteriorDenom Set.univ volume (expDetection 1) tentPDF
        (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) tentPDF E) T :=
      posteriorDenom_stoneSearchPlan_pos MeasurableSet.univ hd hπ hmono hnn hT.le
    have hZ_le : posteriorDenom Set.univ volume (expDetection 1) tentPDF
        (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) tentPDF E) T ≤ 2 * lam := by
      rw [posteriorDenom_def, ← hg_eq]
      exact setIntegral_mono_on hf_int hg_int MeasurableSet.univ hpt
    calc (1 : ℝ) / 2 = lam / (2 * lam) := by field_simp
      _ ≤ lam / posteriorDenom Set.univ volume (expDetection 1) tentPDF
            (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) tentPDF E) T :=
          div_le_div_of_nonneg_left hlam_pos.le hZ_pos hZ_le
  refine ⟨volume_univ_fin1, hsupp_lt, hcont, hπ, tendsto_id, hlower, fun htend ↦ ?_⟩
  linarith [ge_of_tendsto htend
    (eventually_atTop.mpr ⟨1, fun T hT ↦ hlower T (zero_lt_one.trans_le hT)⟩)]

/-- Standard two-sided Laplace target probability density `(1 / 2) * exp (-|x 0|)` on
`EuclideanSpace ℝ (Fin 1)` with everywhere-positive support `{x | 0 < laplacePDF x} = Set.univ`. -/
noncomputable def laplacePDF (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2) * Real.exp (-|x 0|)

/-- Definitional unfolding of `laplacePDF`. -/
theorem laplacePDF_def (x : EuclideanSpace ℝ (Fin 1)) :
    laplacePDF x = (1 / 2) * Real.exp (-|x 0|) := rfl

/-- Evaluation of `laplacePDF`. -/
@[simp, grind =]
theorem laplacePDF_apply (x : EuclideanSpace ℝ (Fin 1)) :
    laplacePDF x = (1 / 2) * Real.exp (-|x 0|) := rfl

private theorem continuous_laplacePDF : Continuous laplacePDF :=
  continuous_fin1_comp (f := fun u : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-|u|)) (by fun_prop)

private theorem integral_exp_neg_abs_eq_two :
    ∫ u : ℝ, Real.exp (-|u|) = 2 := by
  have hIoi_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun u hu ↦ by rw [abs_of_pos hu]) measurableSet_Ioi
  have hIoi_val : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-|u|)) = 1 := by
    rw [← integral_exp_neg_Ioi_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos hu]
  have hmp : MeasurePreserving (Homeomorph.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : ((Homeomorph.neg ℝ) ⁻¹' Set.Ioi (0 : ℝ)) = Set.Iio 0 := by ext u; simp
  have hIio_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Set.Iio 0) := by
    have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun u : ℝ ↦ Real.exp (-u)) (s := Set.Ioi 0))
    rw [hpre] at hcomp
    have hint_neg : IntegrableOn (fun u : ℝ ↦ Real.exp u) (Set.Iio 0) :=
      (hcomp.mpr (integrableOn_exp_neg_Ioi 0)).congr_fun (fun u _ ↦ by simp) measurableSet_Iio
    exact hint_neg.congr_fun (fun u hu ↦ by rw [abs_of_neg hu, neg_neg]) measurableSet_Iio
  have hIio_val : (∫ u in Set.Iio (0 : ℝ), Real.exp (-|u|)) = 1 := by
    have heq : (∫ u in Set.Iio (0 : ℝ), Real.exp (-|u|)) = ∫ u in Set.Iio (0 : ℝ), Real.exp u :=
      setIntegral_congr_fun measurableSet_Iio fun u hu ↦ by rw [abs_of_neg hu, neg_neg]
    have hcomp := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0)
    rw [hpre] at hcomp
    have hsimp : (∫ x : ℝ in Set.Iio 0, Real.exp (-((Homeomorph.neg ℝ) x))) =
        ∫ u : ℝ in Set.Iio 0, Real.exp u :=
      setIntegral_congr_fun measurableSet_Iio fun u _ ↦ by simp
    rw [heq, ← hsimp, hcomp, integral_exp_neg_Ioi_zero]
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : ∫ u in Set.Iio (0 : ℝ) ∪ Set.Ioi 0, Real.exp (-|u|) = 2 := by
    rw [setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi_int, hIio_val, hIoi_val]
    norm_num
  have hae : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ, show (Set.Iio (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ)ᶜ = {0} by
      rw [Set.Iio_union_Ioi, compl_compl], measure_singleton]
  rwa [Measure.restrict_congr_set hae, setIntegral_univ] at hunion

private theorem isTargetPDF_laplacePDF : IsTargetPDF Set.univ volume laplacePDF := by
  refine IsTargetPDF.of_measurable continuous_laplacePDF.measurable
    (fun x _ ↦ by rw [laplacePDF_apply]; positivity) ?_
  rw [setIntegral_univ, ← volume_preserving_euclideanFin1Equiv.symm.integral_comp']
  have hcoord : (∫ u : ℝ, laplacePDF (euclideanFin1Equiv.symm u)) =
        (1 / 2 : ℝ) * ∫ u : ℝ, Real.exp (-|u|) := by
    simp only [laplacePDF_apply, euclideanFin1Equiv_symm_apply_zero, integral_const_mul]
  rw [hcoord, integral_exp_neg_abs_eq_two]
  norm_num

/-- Even when `volume {x ∈ X | 0 < π x} = ⊤`, if the cumulative effort budget `E` is bounded
rather than diverging to `∞` (here `E t = 1 - exp (-t)` on `laplacePDF`), `π_T x₀` stays bounded
away from `0` for all `T > 0`. -/
theorem counterexample_theorem_3_3_budget :
    let E : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
    let x₀ : EuclideanSpace ℝ (Fin 1) := euclideanFin1Equiv.symm 0
    volume {x : EuclideanSpace ℝ (Fin 1) | 0 < laplacePDF x} = ⊤ ∧
      ContinuousOn laplacePDF Set.univ ∧
      IsTargetPDF Set.univ volume laplacePDF ∧
      MonotoneOn E (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ E t) ∧
      (∃ c > 0, ∀ T > 0, c ≤ posteriorDensity Set.univ volume (expDetection 1) laplacePDF
          (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E) T x₀) ∧
      ¬ Tendsto
        (fun T ↦ posteriorDensity Set.univ volume (expDetection 1) laplacePDF
          (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E) T x₀)
        atTop (𝓝 0) := by
  intro E x₀
  have hπ := isTargetPDF_laplacePDF
  have hd := isRegularDetection_expDetection (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) zero_lt_one
  have hsupp : {x : EuclideanSpace ℝ (Fin 1) | 0 < laplacePDF x} = Set.univ := by
    ext x; simp [laplacePDF_apply, Real.exp_pos]
  have hmono : MonotoneOn E (Set.Ici 0) := by
    intro t₁ _ t₂ _ hle; dsimp [E]; linarith [Real.exp_le_exp.mpr (by linarith : -t₂ ≤ -t₁)]
  have hnn : ∀ t ≥ 0, 0 ≤ E t := by
    intro t ht; dsimp [E]; linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  let c₀ : ℝ := invTotalEffort Set.univ volume (expDetectionDeriv 1) laplacePDF 1
  have hc₀_pos : 0 < c₀ := invTotalEffort_pos MeasurableSet.univ hd hπ zero_lt_one
  let M : ℝ := invMarginalAttractiveness (expDetectionDeriv 1) laplacePDF x₀ c₀
  let c : ℝ := (1 / 2) * Real.exp (-M)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hlower : ∀ T > 0, c ≤ posteriorDensity Set.univ volume (expDetection 1) laplacePDF
          (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E) T x₀ := by
    intro T hT
    have hET_pos : 0 < E T := by
      dsimp [E]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -T < 0)]
    have hET_le : E T ≤ 1 := by dsimp [E]; linarith [Real.exp_pos (-T)]
    let lam : ℝ := invTotalEffort Set.univ volume (expDetectionDeriv 1) laplacePDF (E T)
    have hlam_pos : 0 < lam := invTotalEffort_pos MeasurableSet.univ hd hπ hET_pos
    have hc₀_le : c₀ ≤ lam :=
      (invTotalEffort_strictAntiOn MeasurableSet.univ hd hπ).antitoneOn hET_pos zero_lt_one
        hET_le
    have hplan_le :
        stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E x₀ T ≤ M := by
      rw [stoneSearchPlan_apply_pos hET_pos]
      exact invMarginalAttractiveness_antitoneOn hd (Set.mem_univ x₀) hc₀_pos hlam_pos hc₀_le
    have hZ_pos : 0 < posteriorDenom Set.univ volume (expDetection 1) laplacePDF
        (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E) T :=
      posteriorDenom_stoneSearchPlan_pos MeasurableSet.univ hd hπ hmono hnn hT.le
    have hZ_le : posteriorDenom Set.univ volume (expDetection 1) laplacePDF
        (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E) T ≤ 1 :=
      posteriorDenom_le_one MeasurableSet.univ hd hπ
        (stoneSearchPlan_isBudgetSearchPlan MeasurableSet.univ hd hπ hmono hnn).isSearchPlan hT.le
    rw [posteriorDensity_apply, expDetection_apply,
      show laplacePDF x₀ = 1 / 2 from by simp [x₀, laplacePDF_apply]]
    have hexp_ge : Real.exp (-M) ≤ Real.exp
        (-1 * stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E x₀ T) :=
      Real.exp_le_exp.mpr (by linarith)
    have hnum_ge : c ≤ (1 - (1 - Real.exp
          (-1 * stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E x₀ T))) *
          (1 / 2) := by
      dsimp [c]; linarith
    calc c = c / 1 := (div_one c).symm
      _ ≤ ((1 - (1 - Real.exp (-1 *
            stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E x₀ T))) *
            (1 / 2)) / 1 := div_le_div_of_nonneg_right hnum_ge zero_le_one
      _ ≤ ((1 - (1 - Real.exp (-1 *
            stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E x₀ T))) *
            (1 / 2)) / posteriorDenom Set.univ volume (expDetection 1) laplacePDF
              (stoneSearchPlan Set.univ volume (expDetectionDeriv 1) laplacePDF E) T :=
          div_le_div_of_nonneg_left (hc_pos.le.trans hnum_ge) hZ_pos hZ_le
  refine ⟨hsupp ▸ volume_univ_fin1, continuous_laplacePDF.continuousOn, hπ, hmono, hnn,
    ⟨c, hc_pos, hlower⟩, fun htend ↦ ?_⟩
  linarith [ge_of_tendsto htend
    (eventually_atTop.mpr ⟨1, fun T hT ↦ hlower T (zero_lt_one.trans_le hT)⟩)]

end Section3Counterexamples

end Papers.arxiv_2206_06450
