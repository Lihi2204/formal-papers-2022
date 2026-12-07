module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Hong, "On several properties of
   uniformly optimal search plans", arXiv:2206.06450 (v2), https://arxiv.org/abs/2206.06450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.OptimalSearch.Defs
public import PaperLib.Optimization.OptimalSearch.Stone
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Setup and Circular Normal Baseline for Uniformly Optimal Search Plans

Model setup and closed-form circular normal calculations for Liang Hong's
*"On several properties of uniformly optimal search plans"* (`arXiv:2206.06450v2`):

1. **Euclidean coordinate equivalences**: measure-preserving measurable equivalences
   `euclideanFin1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ` and
   `euclideanFin2Equiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ`.
2. **Euclidean Stone optimality specialization**: specialization of
   `Optimization.stoneSearchPlan_isUniformlyOptimal` (`stoneTheorem21_uniformlyOptimal`) and the
   positive-budget Lagrangian inverse formula (`stoneTheorem21_formula`) to measurable subsets
   `X : Set (EuclideanSpace ℝ (Fin n))` equipped with Lebesgue measure `volume`.
3. **Circular normal target with exponential detection**: closed-form expressions for the
   circular normal density `circularNormalPDF`, total effort `circularNormal_totalEffort_eq`,
   generalized inverse `circularNormal_invTotalEffort_eq`, uniformly optimal search plan
   `circularNormal_stoneSearchPlan_eq`, detection probability `circularNormal_detectionProb_eq`,
   posterior target density `circularNormal_posteriorDensity_eq`, and additional effort density
   `circularNormal_additionalEffort_eq`.

## Source correspondence

- **Section 2 (Model setup and Stone's characterization)**: `euclideanFin1Equiv`,
  `euclideanFin2Equiv`, `stoneTheorem21_uniformlyOptimal`, `stoneTheorem21_formula`.
- **Section 3 (Circular normal and exponential detection warmup)**: `circularNormalPDF`,
  `circularNormalH`, `circularNormalRadiusSq`, `isTargetPDF_circularNormalPDF`,
  `circularNormal_totalEffort_eq`, `circularNormal_totalEffort_eq_zero_of_gt`,
  `circularNormal_invTotalEffort_eq`, `circularNormal_stoneSearchPlan_eq`,
  `circularNormal_stoneSearchPlan_isUniformlyOptimal`, `circularNormal_detectionProb_eq`,
  `circularNormal_posteriorDenom_eq`, `circularNormal_posteriorDensity_eq`,
  `circularNormal_posteriorDensity_continuous`, `circularNormal_posteriorDensity_lt_plateau`,
  `circularNormal_posteriorDensity_le_plateau`, `circularNormal_additionalEffort_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2206_06450

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Euclidean measure-preserving coordinate equivalences -/

section EuclideanEquivs

/-- Canonical measure-preserving equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
def euclideanFin1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- Lebesgue volume preservation for `euclideanFin1Equiv`. -/
theorem volume_preserving_euclideanFin1Equiv :
    MeasurePreserving euclideanFin1Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- Coordinate evaluation of `euclideanFin1Equiv`. -/
@[simp]
theorem euclideanFin1Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFin1Equiv x = x 0 :=
  rfl

/-- Inverse coordinate evaluation of `euclideanFin1Equiv`. -/
@[simp]
theorem euclideanFin1Equiv_symm_apply_zero (t : ℝ) :
    (euclideanFin1Equiv.symm t) 0 = t :=
  rfl

/-- Canonical measure-preserving equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
def euclideanFin2Equiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

/-- Lebesgue volume preservation for `euclideanFin2Equiv`. -/
theorem volume_preserving_euclideanFin2Equiv :
    MeasurePreserving euclideanFin2Equiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Coordinate evaluation of `euclideanFin2Equiv`. -/
@[simp]
theorem euclideanFin2Equiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanFin2Equiv x = (x 0, x 1) :=
  rfl

/-- First inverse coordinate evaluation of `euclideanFin2Equiv`. -/
@[simp]
theorem euclideanFin2Equiv_symm_apply_zero (p : ℝ × ℝ) :
    (euclideanFin2Equiv.symm p) 0 = p.1 :=
  rfl

/-- Second inverse coordinate evaluation of `euclideanFin2Equiv`. -/
@[simp]
theorem euclideanFin2Equiv_symm_apply_one (p : ℝ × ℝ) :
    (euclideanFin2Equiv.symm p) 1 = p.2 :=
  rfl

end EuclideanEquivs

/-! ### 2. Stone's characterization on Euclidean spaces -/

section StoneEuclidean

/-- Stone's characterization of uniformly optimal search plans on a measurable subset `X` of
`EuclideanSpace ℝ (Fin n)` equipped with Lebesgue measure `volume`. -/
theorem stoneTheorem21_uniformlyOptimal {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {d dy : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hd : Optimization.IsRegularDetection X d dy) {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : Optimization.IsTargetPDF X volume π) {E : ℝ → ℝ}
    (hE_mono : MonotoneOn E (Set.Ici 0)) (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) :
    Optimization.IsUniformlyOptimal X volume d π E
      (Optimization.stoneSearchPlan X volume dy π E) :=
  Optimization.stoneSearchPlan_isUniformlyOptimal hX hd hπ hE_mono hE_nonneg

/-- Evaluation of the Stone search plan on `EuclideanSpace ℝ (Fin n)` at times `t` with
strictly positive effort budget `0 < E t`. -/
theorem stoneTheorem21_formula {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {dy : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {E : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 < E t) :
    Optimization.stoneSearchPlan X volume dy π E x t =
      Optimization.invMarginalAttractiveness dy π x
        (Optimization.invTotalEffort X volume dy π (E t)) :=
  Optimization.stoneSearchPlan_apply_pos ht

end StoneEuclidean

/-! ### 3. Circular normal target and exponential detection warmup -/

section CircularNormal

/-- Circular normal probability density function with scale parameter `σ` on `ℝ²`. -/
noncomputable def circularNormalPDF (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))

/-- Definitional unfolding of `circularNormalPDF`. -/
theorem circularNormalPDF_def (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circularNormalPDF σ x =
      (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- Evaluation of `circularNormalPDF`. -/
@[simp, grind =]
theorem circularNormalPDF_apply (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    circularNormalPDF σ x =
      (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- Pointwise nonnegativity of `circularNormalPDF`. -/
theorem circularNormalPDF_nonneg (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ circularNormalPDF σ x := by
  rw [circularNormalPDF_apply]
  positivity

/-- Characteristic search-rate constant `H = √(W * v / (π * σ²))` for circular normal search
with sweep width `W`, speed `v`, and scale `σ`. -/
noncomputable def circularNormalH (W v σ : ℝ) : ℝ :=
  Real.sqrt (W * v / (Real.pi * σ ^ 2))

/-- Definitional unfolding of `circularNormalH`. -/
theorem circularNormalH_def (W v σ : ℝ) :
    circularNormalH W v σ = Real.sqrt (W * v / (Real.pi * σ ^ 2)) :=
  rfl

/-- Squared search radius `R²(t) = 2 * σ² * H * √t` at time `t` for circular normal search. -/
noncomputable def circularNormalRadiusSq (W v σ t : ℝ) : ℝ :=
  2 * σ ^ 2 * circularNormalH W v σ * Real.sqrt t

/-- Definitional unfolding of `circularNormalRadiusSq`. -/
theorem circularNormalRadiusSq_def (W v σ t : ℝ) :
    circularNormalRadiusSq W v σ t = 2 * σ ^ 2 * circularNormalH W v σ * Real.sqrt t :=
  rfl

private theorem continuous_circularNormalPDF (σ : ℝ) : Continuous (circularNormalPDF σ) := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  unfold circularNormalPDF
  fun_prop

/-- For `σ > 0`, `circularNormalPDF σ` is a target probability density on `(Set.univ, volume)`. -/
theorem isTargetPDF_circularNormalPDF {σ : ℝ} (hσ : 0 < σ) :
    Optimization.IsTargetPDF Set.univ volume (circularNormalPDF σ) := by
  refine Optimization.IsTargetPDF.of_measurable (continuous_circularNormalPDF σ).measurable
    (fun x _ ↦ circularNormalPDF_nonneg σ x) ?_
  rw [setIntegral_univ]
  let c : ℝ := 1 / Real.sqrt (2 * Real.pi * σ ^ 2)
  let b : ℝ := 1 / (2 * σ ^ 2)
  let g : ℝ → ℝ := fun u ↦ c * Real.exp (-b * u ^ 2)
  have hb_pos : 0 < b := by positivity
  have hpiσ_pos : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hint_g : ∫ u : ℝ, g u = 1 := by
    dsimp [g]
    rw [integral_const_mul, integral_gaussian b]
    have hdiv : Real.pi / b = 2 * Real.pi * σ ^ 2 := by
      dsimp [b]
      field_simp
    rw [hdiv]
    dsimp [c]
    exact one_div_mul_cancel (Real.sqrt_ne_zero'.mpr hpiσ_pos)
  have hprod :
      ∫ x : EuclideanSpace ℝ (Fin 2), circularNormalPDF σ x =
        ∫ p : ℝ × ℝ, g p.1 * g p.2 := by
    rw [← volume_preserving_euclideanFin2Equiv.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [circularNormalPDF_apply, euclideanFin2Equiv_apply, g, c, b]
    have hsq : (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) =
        1 / (2 * Real.pi * σ ^ 2) := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hpiσ_pos.le]
    have hexp :
        Real.exp (-(1 / (2 * σ ^ 2)) * x 0 ^ 2) * Real.exp (-(1 / (2 * σ ^ 2)) * x 1 ^ 2) =
          Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))
        = ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * (1 / Real.sqrt (2 * Real.pi * σ ^ 2))) *
            (Real.exp (-(1 / (2 * σ ^ 2)) * x 0 ^ 2) *
              Real.exp (-(1 / (2 * σ ^ 2)) * x 1 ^ 2)) := by
          rw [hsq, hexp]
      _ = (1 / Real.sqrt (2 * Real.pi * σ ^ 2) * Real.exp (-(1 / (2 * σ ^ 2)) * x 0 ^ 2)) *
            (1 / Real.sqrt (2 * Real.pi * σ ^ 2) * Real.exp (-(1 / (2 * σ ^ 2)) * x 1 ^ 2)) := by
          ring
  have hmul : (∫ p : ℝ × ℝ, g p.1 * g p.2) = (∫ u : ℝ, g u) * ∫ v : ℝ, g v :=
    integral_prod_mul g g
  rw [hprod, hmul, hint_g, mul_one]

/-- When `1 / (2 * π * σ²) < lam`, the circular normal total effort vanishes. -/
theorem circularNormal_totalEffort_eq_zero_of_gt {σ lam : ℝ} (hσ : 0 < σ)
    (hgt : 1 / (2 * Real.pi * σ ^ 2) < lam) :
    Optimization.totalEffort Set.univ volume (Optimization.expDetectionDeriv 1)
        (circularNormalPDF σ) lam = 0 := by
  have hmax_pos : 0 < 1 / (2 * Real.pi * σ ^ 2) := by positivity
  have hlam_pos : 0 < lam := hmax_pos.trans hgt
  rw [Optimization.totalEffort_def, setIntegral_univ]
  have hzero :
      ∀ x : EuclideanSpace ℝ (Fin 2),
        Optimization.invMarginalAttractiveness (Optimization.expDetectionDeriv 1)
          (circularNormalPDF σ) x lam = 0 := by
    intro x
    rw [Optimization.invMarginalAttractiveness_expDetection zero_lt_one
      (circularNormalPDF_nonneg σ x) hlam_pos]
    refine ite_eq_right (not_le.mpr ?_)
    rw [one_mul, circularNormalPDF_apply]
    have hexp_le : Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    have hpdf_le :
        (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) ≤
          1 / (2 * Real.pi * σ ^ 2) :=
      mul_le_of_le_one_right hmax_pos.le hexp_le
    exact hpdf_le.trans_lt hgt
  simp_rw [hzero, integral_zero]

private theorem integral_Ioo_neg_pi_pi_one :
    ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    Real.volume_Ioo, sub_neg_eq_add, two_mul,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]

private theorem integral_polar_radial_quad {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L) :
    (∫ r in Set.Ioi (0 : ℝ),
        r * (if r ^ 2 ≤ 2 * σ ^ 2 * L then L - r ^ 2 / (2 * σ ^ 2) else 0)) =
      σ ^ 2 * L ^ 2 / 2 := by
  let R₀ : ℝ := Real.sqrt (2 * σ ^ 2 * L)
  have hR₀_nn : 0 ≤ R₀ := Real.sqrt_nonneg _
  have hR₀_sq : R₀ ^ 2 = 2 * σ ^ 2 * L := Real.sq_sqrt (by positivity)
  let h : ℝ → ℝ := fun r ↦ r * (L - r ^ 2 / (2 * σ ^ 2))
  have hcongr :
      (fun r : ℝ ↦ r * (if r ^ 2 ≤ 2 * σ ^ 2 * L then L - r ^ 2 / (2 * σ ^ 2) else 0)) =ᵐ[
        volume.restrict (Set.Ioi 0)]
        (Set.Iic R₀).indicator h := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    have hiff : r ^ 2 ≤ 2 * σ ^ 2 * L ↔ r ≤ R₀ := by
      rw [← hR₀_sq, sq_le_sq, abs_of_pos hr_pos, abs_of_nonneg hR₀_nn]
    dsimp only
    by_cases hr_le : r ≤ R₀
    · rw [ite_eq_left (hiff.mpr hr_le), Set.indicator_of_mem hr_le]
    · rw [ite_eq_right (fun hle ↦ hr_le (hiff.mp hle)), Set.indicator_of_notMem hr_le, mul_zero]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi,
    ← intervalIntegral.integral_of_le hR₀_nn]
  let F : ℝ → ℝ := fun r ↦ L / 2 * r ^ 2 - r ^ 4 / (8 * σ ^ 2)
  have hderiv : ∀ r ∈ Set.uIcc 0 R₀, HasDerivAt F (h r) r := by
    intro r _
    have hd1 : HasDerivAt (fun x : ℝ ↦ L / 2 * x ^ 2) (L / 2 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (L / 2)
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / (8 * σ ^ 2)) ((4 * r ^ 3) / (8 * σ ^ 2)) r := by
      simpa using (hasDerivAt_pow 4 r).div_const (8 * σ ^ 2)
    convert hd1.sub hd2 using 1
    dsimp [h]
    field_simp
    ring
  have hint : IntervalIntegrable h volume 0 R₀ :=
    (by dsimp [h]; fun_prop : Continuous h).intervalIntegrable 0 R₀
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by simp [F]
  have hFR₀ : F R₀ = σ ^ 2 * L ^ 2 / 2 := by
    dsimp [F]
    have hR₀_four : R₀ ^ 4 = (2 * σ ^ 2 * L) ^ 2 := by
      calc
        R₀ ^ 4 = (R₀ ^ 2) ^ 2 := by ring
        _ = (2 * σ ^ 2 * L) ^ 2 := by rw [hR₀_sq]
    rw [hR₀_sq, hR₀_four]
    field_simp
    ring
  rw [hFR₀, hF0, sub_zero]

/-- Closed-form total effort `Q(lam)` for the circular normal target density and unit-rate
exponential detection when `0 < lam ≤ 1 / (2 * π * σ²)`. -/
theorem circularNormal_totalEffort_eq {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hle : lam ≤ 1 / (2 * Real.pi * σ ^ 2)) :
    Optimization.totalEffort Set.univ volume (Optimization.expDetectionDeriv 1)
        (circularNormalPDF σ) lam =
      Real.pi * σ ^ 2 * (Real.log (1 / (2 * Real.pi * σ ^ 2 * lam))) ^ 2 := by
  let L : ℝ := Real.log (1 / (2 * Real.pi * σ ^ 2 * lam))
  have hprod_pos : 0 < 2 * Real.pi * σ ^ 2 * lam := by positivity
  have hprod_le : 2 * Real.pi * σ ^ 2 * lam ≤ 1 := by
    rw [le_div_iff₀' (by positivity : 0 < 2 * Real.pi * σ ^ 2)] at hle
    exact hle
  have hone_le : 1 ≤ 1 / (2 * Real.pi * σ ^ 2 * lam) := (one_le_div hprod_pos).mpr hprod_le
  have hL_nn : 0 ≤ L := Real.log_nonneg hone_le
  let g : ℝ → ℝ := fun u ↦ if u ≤ 2 * σ ^ 2 * L then L - u / (2 * σ ^ 2) else 0
  have hpoint :
      ∀ x : EuclideanSpace ℝ (Fin 2),
        Optimization.invMarginalAttractiveness (Optimization.expDetectionDeriv 1)
            (circularNormalPDF σ) x lam =
          g (x 0 ^ 2 + x 1 ^ 2) := by
    intro x
    rw [Optimization.invMarginalAttractiveness_expDetection zero_lt_one
      (circularNormalPDF_nonneg σ x) hlam]
    rw [one_mul, circularNormalPDF_apply]
    have hpdf_pos :
        0 < (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) := by
      positivity
    have hcond :
        (lam ≤ (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) ↔
          x 0 ^ 2 + x 1 ^ 2 ≤ 2 * σ ^ 2 * L := by
      rw [← Real.log_le_log_iff hlam hpdf_pos,
        Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hL_eq : L = -Real.log (2 * Real.pi * σ ^ 2) - Real.log lam := by
        dsimp [L]
        rw [one_div, Real.log_inv, Real.log_mul (by positivity) hlam.ne']
        ring
      rw [hL_eq, one_div, Real.log_inv]
      constructor <;> intro h
      · rw [neg_div] at h
        have h1 : (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) ≤
            -Real.log (2 * Real.pi * σ ^ 2) - Real.log lam := by linarith
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      · have h1 : (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) ≤
            -Real.log (2 * Real.pi * σ ^ 2) - Real.log lam := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        rw [neg_div]
        linarith
    dsimp [g]
    split_ifs with h1 h2 h2
    · rw [div_one, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      have hL_eq : L = -Real.log (2 * Real.pi * σ ^ 2) - Real.log lam := by
        dsimp [L]
        rw [one_div, Real.log_inv, Real.log_mul (by positivity) hlam.ne']
        ring
      rw [hL_eq, one_div, Real.log_inv]
      ring
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · rfl
  rw [Optimization.totalEffort_def, setIntegral_univ]
  simp_rw [hpoint]
  have hequiv :
      (∫ x : EuclideanSpace ℝ (Fin 2), g (x 0 ^ 2 + x 1 ^ 2)) =
        ∫ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2) := by
    rw [← volume_preserving_euclideanFin2Equiv.integral_comp']
    rfl
  rw [hequiv, ← integral_comp_polarCoord_symm]
  have hpolar :
      (∫ p in polarCoord.target, p.1 • g ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
        (∫ r in Set.Ioi (0 : ℝ),
          r * (if r ^ 2 ≤ 2 * σ ^ 2 * L then L - r ^ 2 / (2 * σ ^ 2) else 0)) *
        ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    trans
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (p.1 * (if p.1 ^ 2 ≤ 2 * σ ^ 2 * L then L - p.1 ^ 2 / (2 * σ ^ 2) else 0)) * (1 : ℝ))
    · rw [polarCoord_target]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ ↦ ?_
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
      have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        calc
          (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = p.1 ^ 2 := mul_one _
      rw [htrig]
    · exact setIntegral_prod_mul
        (fun r : ℝ ↦ r * (if r ^ 2 ≤ 2 * σ ^ 2 * L then L - r ^ 2 / (2 * σ ^ 2) else 0))
        (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
  rw [hpolar, integral_polar_radial_quad hσ hL_nn, integral_Ioo_neg_pi_pi_one]
  dsimp [L]
  ring

/-- Closed-form generalized inverse `Q⁻¹(B)` for the circular normal target density and unit-rate
exponential detection when `0 < B`. -/
theorem circularNormal_invTotalEffort_eq {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    Optimization.invTotalEffort Set.univ volume (Optimization.expDetectionDeriv 1)
        (circularNormalPDF σ) B =
      (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-Real.sqrt (B / (Real.pi * σ ^ 2))) := by
  let lam : ℝ := (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-Real.sqrt (B / (Real.pi * σ ^ 2)))
  have hlam_pos : 0 < lam := by positivity
  have hlam_le : lam ≤ 1 / (2 * Real.pi * σ ^ 2) := by
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hQ :
      Optimization.totalEffort Set.univ volume (Optimization.expDetectionDeriv 1)
          (circularNormalPDF σ) lam = B := by
    rw [circularNormal_totalEffort_eq hσ hlam_pos hlam_le]
    have harg :
        1 / (2 * Real.pi * σ ^ 2 * lam) = Real.exp (Real.sqrt (B / (Real.pi * σ ^ 2))) := by
      dsimp [lam]
      have h1 :
          2 * Real.pi * σ ^ 2 *
              ((1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-Real.sqrt (B / (Real.pi * σ ^ 2)))) =
            Real.exp (-Real.sqrt (B / (Real.pi * σ ^ 2))) := by
        field_simp
      rw [h1, one_div, Real.exp_neg, inv_inv]
    rw [harg, Real.log_exp, Real.sq_sqrt (by positivity)]
    field_simp
  exact Optimization.invTotalEffort_eq_of_eq MeasurableSet.univ
    (Optimization.isRegularDetection_expDetection Set.univ zero_lt_one)
    (isTargetPDF_circularNormalPDF hσ) hlam_pos hB hQ

/-- Closed-form Stone uniformly optimal search plan for the circular normal target density,
unit-rate exponential detection, and linear effort budget `E(t) = W * v * t`. -/
theorem circularNormal_stoneSearchPlan_eq {σ W v T : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) (hT : 0 ≤ T) (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
        (circularNormalPDF σ) (fun t ↦ W * v * t) x T =
      if x 0 ^ 2 + x 1 ^ 2 ≤ circularNormalRadiusSq W v σ T then
        circularNormalH W v σ * Real.sqrt T - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)
      else 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · rw [Optimization.stoneSearchPlan_apply_nonpos (by simp)]
    simp only [circularNormalRadiusSq_def, Real.sqrt_zero, mul_zero]
    split_ifs with hle
    · have hsum_zero : x 0 ^ 2 + x 1 ^ 2 = 0 :=
        le_antisymm hle (by positivity)
      rw [hsum_zero]
      ring
    · rfl
  · have hB_pos : 0 < W * v * T := by positivity
    rw [stoneTheorem21_formula hB_pos, circularNormal_invTotalEffort_eq hσ hB_pos]
    have hsqrt_eq :
        Real.sqrt (W * v * T / (Real.pi * σ ^ 2)) = circularNormalH W v σ * Real.sqrt T := by
      rw [circularNormalH_def, ← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    rw [hsqrt_eq]
    let lam : ℝ :=
      (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(circularNormalH W v σ * Real.sqrt T))
    have hlam_pos : 0 < lam := by positivity
    change
      Optimization.invMarginalAttractiveness (Optimization.expDetectionDeriv 1)
          (circularNormalPDF σ) x lam = _
    rw [Optimization.invMarginalAttractiveness_expDetection zero_lt_one
      (circularNormalPDF_nonneg σ x) hlam_pos]
    rw [one_mul, circularNormalPDF_apply]
    have hpdf_pos :
        0 < (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) := by
      positivity
    have hcond :
        (lam ≤ (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) ↔
          x 0 ^ 2 + x 1 ^ 2 ≤ circularNormalRadiusSq W v σ T := by
      dsimp [lam]
      rw [mul_le_mul_iff_right₀ (by positivity : 0 < 1 / (2 * Real.pi * σ ^ 2)),
        Real.exp_le_exp, circularNormalRadiusSq_def]
      constructor <;> intro h
      · rw [neg_div] at h
        have h1 : (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) ≤
            circularNormalH W v σ * Real.sqrt T := by linarith
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      · have h1 : (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) ≤
            circularNormalH W v σ * Real.sqrt T := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        rw [neg_div]
        linarith
    split_ifs with h1 h2 h2
    · rw [div_one]
      dsimp [lam]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
      ring
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · rfl

/-- Uniform optimality of the Stone search plan for the circular normal target density, unit-rate
exponential detection, and linear effort budget `E(t) = W * v * t`. -/
theorem circularNormal_stoneSearchPlan_isUniformlyOptimal {σ W v : ℝ} (hσ : 0 < σ)
    (hW : 0 < W) (hv : 0 < v) :
    Optimization.IsUniformlyOptimal Set.univ volume (Optimization.expDetection 1)
      (circularNormalPDF σ) (fun t ↦ W * v * t)
      (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
        (circularNormalPDF σ) (fun t ↦ W * v * t)) := by
  refine stoneTheorem21_uniformlyOptimal MeasurableSet.univ
    (Optimization.isRegularDetection_expDetection Set.univ zero_lt_one)
    (isTargetPDF_circularNormalPDF hσ) ?_ (fun t ht ↦ by positivity)
  intro t₁ _ t₂ _ hle
  dsimp only
  gcongr

private theorem integral_polar_radial_tail {σ R : ℝ} (hσ : 0 < σ) :
    (∫ r in Set.Ioi R, r * Real.exp (-r ^ 2 / (2 * σ ^ 2))) =
      σ ^ 2 * Real.exp (-R ^ 2 / (2 * σ ^ 2)) := by
  let F : ℝ → ℝ := fun r ↦ -σ ^ 2 * Real.exp (-r ^ 2 / (2 * σ ^ 2))
  let f' : ℝ → ℝ := fun r ↦ r * Real.exp (-r ^ 2 / (2 * σ ^ 2))
  have hderiv : ∀ r ∈ Set.Ici R, HasDerivAt F (f' r) r := by
    intro r _
    have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * σ ^ 2)) (-(2 * r) / (2 * σ ^ 2)) r := by
      simpa using (hasDerivAt_pow 2 r).neg.div_const (2 * σ ^ 2)
    convert harg.exp.const_mul (-σ ^ 2) using 1
    dsimp [f']
    field_simp
  have hint : IntegrableOn f' (Set.Ioi R) := by
    have hbase : Integrable (fun r : ℝ ↦ r * Real.exp (-(1 / (2 * σ ^ 2)) * r ^ 2)) :=
      integrable_mul_exp_neg_mul_sq (by positivity)
    refine hbase.integrableOn.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
    dsimp [f']
    ring_nf
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun r : ℝ ↦ -(1 / (2 * σ ^ 2)) * r ^ 2) atTop atBot :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) := by
      have hfun : (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2))) =
          fun r : ℝ ↦ Real.exp (-(1 / (2 * σ ^ 2)) * r ^ 2) := by
        ext r
        ring_nf
      rw [hfun]
      exact Real.tendsto_exp_atBot.comp hlin
    simpa [F] using (tendsto_const_nhds (x := -σ ^ 2)).mul hexp
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend, zero_sub]
  dsimp [F]
  ring

/-- Closed-form detection probability `P[φ⋆(·, T)]` at time `T ≥ 0` for the circular normal
target density, unit-rate exponential detection, and linear effort budget `E(t) = W * v * t`. -/
theorem circularNormal_detectionProb_eq {σ W v T : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) (hT : 0 ≤ T) :
    Optimization.detectionProb Set.univ volume (Optimization.expDetection 1)
        (circularNormalPDF σ)
        (fun x ↦ Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          (circularNormalPDF σ) (fun t ↦ W * v * t) x T) =
      1 - (1 + circularNormalH W v σ * Real.sqrt T) *
        Real.exp (-circularNormalH W v σ * Real.sqrt T) := by
  let E : ℝ → ℝ := fun t ↦ W * v * t
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
      (circularNormalPDF σ) E
  have hd :
      Optimization.IsRegularDetection (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (Optimization.expDetection 1) (Optimization.expDetectionDeriv 1) :=
    Optimization.isRegularDetection_expDetection Set.univ zero_lt_one
  have hπ : Optimization.IsTargetPDF Set.univ volume (circularNormalPDF σ) :=
    isTargetPDF_circularNormalPDF hσ
  have hE_mono : MonotoneOn E (Set.Ici 0) := by
    intro t₁ _ t₂ _ hle
    dsimp [E]
    gcongr
  have hE_nonneg : ∀ t ≥ 0, 0 ≤ E t := fun t ht ↦ by dsimp [E]; positivity
  have hbudget :=
    Optimization.stoneSearchPlan_isBudgetSearchPlan MeasurableSet.univ hd hπ hE_mono hE_nonneg
  have halloc := hbudget.isSearchPlan.isAllocation hT
  have hsub := Optimization.one_sub_detectionProb_eq MeasurableSet.univ hd hπ halloc
  let H : ℝ := circularNormalH W v σ
  let Rsq : ℝ := circularNormalRadiusSq W v σ T
  have hH_nn : 0 ≤ H := Real.sqrt_nonneg _
  have hRsq_nn : 0 ≤ Rsq := by
    dsimp [Rsq, circularNormalRadiusSq]
    positivity
  let R : ℝ := Real.sqrt Rsq
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = Rsq := Real.sq_sqrt hRsq_nn
  have hRsq_div : Rsq / (2 * σ ^ 2) = H * Real.sqrt T := by
    dsimp [Rsq, circularNormalRadiusSq, H]
    field_simp
  let g : ℝ → ℝ := fun u ↦
    (1 / (2 * Real.pi * σ ^ 2)) *
      (if u ≤ Rsq then Real.exp (-H * Real.sqrt T) else Real.exp (-u / (2 * σ ^ 2)))
  have hpoint :
      ∀ x : EuclideanSpace ℝ (Fin 2),
        (1 - Optimization.expDetection 1 x (φ x T)) * circularNormalPDF σ x =
          g (x 0 ^ 2 + x 1 ^ 2) := by
    intro x
    dsimp [φ, E, g]
    rw [circularNormal_stoneSearchPlan_eq hσ hW hv hT x, Optimization.expDetection_apply]
    split_ifs
    · have hexp :
          (1 - (1 - Real.exp (-1 * (H * Real.sqrt T - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))))) *
              ((1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) =
            (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-H * Real.sqrt T) := by
        have h1 :
            Real.exp (-1 * (H * Real.sqrt T - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) *
                Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) =
              Real.exp (-H * Real.sqrt T) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          (1 - (1 - Real.exp (-1 * (H * Real.sqrt T - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))))) *
              ((1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)))
            = (1 / (2 * Real.pi * σ ^ 2)) *
                (Real.exp (-1 * (H * Real.sqrt T - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) *
                  Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) := by ring
          _ = (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-H * Real.sqrt T) := by rw [h1]
      exact hexp
    · simp only [mul_zero, Real.exp_zero, sub_self, sub_zero, one_mul]
  have hint_eq :
      (∫ x in (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
          (1 - Optimization.expDetection 1 x (φ x T)) * circularNormalPDF σ x) =
        (1 + H * Real.sqrt T) * Real.exp (-H * Real.sqrt T) := by
    rw [setIntegral_univ]
    simp_rw [hpoint]
    have hequiv :
        (∫ x : EuclideanSpace ℝ (Fin 2), g (x 0 ^ 2 + x 1 ^ 2)) =
          ∫ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2) := by
      rw [← volume_preserving_euclideanFin2Equiv.integral_comp']
      rfl
    rw [hequiv, ← integral_comp_polarCoord_symm]
    let rad : ℝ → ℝ := fun r ↦
      if r ≤ R then r * Real.exp (-H * Real.sqrt T) else r * Real.exp (-r ^ 2 / (2 * σ ^ 2))
    have hpolar :
        (∫ p in polarCoord.target,
            p.1 • g ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
          (1 / (2 * Real.pi * σ ^ 2)) *
            ((∫ r in Set.Ioi (0 : ℝ), rad r) *
              ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      have hprod_eq :
          (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, rad p.1 * (1 : ℝ)) =
            (∫ r in Set.Ioi (0 : ℝ), rad r) *
              ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) :=
        setIntegral_prod_mul rad (fun _ : ℝ ↦ (1 : ℝ))
          (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
      rw [← hprod_eq, ← integral_const_mul, polarCoord_target]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hr_pos : 0 < p.1 := hp.1
      simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
      have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        calc
          (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = p.1 ^ 2 := mul_one _
      rw [htrig]
      have hiff : p.1 ^ 2 ≤ Rsq ↔ p.1 ≤ R := by
        rw [← hR_sq, sq_le_sq, abs_of_pos hr_pos, abs_of_nonneg hR_nn]
      dsimp [g, rad]
      split_ifs with h1 h2 h2
      · ring
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · ring
    have hint_Ioc :
        IntegrableOn rad (Set.Ioc 0 R) := by
      have hcont : ContinuousOn (fun r : ℝ ↦ r * Real.exp (-H * Real.sqrt T)) (Set.Icc 0 R) :=
        (by fun_prop : Continuous fun r : ℝ ↦ r * Real.exp (-H * Real.sqrt T)).continuousOn
      refine (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun r hr ↦ ?_) measurableSet_Ioc
      dsimp [rad]
      exact (ite_eq_left hr.2).symm
    have hint_Ioi :
        IntegrableOn rad (Set.Ioi R) := by
      have hbase : Integrable (fun r : ℝ ↦ r * Real.exp (-(1 / (2 * σ ^ 2)) * r ^ 2)) :=
        integrable_mul_exp_neg_mul_sq (by positivity)
      refine hbase.integrableOn.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
      dsimp [rad]
      rw [ite_eq_right (not_le.mpr hr)]
      ring_nf
    have hsplit :
        (∫ r in Set.Ioi (0 : ℝ), rad r) =
          (∫ r in Set.Ioc 0 R, rad r) + (∫ r in Set.Ioi R, rad r) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hR_nn]
      exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi
    have hval_Ioc :
        (∫ r in Set.Ioc 0 R, rad r) = R ^ 2 / 2 * Real.exp (-H * Real.sqrt T) := by
      have hcongr :
          Set.EqOn rad (fun r : ℝ ↦ r * Real.exp (-H * Real.sqrt T)) (Set.Ioc 0 R) :=
        fun r hr ↦ ite_eq_left hr.2
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le hR_nn]
      let F : ℝ → ℝ := fun r ↦ r ^ 2 / 2 * Real.exp (-H * Real.sqrt T)
      have hderiv :
          ∀ r ∈ Set.uIcc 0 R, HasDerivAt F (r * Real.exp (-H * Real.sqrt T)) r := by
        intro r _
        convert ((hasDerivAt_pow 2 r).div_const 2).mul_const (Real.exp (-H * Real.sqrt T)) using 1
        ring
      have hint_int : IntervalIntegrable (fun r : ℝ ↦ r * Real.exp (-H * Real.sqrt T)) volume 0 R :=
        (by fun_prop : Continuous fun r : ℝ ↦ r * Real.exp (-H * Real.sqrt T)).intervalIntegrable
          0 R
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
      simp [F]
    have hval_Ioi :
        (∫ r in Set.Ioi R, rad r) = σ ^ 2 * Real.exp (-R ^ 2 / (2 * σ ^ 2)) := by
      have hcongr :
          Set.EqOn rad (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / (2 * σ ^ 2))) (Set.Ioi R) :=
        fun r hr ↦ ite_eq_right (not_le.mpr hr)
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
      exact integral_polar_radial_tail hσ
    rw [hpolar, hsplit, hval_Ioc, hval_Ioi, hR_sq, neg_div, hRsq_div, integral_Ioo_neg_pi_pi_one]
    have hRsq_mul : Rsq / 2 = σ ^ 2 * (H * Real.sqrt T) := by
      dsimp [Rsq, circularNormalRadiusSq]
      ring
    rw [hRsq_mul]
    field_simp
    ring
  change 1 - Optimization.detectionProb Set.univ volume (Optimization.expDetection 1)
      (circularNormalPDF σ) (fun x ↦ φ x T) = _ at hsub
  rw [hint_eq] at hsub
  change Optimization.detectionProb Set.univ volume (Optimization.expDetection 1)
      (circularNormalPDF σ) (fun x ↦ φ x T) = _
  linarith

/-- Closed-form non-detection denominator `Z_T` at time `T ≥ 0` for the circular normal target
density, unit-rate exponential detection, and linear effort budget `E(t) = W * v * t`. -/
theorem circularNormal_posteriorDenom_eq {σ W v T : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) (hT : 0 ≤ T) :
    Optimization.posteriorDenom Set.univ volume (Optimization.expDetection 1)
        (circularNormalPDF σ)
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          (circularNormalPDF σ) (fun t ↦ W * v * t))
        T =
      (1 + circularNormalH W v σ * Real.sqrt T) *
        Real.exp (-circularNormalH W v σ * Real.sqrt T) := by
  let E : ℝ → ℝ := fun t ↦ W * v * t
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
      (circularNormalPDF σ) E
  have hd :
      Optimization.IsRegularDetection (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (Optimization.expDetection 1) (Optimization.expDetectionDeriv 1) :=
    Optimization.isRegularDetection_expDetection Set.univ zero_lt_one
  have hπ : Optimization.IsTargetPDF Set.univ volume (circularNormalPDF σ) :=
    isTargetPDF_circularNormalPDF hσ
  have hE_mono : MonotoneOn E (Set.Ici 0) := by
    intro t₁ _ t₂ _ hle
    dsimp [E]
    gcongr
  have hE_nonneg : ∀ t ≥ 0, 0 ≤ E t := fun t ht ↦ by dsimp [E]; positivity
  have hbudget :=
    Optimization.stoneSearchPlan_isBudgetSearchPlan MeasurableSet.univ hd hπ hE_mono hE_nonneg
  change Optimization.posteriorDenom Set.univ volume (Optimization.expDetection 1)
      (circularNormalPDF σ) φ T = _
  rw [Optimization.posteriorDenom_eq_one_sub MeasurableSet.univ hd hπ hbudget.isSearchPlan hT]
  dsimp [φ, E]
  rw [circularNormal_detectionProb_eq hσ hW hv hT]
  ring

/-- Closed-form Bayesian posterior target density `π_T(x)` given non-detection by time `T ≥ 0`
for the circular normal target density, unit-rate exponential detection, and linear effort budget
`E(t) = W * v * t`. -/
theorem circularNormal_posteriorDensity_eq {σ W v T : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) (hT : 0 ≤ T) (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1)
        (circularNormalPDF σ)
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          (circularNormalPDF σ) (fun t ↦ W * v * t))
        T x =
      if x 0 ^ 2 + x 1 ^ 2 ≤ circularNormalRadiusSq W v σ T then
        1 / (2 * Real.pi * σ ^ 2 * (1 + circularNormalH W v σ * Real.sqrt T))
      else
        Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) + circularNormalH W v σ * Real.sqrt T) /
          (2 * Real.pi * σ ^ 2 * (1 + circularNormalH W v σ * Real.sqrt T)) := by
  rw [Optimization.posteriorDensity_apply, circularNormal_posteriorDenom_eq hσ hW hv hT,
    circularNormal_stoneSearchPlan_eq hσ hW hv hT x, Optimization.expDetection_apply,
    circularNormalPDF_apply]
  let H : ℝ := circularNormalH W v σ
  change
    ((1 - (1 - Real.exp (-1 * (if x 0 ^ 2 + x 1 ^ 2 ≤ circularNormalRadiusSq W v σ T then
        H * Real.sqrt T - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) else 0)))) *
      ((1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)))) /
      ((1 + H * Real.sqrt T) * Real.exp (-H * Real.sqrt T)) =
    if x 0 ^ 2 + x 1 ^ 2 ≤ circularNormalRadiusSq W v σ T then
      1 / (2 * Real.pi * σ ^ 2 * (1 + H * Real.sqrt T))
    else
      Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) + H * Real.sqrt T) /
        (2 * Real.pi * σ ^ 2 * (1 + H * Real.sqrt T))
  have hexp_ne : Real.exp (-H * Real.sqrt T) ≠ 0 := (Real.exp_pos _).ne'
  split_ifs
  · have h1 :
        Real.exp (-1 * (H * Real.sqrt T - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) *
            Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) =
          Real.exp (-H * Real.sqrt T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      ((1 - (1 - Real.exp (-1 * (H * Real.sqrt T - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))))) *
          ((1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)))) /
          ((1 + H * Real.sqrt T) * Real.exp (-H * Real.sqrt T))
        = ((1 / (2 * Real.pi * σ ^ 2)) *
            (Real.exp (-1 * (H * Real.sqrt T - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2))) *
              Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)))) /
            ((1 + H * Real.sqrt T) * Real.exp (-H * Real.sqrt T)) := by ring
      _ = ((1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-H * Real.sqrt T)) /
            ((1 + H * Real.sqrt T) * Real.exp (-H * Real.sqrt T)) := by rw [h1]
      _ = 1 / (2 * Real.pi * σ ^ 2 * (1 + H * Real.sqrt T)) := by
          field_simp
  · simp only [mul_zero, Real.exp_zero, sub_self, sub_zero, one_mul]
    have hdiv :
        Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) / Real.exp (-H * Real.sqrt T) =
          Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) + H * Real.sqrt T) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← hdiv]
    field_simp

/-- Continuity of the circular normal posterior target density `π_T` on `ℝ²` for `T ≥ 0`. -/
theorem circularNormal_posteriorDensity_continuous {σ W v T : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) (hT : 0 ≤ T) :
    Continuous (Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1)
      (circularNormalPDF σ)
      (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
        (circularNormalPDF σ) (fun t ↦ W * v * t))
      T) := by
  have hfun :
      Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1)
          (circularNormalPDF σ)
          (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
            (circularNormalPDF σ) (fun t ↦ W * v * t))
          T =
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          if x 0 ^ 2 + x 1 ^ 2 ≤ circularNormalRadiusSq W v σ T then
            1 / (2 * Real.pi * σ ^ 2 * (1 + circularNormalH W v σ * Real.sqrt T))
          else
            Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) + circularNormalH W v σ * Real.sqrt T) /
              (2 * Real.pi * σ ^ 2 * (1 + circularNormalH W v σ * Real.sqrt T)) :=
    funext (circularNormal_posteriorDensity_eq hσ hW hv hT)
  rw [hfun]
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine Continuous.if_le continuous_const (by fun_prop) (by fun_prop) continuous_const
    fun x hx ↦ ?_
  have hexp_zero :
      -(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) + circularNormalH W v σ * Real.sqrt T = 0 := by
    rw [hx, circularNormalRadiusSq_def]
    field_simp
    ring
  rw [hexp_zero, Real.exp_zero]

/-- Outside the searched disk (`R²(T) < x₀² + x₁²`), the circular normal posterior target density
`π_T(x)` is strictly bounded above by its interior plateau value
`1 / (2 * π * σ² * (1 + H * √T))`. -/
theorem circularNormal_posteriorDensity_lt_plateau {σ W v T : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) (hT : 0 ≤ T) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : circularNormalRadiusSq W v σ T < x 0 ^ 2 + x 1 ^ 2) :
    Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1)
        (circularNormalPDF σ)
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          (circularNormalPDF σ) (fun t ↦ W * v * t))
        T x <
      1 / (2 * Real.pi * σ ^ 2 * (1 + circularNormalH W v σ * Real.sqrt T)) := by
  rw [circularNormal_posteriorDensity_eq hσ hW hv hT x, ite_eq_right (not_le.mpr hx)]
  have hH_nn : 0 ≤ circularNormalH W v σ := Real.sqrt_nonneg _
  have hdenom_pos : 0 < 2 * Real.pi * σ ^ 2 * (1 + circularNormalH W v σ * Real.sqrt T) := by
    positivity
  refine div_lt_div_of_pos_right ?_ hdenom_pos
  rw [Real.exp_lt_one_iff]
  have hdiv :
      circularNormalH W v σ * Real.sqrt T < (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [circularNormalRadiusSq_def] at hx
    linarith
  rw [neg_div]
  linarith

/-- Global upper bound on the circular normal posterior target density `π_T(x)` by its interior
plateau value `1 / (2 * π * σ² * (1 + H * √T))` for `T ≥ 0`. -/
theorem circularNormal_posteriorDensity_le_plateau {σ W v T : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) (hT : 0 ≤ T) (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.posteriorDensity Set.univ volume (Optimization.expDetection 1)
        (circularNormalPDF σ)
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          (circularNormalPDF σ) (fun t ↦ W * v * t))
        T x ≤
      1 / (2 * Real.pi * σ ^ 2 * (1 + circularNormalH W v σ * Real.sqrt T)) := by
  rcases le_or_gt (x 0 ^ 2 + x 1 ^ 2) (circularNormalRadiusSq W v σ T) with hx | hx
  · rw [circularNormal_posteriorDensity_eq hσ hW hv hT x, ite_eq_left hx]
  · exact (circularNormal_posteriorDensity_lt_plateau hσ hW hv hT hx).le

/-- Closed-form additional effort density `φ⋆_T(x, t)` accumulated over `[T, T + t]` for
`0 ≤ T` and `0 ≤ t` under the circular normal target density, unit-rate exponential detection, and
linear effort budget `E(s) = W * v * s`. -/
theorem circularNormal_additionalEffort_eq {σ W v T t : ℝ} (hσ : 0 < σ) (hW : 0 < W)
    (hv : 0 < v) (hT : 0 ≤ T) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.additionalEffort
        (Optimization.stoneSearchPlan Set.univ volume (Optimization.expDetectionDeriv 1)
          (circularNormalPDF σ) (fun s ↦ W * v * s))
        T t x =
      if x 0 ^ 2 + x 1 ^ 2 ≤ circularNormalRadiusSq W v σ T then
        circularNormalH W v σ * (Real.sqrt (T + t) - Real.sqrt T)
      else if x 0 ^ 2 + x 1 ^ 2 ≤ circularNormalRadiusSq W v σ (T + t) then
        circularNormalH W v σ * Real.sqrt (T + t) - (x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)
      else 0 := by
  have hTt : 0 ≤ T + t := add_nonneg hT ht
  rw [Optimization.additionalEffort_apply,
    circularNormal_stoneSearchPlan_eq hσ hW hv hTt x,
    circularNormal_stoneSearchPlan_eq hσ hW hv hT x]
  have hR_mono : circularNormalRadiusSq W v σ T ≤ circularNormalRadiusSq W v σ (T + t) := by
    rw [circularNormalRadiusSq_def, circularNormalRadiusSq_def]
    have hH_nn : 0 ≤ circularNormalH W v σ := Real.sqrt_nonneg _
    have hsqrt_le : Real.sqrt T ≤ Real.sqrt (T + t) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right ht)
    gcongr
  split_ifs with h1 h2 h2
  · ring
  · ring
  · exact absurd (h2.trans hR_mono) h1
  · ring

end CircularNormal

end Papers.arxiv_2206_06450
