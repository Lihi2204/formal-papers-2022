module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ninh Pham, Tao Liu, "Falconn++: A
   Locality-sensitive Filtering Approach for Approximate Nearest Neighbor Search",
   arXiv:2206.01382, https://arxiv.org/abs/2206.01382. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_01382.GaussianTail
public import Mathlib.Probability.CDF

import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Relations

/-!
# Extreme Order Statistics, Lemma 2 (CEOs), and Unconditioned Filtering (`arXiv:2206.01382`)

This module proves the extreme-value concentration of `max_{i : Fin D} |⟪q, r i⟫|` for `D` i.i.d.
standard Gaussian vectors `r i ∼ stdGaussian E`, together with:

* **Tail bounds and concentration of `maxAbsInner`**:
  - Upper tail `measureReal_maxAbsInner_ge_le` and `measureReal_maxAbsInner_ge_sqrt_two_log_le`.
  - Lower tail `measureReal_maxAbsInner_le_le`, super-polynomial lower-tail decay
    `eventually_measureReal_maxAbsInner_le_rpow_neg` below `θ * √(2 ln D)` (`0 ≤ θ < 1`), and
    concentration in probability `tendsto_measureReal_abs_maxAbsInner_sub_sqrt_two_log`
    (`maxAbsInner - √(2 ln D) → 0` in probability).
* **Exact finite-`D` orthogonal decomposition & independence
  (`crossPolytopeMeasure_map_maxAbsInner_and_orth`)**:
  for any `x : E` and unit `q : E`, `⟪x, h_D(q)⟫ = ⟪x, q⟫ * maxAbsInner hD r q + U`, where
  `U ∼ N(0, ‖x‖ ^ 2 - ⟪x, q⟫ ^ 2)` is exact and independent of `maxAbsInner hD r q`.
* **Lemma 2 (`lm:CEOs`, `eq:CEOs`, Section 2.3 & Section 3.4 general inner product)**:
  - Exact expectation linearity and strict inner-product order preservation
    (`ceos_expectation_eq`, `ceos_expectation_lt_iff`).
  - Convergence in distribution (`ceos_asymptotic_cdf`, `ceos_asymptotic_cdf_unit`):
    `⟪x, h_D(q)⟫ - ⟪x, q⟫ * √(2 ln D) →ᵈ N(0, ‖x‖ ^ 2 - ⟪x, q⟫ ^ 2)` as `D → ∞`.
* **Unconditioned CEOs filtering asymptotics**:
  for the actual `D` i.i.d. Gaussian vectors without conditioning on bucket collision
  `h_D(x) = h_D(q)`, close points survive threshold `t(r, D)` with limiting probability `1 / 2`
  (at distance `r`) or `1` (at distance `< r`), while far points at distance `≥ c * r` survive
  with probability at most `D ^ (-((1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1)) + ε)`.
-/

public section

namespace Papers.arxiv_2206_01382

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped NNReal ENNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Coordinate Projection Laws and Tails of `maxAbsInner` -/

section CoordinateLaws

/-- Under `crossPolytopeMeasure E D`, the `i`-th coordinate projection `r ↦ ⟪u, r i⟫` has law
`gaussianReal 0 (‖u‖₊ ^ 2)`. -/
theorem hasLaw_inner_crossPolytopeMeasure {D : ℕ} (i : Fin D) (u : E) :
    HasLaw (fun r : Fin D → E ↦ ⟪u, r i⟫) (gaussianReal 0 (‖u‖₊ ^ 2))
      (crossPolytopeMeasure E D) where
  aemeasurable :=
    ((continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply i)).aemeasurable
  map_eq := by
    have heval : (crossPolytopeMeasure E D).map (fun r : Fin D → E ↦ r i) = stdGaussian E :=
      (measurePreserving_eval (fun _ : Fin D ↦ stdGaussian E) i).map_eq
    have hm : Measurable (fun v : E ↦ ⟪u, v⟫) := by fun_prop
    have hcomp : (fun r : Fin D → E ↦ ⟪u, r i⟫) = (fun v : E ↦ ⟪u, v⟫) ∘ (fun r ↦ r i) := rfl
    rw [hcomp, ← Measure.map_map hm (measurable_pi_apply i), heval, stdGaussian_map_inner]

/-- For a unit vector `q`, each `r ↦ ⟪q, r i⟫` has standard Gaussian law `N(0, 1)`. -/
theorem hasLaw_inner_unit_crossPolytopeMeasure {D : ℕ} (i : Fin D) {q : E} (hq : ‖q‖ = 1) :
    HasLaw (fun r : Fin D → E ↦ ⟪q, r i⟫) (gaussianReal 0 1) (crossPolytopeMeasure E D) := by
  have h1 : ‖q‖₊ ^ 2 = (1 : ℝ≥0) := by
    apply NNReal.coe_injective
    simp [hq]
  simpa [h1] using hasLaw_inner_crossPolytopeMeasure (D := D) i q

/-- Coordinate projections `r ↦ ⟪u, r i⟫` are jointly independent under `crossPolytopeMeasure`. -/
theorem iIndepFun_inner_crossPolytopeMeasure (D : ℕ) (u : E) :
    iIndepFun (fun i (r : Fin D → E) ↦ ⟪u, r i⟫) (crossPolytopeMeasure E D) :=
  iIndepFun_pi fun _ ↦ (continuous_const.inner continuous_id).measurable.aemeasurable

/-- Upper tail bound on `maxAbsInner hD r q` for a unit vector `q` and `a > 0`. -/
theorem measureReal_maxAbsInner_ge_le {D : ℕ} (hD : 0 < D) {q : E} (hq : ‖q‖ = 1)
    {a : ℝ} (ha : 0 < a) :
    (crossPolytopeMeasure E D).real {r | a ≤ maxAbsInner hD r q} ≤
      (D : ℝ) * (2 * ((a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2))) := by
  have hunion : {r : Fin D → E | a ≤ maxAbsInner hD r q} =
      ⋃ i : Fin D, {r : Fin D → E | a ≤ |⟪q, r i⟫|} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, le_maxAbsInner_iff]
  rw [hunion]
  calc (crossPolytopeMeasure E D).real (⋃ i : Fin D, {r : Fin D → E | a ≤ |⟪q, r i⟫|})
      ≤ ∑ i : Fin D, (crossPolytopeMeasure E D).real {r : Fin D → E | a ≤ |⟪q, r i⟫|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin D, 2 * ((a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hlaw := hasLaw_inner_unit_crossPolytopeMeasure (D := D) i hq
        have hmeas : MeasurableSet {z : ℝ | a ≤ |z|} :=
          measurableSet_le measurable_const continuous_abs.measurable
        rw [hlaw.measureReal_eq (p := fun z : ℝ ↦ a ≤ |z|) hmeas]
        exact measureReal_abs_ge_stdGaussian_le_mills ha
    _ = (D : ℝ) * (2 * ((a * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a ^ 2) / 2))) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- At level `√(2 ln D)` (`D > 1`), `Pr[maxAbsInner ≥ √(2 ln D)] ≤ (√(π * ln D))⁻¹`. -/
theorem measureReal_maxAbsInner_ge_sqrt_two_log_le {D : ℕ} (hD : 1 < D) {q : E} (hq : ‖q‖ = 1) :
    (crossPolytopeMeasure E D).real
        {r | Real.sqrt (2 * Real.log (D : ℝ)) ≤ maxAbsInner (zero_lt_one.trans hD) r q} ≤
      (Real.sqrt (Real.pi * Real.log (D : ℝ)))⁻¹ := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD)
  have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD)
  have ha : 0 < Real.sqrt (2 * Real.log (D : ℝ)) := Real.sqrt_pos.2 (by positivity)
  refine (measureReal_maxAbsInner_ge_le (zero_lt_one.trans hD) hq ha).trans_eq ?_
  have hsq : Real.sqrt (2 * Real.log (D : ℝ)) ^ 2 = 2 * Real.log (D : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(Real.sqrt (2 * Real.log (D : ℝ)) ^ 2) / 2) = (D : ℝ)⁻¹ := by
    rw [hsq, neg_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.exp_neg, Real.exp_log hDpos]
  have hprod : Real.sqrt (2 * Real.log (D : ℝ)) * Real.sqrt (2 * Real.pi) =
      2 * Real.sqrt (Real.pi * Real.log (D : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * Real.log (D : ℝ) * (2 * Real.pi) = 2 ^ 2 * (Real.pi * Real.log (D : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  rw [hexp, hprod]
  have hπlog : Real.sqrt (Real.pi * Real.log (D : ℝ)) ≠ 0 := by positivity
  field_simp [hDpos.ne', hπlog]

/-- `Pr[maxAbsInner ≥ √(2 ln D)] → 0` as `D → ∞`. -/
theorem tendsto_measureReal_maxAbsInner_ge_sqrt_two_log {q : E} (hq : ‖q‖ = 1) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        (crossPolytopeMeasure E D).real {r | Real.sqrt (2 * Real.log (D : ℝ)) ≤ maxAbsInner hD r q}
      else 0) atTop (𝓝 0) := by
  have htop : Tendsto (fun D : ℕ ↦ Real.sqrt (Real.pi * Real.log (D : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop Real.pi_pos)
  have hinv : Tendsto (fun D : ℕ ↦ (Real.sqrt (Real.pi * Real.log (D : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  refine squeeze_zero' ?_ ?_ hinv
  · exact Eventually.of_forall fun D ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  · filter_upwards [eventually_gt_atTop 1] with D hD
    rw [dite_eq_left (zero_lt_one.trans hD)]
    exact measureReal_maxAbsInner_ge_sqrt_two_log_le hD hq

/-- Lower tail bound on `maxAbsInner hD r q` for a unit vector `q` and `a ≥ 0`. -/
theorem measureReal_maxAbsInner_le_le {D : ℕ} (hD : 0 < D) {q : E} (hq : ‖q‖ = 1)
    {a : ℝ} (ha : 0 ≤ a) :
    (crossPolytopeMeasure E D).real {r | maxAbsInner hD r q ≤ a} ≤
      Real.exp (-(D : ℝ) *
        (Real.exp (-3 / 2) / ((a + 1) * Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2) / 2))) := by
  have _ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have hindep : iIndepFun (fun i (r : Fin D → E) ↦ |⟪q, r i⟫|) (crossPolytopeMeasure E D) :=
    (iIndepFun_inner_crossPolytopeMeasure D q).comp (fun _ ↦ abs) fun _ ↦ continuous_abs.measurable
  have hlaw : ∀ i : Fin D, HasLaw (fun r : Fin D → E ↦ |⟪q, r i⟫|)
      ((gaussianReal 0 1).map abs) (crossPolytopeMeasure E D) := fun i ↦
    (hasLaw_map continuous_abs.measurable.aemeasurable).comp
      (hasLaw_inner_unit_crossPolytopeMeasure (D := D) i hq)
  have hmax : (crossPolytopeMeasure E D).real {r | maxAbsInner hD r q ≤ a} =
      cdf ((gaussianReal 0 1).map abs) a ^ D := by
    have h := TauCeti.Probability.measureReal_setOf_max_le_iid hindep hlaw a
    have hset : {r : Fin D → E | maxAbsInner hD r q ≤ a} =
        {r : Fin D → E | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |⟪q, r i⟫|) ≤ a} := by
      ext r
      simp only [Set.mem_ofPred_eq, maxAbsInner_le_iff, Finset.sup'_le_iff, Finset.mem_univ,
        forall_const]
    rw [hset]
    simpa only [Fintype.card_fin] using h
  set p : ℝ := Real.exp (-3 / 2) / ((a + 1) * Real.sqrt (2 * Real.pi)) * Real.exp (-(a ^ 2) / 2)
  have hcdf_le : cdf ((gaussianReal 0 1).map abs) a ≤ 1 - p := by
    rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      map_measureReal_apply continuous_abs.measurable measurableSet_Ioi]
    have hlow : p ≤ (gaussianReal 0 1).real {z : ℝ | a < |z|} :=
      measureReal_abs_gt_stdGaussian_ge_div_exp ha
    change 1 - (gaussianReal 0 1).real {z : ℝ | a < |z|} ≤ 1 - p
    linarith
  rw [hmax]
  calc cdf ((gaussianReal 0 1).map abs) a ^ D
      ≤ Real.exp (-p) ^ D :=
        pow_le_pow_left₀ (cdf_nonneg _ a) (hcdf_le.trans (Real.one_sub_le_exp_neg p)) D
    _ = Real.exp (-(D : ℝ) * p) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Super-polynomial lower-tail decay**: for any `θ ∈ [0, 1)` and unit vector `q`,
`Pr[maxAbsInner ≤ θ * √(2 ln D)] ≤ exp (-(D ^ ((1 - θ ^ 2) / 2)))` for all large `D`. -/
theorem eventually_measureReal_maxAbsInner_le_exp_neg_rpow {q : E} (hq : ‖q‖ = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∀ᶠ D : ℕ in atTop, ∀ hD : 0 < D,
      (crossPolytopeMeasure E D).real
          {r | maxAbsInner hD r q ≤ θ * Real.sqrt (2 * Real.log (D : ℝ))} ≤
        Real.exp (-((D : ℝ) ^ ((1 - θ ^ 2) / 2))) := by
  set δ : ℝ := (1 - θ ^ 2) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    nlinarith
  -- Show `(D : ℝ) ^ δ / ((θ * √(2 ln D) + 1) * √(2π)) * exp (-3 / 2) → ∞`.
  have hratio : Tendsto (fun D : ℕ ↦
      Real.exp (-3 / 2) / ((θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) * Real.sqrt (2 * Real.pi)) *
        (D : ℝ) ^ δ) atTop atTop := by
    have hlog_o : Tendsto (fun x : ℝ ↦ Real.log x / x ^ δ) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
    have hsmall : Tendsto (fun D : ℕ ↦
        (θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) / (D : ℝ) ^ δ) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by
        have h1 := (hlog_o.comp tendsto_natCast_atTop_atTop).const_mul (2 * θ)
        have h2 := (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop |>.const_mul (θ + 1)
        have h3 := h1.add h2
        simpa using h3)
      · filter_upwards [eventually_gt_atTop 1] with D hD
        have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD)
        have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD.le)
        positivity
      · filter_upwards [eventually_gt_atTop 1] with D hD
        have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD)
        have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD.le)
        have hsqrt_le : Real.sqrt (2 * Real.log (D : ℝ)) ≤ 2 * Real.log (D : ℝ) + 1 := by
          nlinarith [Real.sq_sqrt (show 0 ≤ 2 * Real.log (D : ℝ) by positivity),
            sq_nonneg (Real.sqrt (2 * Real.log (D : ℝ)) - 1)]
        have hpow_pos : (0 : ℝ) < (D : ℝ) ^ δ := Real.rpow_pos_of_pos hDpos δ
        simp only [Real.rpow_neg hDpos.le]
        rw [div_le_iff₀ hpow_pos]
        have hrew : (2 * θ * (Real.log (D : ℝ) / (D : ℝ) ^ δ) + (θ + 1) * ((D : ℝ) ^ δ)⁻¹) *
            (D : ℝ) ^ δ = 2 * θ * Real.log (D : ℝ) + (θ + 1) := by
          field_simp [hpow_pos.ne']
        rw [hrew]
        nlinarith
    have hpos_ev : ∀ᶠ D : ℕ in atTop,
        0 < (θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) / (D : ℝ) ^ δ := by
      filter_upwards [eventually_gt_atTop 1] with D hD
      have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD)
      have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD.le)
      positivity
    have hinv : Tendsto (fun D : ℕ ↦
        ((θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) / (D : ℝ) ^ δ)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hsmall hpos_ev)
    have hmul := hinv.const_mul_atTop
      (show 0 < Real.exp (-3 / 2) / Real.sqrt (2 * Real.pi) by positivity)
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with D hD
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD)
    have hpow_pos : (0 : ℝ) < (D : ℝ) ^ δ := Real.rpow_pos_of_pos hDpos δ
    have hden_pos : 0 < θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1 := by
      have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD.le)
      positivity
    have hπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
    field_simp [hpow_pos.ne', hden_pos.ne', hπ.ne']
  filter_upwards [eventually_gt_atTop 1, hratio.eventually_ge_atTop 1] with D hD1 hge hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1.le)
  have ha0 : 0 ≤ θ * Real.sqrt (2 * Real.log (D : ℝ)) := by positivity
  refine (measureReal_maxAbsInner_le_le hD hq ha0).trans ?_
  rw [Real.exp_le_exp]
  have hexp : Real.exp (-((θ * Real.sqrt (2 * Real.log (D : ℝ))) ^ 2) / 2) =
      (D : ℝ) ^ (-(θ ^ 2)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.rpow_def_of_pos hDpos]
    congr 1
    ring
  rw [hexp]
  have hsplit : (D : ℝ) * ((Real.exp (-3 / 2) /
      ((θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) * Real.sqrt (2 * Real.pi))) *
      (D : ℝ) ^ (-(θ ^ 2))) =
      (Real.exp (-3 / 2) /
        ((θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) * Real.sqrt (2 * Real.pi)) *
        (D : ℝ) ^ δ) * (D : ℝ) ^ δ := by
    have hpow : (D : ℝ) * (D : ℝ) ^ (-(θ ^ 2)) = (D : ℝ) ^ δ * (D : ℝ) ^ δ := by
      rw [← Real.rpow_add hDpos, ← Real.rpow_one_add' hDpos.le (by nlinarith)]
      congr 1
      dsimp [δ]
      ring
    calc (D : ℝ) * ((Real.exp (-3 / 2) /
            ((θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) * Real.sqrt (2 * Real.pi))) *
            (D : ℝ) ^ (-(θ ^ 2)))
        = Real.exp (-3 / 2) /
            ((θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) * Real.sqrt (2 * Real.pi)) *
            ((D : ℝ) * (D : ℝ) ^ (-(θ ^ 2))) := by ring
      _ = Real.exp (-3 / 2) /
            ((θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) * Real.sqrt (2 * Real.pi)) *
            ((D : ℝ) ^ δ * (D : ℝ) ^ δ) := by rw [hpow]
      _ = _ := by ring
  have hle : (D : ℝ) ^ δ ≤ (D : ℝ) * (Real.exp (-3 / 2) /
      ((θ * Real.sqrt (2 * Real.log (D : ℝ)) + 1) * Real.sqrt (2 * Real.pi)) *
      (D : ℝ) ^ (-(θ ^ 2))) := by
    rw [hsplit]
    exact le_mul_of_one_le_left (Real.rpow_pos_of_pos hDpos δ).le hge
  linarith

/-- For any `θ ∈ [0, 1)` and any real exponent `K`, `Pr[maxAbsInner ≤ θ * √(2 ln D)] ≤ D ^ (-K)`
for all sufficiently large `D`. -/
theorem eventually_measureReal_maxAbsInner_le_rpow_neg {q : E} (hq : ‖q‖ = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (K : ℝ) :
    ∀ᶠ D : ℕ in atTop, ∀ hD : 0 < D,
      (crossPolytopeMeasure E D).real
          {r | maxAbsInner hD r q ≤ θ * Real.sqrt (2 * Real.log (D : ℝ))} ≤
        (D : ℝ) ^ (-K) := by
  set δ : ℝ := (1 - θ ^ 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; nlinarith
  have hdom : ∀ᶠ D : ℕ in atTop, K * Real.log (D : ℝ) ≤ (D : ℝ) ^ δ := by
    have ho : Tendsto (fun D : ℕ ↦ K * Real.log (D : ℝ) / (D : ℝ) ^ δ) atTop (𝓝 0) := by
      have h := ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul K
      simpa [mul_div_assoc] using h
    filter_upwards [eventually_gt_atTop 1, ho.eventually (Iio_mem_nhds zero_lt_one)] with D hD1 hlt
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD1)
    have hpow : 0 < (D : ℝ) ^ δ := Real.rpow_pos_of_pos hDpos δ
    exact (div_le_one hpow).1 hlt.le
  filter_upwards [eventually_gt_atTop 1,
    eventually_measureReal_maxAbsInner_le_exp_neg_rpow (E := E) hq hθ0 hθ1, hdom] with
    D hD1 hexp hle hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  refine (hexp hD).trans ?_
  rw [show (D : ℝ) ^ (-K) = Real.exp (Real.log (D : ℝ) * (-K)) from
    Real.rpow_def_of_pos hDpos (-K), Real.exp_le_exp]
  dsimp [δ] at hle
  linarith

/-- **Concentration in probability of the Gaussian maximum**: for unit `q` and every `ε > 0`,
`Pr[|maxAbsInner hD r q - √(2 ln D)| ≥ ε] → 0` as `D → ∞`. -/
theorem tendsto_measureReal_abs_maxAbsInner_sub_sqrt_two_log {q : E} (hq : ‖q‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        (crossPolytopeMeasure E D).real
          {r | ε ≤ |maxAbsInner hD r q - Real.sqrt (2 * Real.log (D : ℝ))|}
      else 0) atTop (𝓝 0) := by
  have hupper := tendsto_measureReal_maxAbsInner_ge_sqrt_two_log (E := E) hq
  -- Bound the lower tail `Pr[maxAbsInner ≤ √(2 ln D) - ε] → 0`.
  have hlower : Tendsto (fun D : ℕ ↦ if hD : 0 < D then
      (crossPolytopeMeasure E D).real
        {r | maxAbsInner hD r q ≤ Real.sqrt (2 * Real.log (D : ℝ)) - ε}
    else 0) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun D : ℕ ↦ Real.sqrt (2 * Real.log (D : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two)
    have harg_top : Tendsto (fun D : ℕ ↦
        Real.exp (-3 / 2 - ε ^ 2 / 2) / Real.sqrt (2 * Real.pi) *
          (Real.exp (ε * Real.sqrt (2 * Real.log (D : ℝ))) /
            (Real.sqrt (2 * Real.log (D : ℝ)) + 1))) atTop atTop := by
      have hexp_div : Tendsto (fun x : ℝ ↦ Real.exp (ε * x) / (x + 1)) atTop atTop := by
        have h1 : Tendsto (fun y : ℝ ↦ Real.exp y / y) atTop atTop := by
          simpa using Real.tendsto_exp_div_pow_atTop 1
        have h2 : Tendsto (fun x : ℝ ↦ (ε * x) / (x + 1)) atTop (𝓝 ε) := by
          have hinv : Tendsto (fun x : ℝ ↦ (1 : ℝ) + x⁻¹) atTop (𝓝 (1 + 0)) :=
            tendsto_const_nhds.add tendsto_inv_atTop_zero
          rw [add_zero] at hinv
          have hdiv := (tendsto_const_nhds (x := ε)).div hinv one_ne_zero
          rw [div_one] at hdiv
          refine hdiv.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          have hx1 : x + 1 ≠ 0 := by linarith
          simp only [Pi.div_apply]
          field_simp [hx.ne', hx1]
        have hcomp := (h1.comp (tendsto_id.const_mul_atTop hε)).atTop_mul_pos hε h2
        refine hcomp.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        simp only [Function.comp_apply, id_eq]
        field_simp [hε.ne', hx.ne']
      exact (hexp_div.comp hsqrt_top).const_mul_atTop (by positivity)
    have hexp_zero : Tendsto (fun D : ℕ ↦ Real.exp (-(
        Real.exp (-3 / 2 - ε ^ 2 / 2) / Real.sqrt (2 * Real.pi) *
          (Real.exp (ε * Real.sqrt (2 * Real.log (D : ℝ))) /
            (Real.sqrt (2 * Real.log (D : ℝ)) + 1))))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg_top)
    refine squeeze_zero' ?_ ?_ hexp_zero
    · exact Eventually.of_forall fun D ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    · filter_upwards [eventually_gt_atTop 1, hsqrt_top.eventually_ge_atTop ε] with D hD1 hge
      have hD : 0 < D := zero_lt_one.trans hD1
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD1)
      rw [dite_eq_left hD]
      set s : ℝ := Real.sqrt (2 * Real.log (D : ℝ)) - ε
      have hs0 : 0 ≤ s := sub_nonneg.2 hge
      refine (measureReal_maxAbsInner_le_le hD hq hs0).trans ?_
      rw [Real.exp_le_exp]
      have hsq : s ^ 2 / 2 =
          Real.log (D : ℝ) - ε * Real.sqrt (2 * Real.log (D : ℝ)) + ε ^ 2 / 2 := by
        dsimp [s]
        have := Real.sq_sqrt (show 0 ≤ 2 * Real.log (D : ℝ) by positivity)
        nlinarith
      have hDexp : (D : ℝ) * Real.exp (-(s ^ 2) / 2) =
          Real.exp (-ε ^ 2 / 2) * Real.exp (ε * Real.sqrt (2 * Real.log (D : ℝ))) := by
        have hD_eq : (D : ℝ) = Real.exp (Real.log (D : ℝ)) := (Real.exp_log hDpos).symm
        rw [neg_div, hsq]
        conv_lhs => arg 1; rw [hD_eq]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hs_le : s + 1 ≤ Real.sqrt (2 * Real.log (D : ℝ)) + 1 := by dsimp [s]; linarith
      have hden_le : (Real.sqrt (2 * Real.log (D : ℝ)) + 1)⁻¹ ≤ (s + 1)⁻¹ :=
        inv_anti₀ (by linarith) hs_le
      have hbound :
          Real.exp (-3 / 2 - ε ^ 2 / 2) / Real.sqrt (2 * Real.pi) *
            (Real.exp (ε * Real.sqrt (2 * Real.log (D : ℝ))) /
              (Real.sqrt (2 * Real.log (D : ℝ)) + 1)) ≤
          (D : ℝ) * (Real.exp (-3 / 2) / ((s + 1) * Real.sqrt (2 * Real.pi)) *
            Real.exp (-(s ^ 2) / 2)) := by
        have hrew : (D : ℝ) * (Real.exp (-3 / 2) / ((s + 1) * Real.sqrt (2 * Real.pi)) *
            Real.exp (-(s ^ 2) / 2)) =
            (Real.exp (-3 / 2 - ε ^ 2 / 2) / Real.sqrt (2 * Real.pi) *
              Real.exp (ε * Real.sqrt (2 * Real.log (D : ℝ)))) * (s + 1)⁻¹ := by
          have h1 : Real.exp (-3 / 2) * ((D : ℝ) * Real.exp (-(s ^ 2) / 2)) =
              Real.exp (-3 / 2 - ε ^ 2 / 2) * Real.exp (ε * Real.sqrt (2 * Real.log (D : ℝ))) := by
            rw [hDexp, ← mul_assoc, ← Real.exp_add]
            congr 2
            ring
          rw [div_eq_mul_inv, mul_inv]
          calc (D : ℝ) * (Real.exp (-3 / 2) * ((s + 1)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
                  Real.exp (-(s ^ 2) / 2))
              = (Real.exp (-3 / 2) * ((D : ℝ) * Real.exp (-(s ^ 2) / 2))) *
                  (Real.sqrt (2 * Real.pi))⁻¹ * (s + 1)⁻¹ := by ring
            _ = _ := by rw [h1, div_eq_mul_inv]; ring
        rw [hrew, div_eq_mul_inv (Real.exp (ε * Real.sqrt (2 * Real.log (D : ℝ)))), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hden_le (by positivity)
      linarith
  have hsum := hupper.add hlower
  rw [add_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · exact Eventually.of_forall fun D ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
  · filter_upwards [eventually_gt_atTop 0] with D hD
    rw [dite_eq_left hD, dite_eq_left hD, dite_eq_left hD]
    have hsub : {r : Fin D → E | ε ≤ |maxAbsInner hD r q - Real.sqrt (2 * Real.log (D : ℝ))|} ⊆
        {r : Fin D → E | Real.sqrt (2 * Real.log (D : ℝ)) ≤ maxAbsInner hD r q} ∪
          {r : Fin D → E | maxAbsInner hD r q ≤ Real.sqrt (2 * Real.log (D : ℝ)) - ε} := by
      intro r hr
      simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs] at hr ⊢
      rcases hr with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end CoordinateLaws

/-! ### Exact Finite-`D` Orthogonal Decomposition & Lemma 2 (`lm:CEOs`) -/

section CEOs

/-- Orthogonal component `x - ⟪x, q⟫ • q` of `x` relative to a unit direction `q`. -/
noncomputable def orthComponent (q x : E) : E :=
  x - ⟪x, q⟫ • q

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For unit `q`, `orthComponent q x` is orthogonal to `q`. -/
theorem inner_orthComponent_eq_zero {q : E} (hq : ‖q‖ = 1) (x : E) :
    ⟪q, orthComponent q x⟫ = 0 := by
  rw [orthComponent, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hq, one_pow,
    mul_one, real_inner_comm, sub_self]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For unit `q`, `‖orthComponent q x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, q⟫ ^ 2`. -/
theorem norm_sq_orthComponent {q : E} (hq : ‖q‖ = 1) (x : E) :
    ‖orthComponent q x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, q⟫ ^ 2 := by
  rw [orthComponent, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hq, mul_one,
    sq_abs]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For unit `q`, `‖orthComponent q x‖₊ ^ 2 = ceosVar x q`. -/
theorem nnnorm_sq_orthComponent {q : E} (hq : ‖q‖ = 1) (x : E) :
    ‖orthComponent q x‖₊ ^ 2 = ceosVar x q := by
  apply NNReal.coe_injective
  rw [NNReal.coe_pow, coe_nnNorm, norm_sq_orthComponent hq x, ceosVar_coe_eq hq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Exact algebraic decomposition of `⟪x, crossPolytopeHash hD r q⟫` into parallel and orthogonal
components along `q`. -/
theorem inner_crossPolytopeHash_decomp {D : ℕ} (hD : 0 < D) (r : Fin D → E) (x q : E) :
    ⟪x, crossPolytopeHash hD r q⟫ =
      ⟪x, q⟫ * maxAbsInner hD r q + ⟪orthComponent q x, crossPolytopeHash hD r q⟫ := by
  have hx : x = ⟪x, q⟫ • q + orthComponent q x := by
    rw [orthComponent, add_sub_cancel]
  conv_lhs => rw [hx]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_self_crossPolytopeHash]

/-- **Exact finite-`D` joint law (CEOs decomposition)**: for any `x : E` and unit `q : E`, under
`crossPolytopeMeasure E D`, the pair `(maxAbsInner hD r q, ⟪orthComponent q x, h_D(q)⟫)` has
exact product law `(law of maxAbsInner) ⊗ N(0, ceosVar x q)`. -/
theorem crossPolytopeMeasure_map_maxAbsInner_and_orth {D : ℕ} (hD : 0 < D) (x : E) {q : E}
    (hq : ‖q‖ = 1) :
    (crossPolytopeMeasure E D).map
        (fun r ↦ (maxAbsInner hD r q, ⟪orthComponent q x, crossPolytopeHash hD r q⟫)) =
      ((crossPolytopeMeasure E D).map (fun r ↦ maxAbsInner hD r q)).prod
        (gaussianReal 0 (ceosVar x q)) := by
  set x_orth : E := orthComponent q x
  set v : ℝ≥0 := ceosVar x q
  set μ₁ : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 1
  set μ₂ : Measure (Fin D → ℝ) := Measure.pi fun _ : Fin D ↦ gaussianReal 0 v
  have h1 : ‖q‖₊ ^ 2 = (1 : ℝ≥0) := by
    apply NNReal.coe_injective; simp [hq]
  have hv : ‖x_orth‖₊ ^ 2 = v := nnnorm_sq_orthComponent hq x
  -- Step 1: Joint law of coordinate pairs `(⟪q, r i⟫, ⟪x_orth, r i⟫)`.
  have hcoord : (stdGaussian E).map (fun w : E ↦ (⟪q, w⟫, ⟪x_orth, w⟫)) =
      (gaussianReal 0 1).prod (gaussianReal 0 v) := by
    rw [stdGaussian_map_inner_prod (inner_orthComponent_eq_zero hq x), h1, hv]
  have hpi : (crossPolytopeMeasure E D).map
      (fun r : Fin D → E ↦ (fun i ↦ ⟪q, r i⟫, fun i ↦ ⟪x_orth, r i⟫)) = μ₁.prod μ₂ := by
    have hcomp : (fun r : Fin D → E ↦ (fun i ↦ ⟪q, r i⟫, fun i ↦ ⟪x_orth, r i⟫)) =
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin D)) ∘
          (fun r i ↦ (⟪q, r i⟫, ⟪x_orth, r i⟫)) := rfl
    have hpair_meas : Measurable (fun w : E ↦ (⟪q, w⟫, ⟪x_orth, w⟫)) :=
      (continuous_const.inner continuous_id).measurable.prodMk
        (continuous_const.inner continuous_id).measurable
    have hpi_meas : Measurable (fun (r : Fin D → E) (i : Fin D) ↦ (⟪q, r i⟫, ⟪x_orth, r i⟫)) :=
      measurable_pi_iff.2 fun i ↦ hpair_meas.comp (measurable_pi_apply i)
    rw [hcomp, ← Measure.map_map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin D)).measurable hpi_meas,
      crossPolytopeMeasure_eq_pi, Measure.pi_map_pi fun _ ↦ hpair_meas.aemeasurable]
    simp_rw [hcoord]
    exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin D)
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 v)).map_eq
  -- Step 2: Express `(maxAbsInner, ⟪x_orth, h_D(q)⟫)` as a measurable function `Φ` of `(a, b)`.
  let g : (Fin D → ℝ) → ℝ := fun a ↦
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hD⟩⟩) fun i ↦ |a i|
  let h : (Fin D → ℝ) → (Fin D → ℝ) → ℝ := fun a b ↦
    let i := argMaxFin hD (fun j ↦ |a j|)
    if 0 ≤ a i then b i else -b i
  let Φ : (Fin D → ℝ) × (Fin D → ℝ) → ℝ × ℝ := fun p ↦ (g p.1, h p.1 p.2)
  have hg_meas : Measurable g := by
    have hne : (Finset.univ : Finset (Fin D)).Nonempty :=
      Finset.univ_nonempty_iff.2 ⟨⟨0, hD⟩⟩
    have h1 : Measurable (Finset.univ.sup' hne fun i (a : Fin D → ℝ) ↦ |a i|) :=
      Finset.measurable_sup' hne fun i _ ↦ continuous_abs.measurable.comp (measurable_pi_apply i)
    have heq : (Finset.univ.sup' hne fun i (a : Fin D → ℝ) ↦ |a i|) = g := by
      funext a
      exact Finset.sup'_apply hne (fun i (a : Fin D → ℝ) ↦ |a i|) a
    rwa [heq] at h1
  have harg_meas : Measurable (fun a : Fin D → ℝ ↦ argMaxFin hD (fun j ↦ |a j|)) :=
    measurable_argMaxFin hD fun j ↦ continuous_abs.measurable.comp (measurable_pi_apply j)
  have hΦ_meas : Measurable Φ := by
    refine (hg_meas.comp measurable_fst).prodMk ?_
    have ha_val : Measurable (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦
        p.1 (argMaxFin hD (fun j ↦ |p.1 j|))) := by
      have hpair : Measurable (fun q : Fin D × ((Fin D → ℝ) × (Fin D → ℝ)) ↦ q.2.1 q.1) :=
        measurable_from_prod_countable_right fun i ↦ (measurable_pi_apply i).comp measurable_fst
      exact hpair.comp ((harg_meas.comp measurable_fst).prodMk measurable_id)
    have hb_val : Measurable (fun p : (Fin D → ℝ) × (Fin D → ℝ) ↦
        p.2 (argMaxFin hD (fun j ↦ |p.1 j|))) := by
      have hpair : Measurable (fun q : Fin D × ((Fin D → ℝ) × (Fin D → ℝ)) ↦ q.2.2 q.1) :=
        measurable_from_prod_countable_right fun i ↦ (measurable_pi_apply i).comp measurable_snd
      exact hpair.comp ((harg_meas.comp measurable_fst).prodMk measurable_id)
    exact Measurable.ite (measurableSet_le measurable_const ha_val) hb_val hb_val.neg
  have hfactor : (fun r : Fin D → E ↦ (maxAbsInner hD r q, ⟪x_orth, crossPolytopeHash hD r q⟫)) =
      Φ ∘ (fun r : Fin D → E ↦ (fun i ↦ ⟪q, r i⟫, fun i ↦ ⟪x_orth, r i⟫)) := by
    funext r
    refine Prod.ext rfl ?_
    change ⟪x_orth, crossPolytopeHash hD r q⟫ = h (fun i ↦ ⟪q, r i⟫) (fun i ↦ ⟪x_orth, r i⟫)
    rw [inner_crossPolytopeHash_eq_ite]
    rfl
  have hpair_full_meas : Measurable
      (fun r : Fin D → E ↦ (fun i ↦ ⟪q, r i⟫, fun i ↦ ⟪x_orth, r i⟫)) :=
    (measurable_pi_iff.2 fun i ↦
      (continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply i)).prodMk
    (measurable_pi_iff.2 fun i ↦
      (continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply i))
  have hmax_law : (crossPolytopeMeasure E D).map (fun r ↦ maxAbsInner hD r q) = μ₁.map g := by
    have hf1 : (fun r : Fin D → E ↦ maxAbsInner hD r q) =
        (g ∘ Prod.fst) ∘ (fun r ↦ (fun i ↦ ⟪q, r i⟫, fun i ↦ ⟪x_orth, r i⟫)) := rfl
    rw [hf1, ← Measure.map_map (hg_meas.comp measurable_fst) hpair_full_meas, hpi,
      ← Measure.map_map hg_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hfactor, ← Measure.map_map hΦ_meas hpair_full_meas, hpi, hmax_law]
  -- Step 3: Verify `(μ₁.prod μ₂).map Φ = (μ₁.map g).prod (gaussianReal 0 v)` on rectangles.
  have hslice (a : Fin D → ℝ) : μ₂.map (h a) = gaussianReal 0 v := by
    set i := argMaxFin hD (fun j ↦ |a j|)
    have heval : μ₂.map (fun b : Fin D → ℝ ↦ b i) = gaussianReal 0 v :=
      (measurePreserving_eval (fun _ : Fin D ↦ gaussianReal 0 v) i).map_eq
    by_cases ha : 0 ≤ a i
    · have hfn : h a = fun b ↦ b i := by funext b; simp [h, i, ha]
      rw [hfn, heval]
    · have hfn : h a = (fun y : ℝ ↦ -y) ∘ (fun b : Fin D → ℝ ↦ b i) := by
        funext b; simp [h, i, ha]
      have hmap_comp : μ₂.map ((fun y : ℝ ↦ -y) ∘ (fun b : Fin D → ℝ ↦ b i)) =
          (μ₂.map (fun b : Fin D → ℝ ↦ b i)).map (fun y : ℝ ↦ -y) :=
        (Measure.map_map (μ := μ₂) measurable_neg (measurable_pi_apply i)).symm
      rw [hfn, hmap_comp, heval]
      exact gaussianReal_zero_map_neg v
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hΦ_meas (hs.prod ht), Measure.prod_apply (hΦ_meas (hs.prod ht))]
  have hpt (a : Fin D → ℝ) :
      μ₂ (Prod.mk a ⁻¹' (Φ ⁻¹' (s ×ˢ t))) =
        (g ⁻¹' s).indicator (fun _ ↦ gaussianReal 0 v t) a := by
    by_cases hga : g a ∈ s
    · rw [Set.indicator_of_mem (Set.mem_preimage.2 hga)]
      have hpre : Prod.mk a ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = h a ⁻¹' t := by
        ext b; simp [Φ, hga]
      have hmeas_ha : Measurable (h a) := by
        dsimp [h]
        split_ifs
        · exact measurable_pi_apply _
        · exact (measurable_pi_apply _).neg
      rw [hpre, ← Measure.map_apply hmeas_ha ht, hslice a]
    · rw [Set.indicator_of_notMem (show a ∉ g ⁻¹' s from hga)]
      have hpre : Prod.mk a ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by
        ext b; simp [Φ, hga]
      rw [hpre, measure_empty]
  simp_rw [hpt]
  rw [lintegral_indicator (hg_meas hs), lintegral_const, Measure.restrict_apply_univ,
    Measure.map_apply hg_meas hs, mul_comm]

/-- Marginal law of the orthogonal component `⟪orthComponent q x, h_D(q)⟫` is exact
`N(0, ceosVar x q)`. -/
theorem hasLaw_orthComponent_crossPolytopeHash {D : ℕ} (hD : 0 < D) (x : E) {q : E}
    (hq : ‖q‖ = 1) :
    HasLaw (fun r : Fin D → E ↦ ⟪orthComponent q x, crossPolytopeHash hD r q⟫)
      (gaussianReal 0 (ceosVar x q)) (crossPolytopeMeasure E D) where
  aemeasurable :=
    ((continuous_const.inner continuous_id).measurable.comp
      (measurable_crossPolytopeHash hD q)).aemeasurable
  map_eq := by
    have hcomp : (fun r : Fin D → E ↦ ⟪orthComponent q x, crossPolytopeHash hD r q⟫) =
        Prod.snd ∘ (fun r ↦ (maxAbsInner hD r q, ⟪orthComponent q x, crossPolytopeHash hD r q⟫)) :=
      rfl
    have hm : Measurable (fun r : Fin D → E ↦
        (maxAbsInner hD r q, ⟪orthComponent q x, crossPolytopeHash hD r q⟫)) :=
      (measurable_maxAbsInner hD q).prodMk
        ((continuous_const.inner continuous_id).measurable.comp (measurable_crossPolytopeHash hD q))
    rw [hcomp, ← Measure.map_map measurable_snd hm,
      crossPolytopeMeasure_map_maxAbsInner_and_orth hD x hq, Measure.map_snd_prod,
      measure_univ, one_smul]

private lemma integrable_maxAbsInner {D : ℕ} (hD : 0 < D) {q : E} (hq : ‖q‖ = 1) :
    Integrable (fun r : Fin D → E ↦ maxAbsInner hD r q) (crossPolytopeMeasure E D) := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hcoord (i : Fin D) : Integrable (fun r : Fin D → E ↦ |⟪q, r i⟫|)
      (crossPolytopeMeasure E D) :=
    ((hasLaw_inner_unit_crossPolytopeMeasure (D := D) i hq).integrable hid).abs
  have hsum : Integrable (fun r : Fin D → E ↦ ∑ i : Fin D, |⟪q, r i⟫|)
      (crossPolytopeMeasure E D) := by
    have haux : ∀ s : Finset (Fin D),
        Integrable (fun r : Fin D → E ↦ ∑ i ∈ s, |⟪q, r i⟫|) (crossPolytopeMeasure E D) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        exact ((hcoord a).add ih).congr (ae_of_all _ fun r ↦ by
          simp only [Finset.sum_cons, Pi.add_apply])
    exact haux Finset.univ
  have hle : ∀ r, ‖maxAbsInner hD r q‖ ≤ ∑ i : Fin D, |⟪q, r i⟫| := fun r ↦ by
    rw [Real.norm_of_nonneg (maxAbsInner_nonneg hD r q)]
    exact Finset.sup'_le _ _ fun i _ ↦
      Finset.single_le_sum (fun j _ ↦ abs_nonneg ⟪q, r j⟫) (Finset.mem_univ i)
  exact hsum.mono' (measurable_maxAbsInner hD q).aestronglyMeasurable (ae_of_all _ hle)

/-- **Section 2.3 (lines 416–417)**: exact expectation of `⟪x, h_D(q)⟫` equals
`⟪x, q⟫ * 𝔼[maxAbsInner hD · q]`. -/
theorem ceos_expectation_eq {D : ℕ} (hD : 0 < D) (x : E) {q : E} (hq : ‖q‖ = 1) :
    ∫ r, ⟪x, crossPolytopeHash hD r q⟫ ∂(crossPolytopeMeasure E D) =
      ⟪x, q⟫ * ∫ r, maxAbsInner hD r q ∂(crossPolytopeMeasure E D) := by
  have hint_max := integrable_maxAbsInner (E := E) hD hq
  have hid_v : Integrable (id : ℝ → ℝ) (gaussianReal 0 (ceosVar x q)) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  have hint_orth : Integrable (fun r : Fin D → E ↦ ⟪orthComponent q x, crossPolytopeHash hD r q⟫)
      (crossPolytopeMeasure E D) :=
    (hasLaw_orthComponent_crossPolytopeHash hD x hq).integrable hid_v
  have horth_zero : ∫ r, ⟪orthComponent q x, crossPolytopeHash hD r q⟫
      ∂(crossPolytopeMeasure E D) = 0 := by
    rw [(hasLaw_orthComponent_crossPolytopeHash hD x hq).integral_eq, integral_id_gaussianReal]
  have hdecomp : (fun r : Fin D → E ↦ ⟪x, crossPolytopeHash hD r q⟫) =
      fun r ↦ ⟪x, q⟫ * maxAbsInner hD r q + ⟪orthComponent q x, crossPolytopeHash hD r q⟫ :=
    funext fun r ↦ inner_crossPolytopeHash_decomp hD r x q
  rw [hdecomp, integral_add (hint_max.const_mul _) hint_orth, integral_const_mul, horth_zero,
    add_zero]

/-- `𝔼[maxAbsInner hD · q] > 0` for every `D > 0` and unit `q`. -/
theorem integral_maxAbsInner_pos {D : ℕ} (hD : 0 < D) {q : E} (hq : ‖q‖ = 1) :
    0 < ∫ r, maxAbsInner hD r q ∂(crossPolytopeMeasure E D) := by
  have hint_max := integrable_maxAbsInner (E := E) hD hq
  have hge : (1 : ℝ) * (crossPolytopeMeasure E D).real {r | (1 : ℝ) ≤ maxAbsInner hD r q} ≤
      ∫ r, maxAbsInner hD r q ∂(crossPolytopeMeasure E D) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun r ↦ maxAbsInner_nonneg hD r q) hint_max 1
  have hprob_pos : 0 < (crossPolytopeMeasure E D).real {r | (1 : ℝ) ≤ maxAbsInner hD r q} := by
    have hsub : {r : Fin D → E | (1 : ℝ) < |⟪q, r ⟨0, hD⟩⟫|} ⊆
        {r : Fin D → E | (1 : ℝ) ≤ maxAbsInner hD r q} := fun r hr ↦
      (le_of_lt hr).trans (abs_inner_le_maxAbsInner hD r q ⟨0, hD⟩)
    have hlaw := hasLaw_inner_unit_crossPolytopeMeasure (D := D) ⟨0, hD⟩ hq
    have hmeas : MeasurableSet {z : ℝ | (1 : ℝ) < |z|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have h0 : 0 < (gaussianReal 0 1).real {z : ℝ | (1 : ℝ) < |z|} :=
      lt_of_lt_of_le (by positivity) (measureReal_abs_gt_stdGaussian_ge_div_exp zero_le_one)
    rw [← hlaw.measureReal_eq (p := fun z : ℝ ↦ (1 : ℝ) < |z|) hmeas] at h0
    exact h0.trans_le (measureReal_mono hsub)
  linarith

/-- **Section 2.3 (lines 416–417)**: projection onto `h_D(q)` strictly preserves inner-product
ordering in expectation for all `x, z ∈ E` and unit `q`. -/
theorem ceos_expectation_lt_iff {D : ℕ} (hD : 0 < D) (x z : E) {q : E} (hq : ‖q‖ = 1) :
    ∫ r, ⟪z, crossPolytopeHash hD r q⟫ ∂(crossPolytopeMeasure E D) <
      ∫ r, ⟪x, crossPolytopeHash hD r q⟫ ∂(crossPolytopeMeasure E D) ↔
    ⟪z, q⟫ < ⟪x, q⟫ := by
  rw [ceos_expectation_eq hD z hq, ceos_expectation_eq hD x hq,
    mul_lt_mul_iff_left₀ (integral_maxAbsInner_pos hD hq)]

/-- **Lemma 2 (`lm:CEOs`, `eq:CEOs`, Section 2.3 & Section 3.4 general inner product)**:
for any `x : E` and unit `q : E` with `ceosVar x q ≠ 0` (i.e. `x` not collinear with `q`), and
every `a : ℝ`,
`Pr[⟪x, h_D(q)⟫ - ⟪x, q⟫ * √(2 ln D) ≤ a] → cdf (gaussianReal 0 (ceosVar x q)) a` as `D → ∞`. -/
theorem ceos_asymptotic_cdf (x : E) {q : E} (hq : ‖q‖ = 1) (hv : ceosVar x q ≠ 0) (a : ℝ) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        (crossPolytopeMeasure E D).real
          {r | ⟪x, crossPolytopeHash hD r q⟫ - ceosMean x q D ≤ a}
      else 0) atTop (𝓝 (cdf (gaussianReal 0 (ceosVar x q)) a)) := by
  set v : ℝ≥0 := ceosVar x q
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose `δ > 0` so that the Gaussian CDF changes by at most `ε / 2` over `[a - δ, a + δ]`.
  set δ : ℝ := ε / 2 * Real.sqrt (2 * Real.pi * (v : ℝ)) / 2
  have hδ : 0 < δ := by positivity
  have hη : 0 < δ / (|⟪x, q⟫| + 1) := by positivity
  have hconc := tendsto_measureReal_abs_maxAbsInner_sub_sqrt_two_log (E := E) hq hη
  rw [Metric.tendsto_atTop] at hconc
  obtain ⟨N, hN⟩ := hconc (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun D hDge ↦ ?_⟩
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N 1) hDge)
  rw [dite_eq_left hD]
  have hbad : (crossPolytopeMeasure E D).real
      {r | δ / (|⟪x, q⟫| + 1) ≤ |maxAbsInner hD r q - Real.sqrt (2 * Real.log (D : ℝ))|} <
      ε / 2 := by
    have h := hN D (le_trans (le_max_left N 1) hDge)
    rw [dite_eq_left hD, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    exact h
  set E_target : Set (Fin D → E) :=
    {r | ⟪x, crossPolytopeHash hD r q⟫ - ceosMean x q D ≤ a}
  set E_bad : Set (Fin D → E) :=
    {r | δ / (|⟪x, q⟫| + 1) ≤ |maxAbsInner hD r q - Real.sqrt (2 * Real.log (D : ℝ))|}
  set U : (Fin D → E) → ℝ := fun r ↦ ⟪orthComponent q x, crossPolytopeHash hD r q⟫
  have hU_law : HasLaw U (gaussianReal 0 v) (crossPolytopeMeasure E D) :=
    hasLaw_orthComponent_crossPolytopeHash hD x hq
  have hshift (r : Fin D → E) :
      ⟪x, crossPolytopeHash hD r q⟫ - ceosMean x q D =
        ⟪x, q⟫ * (maxAbsInner hD r q - Real.sqrt (2 * Real.log (D : ℝ))) + U r := by
    rw [inner_crossPolytopeHash_decomp hD r x q, ceosMean_eq_inner_mul_sqrt]
    ring
  have hsmall_err (r : Fin D → E) (hr : r ∉ E_bad) :
      |⟪x, q⟫ * (maxAbsInner hD r q - Real.sqrt (2 * Real.log (D : ℝ)))| ≤ δ := by
    simp only [E_bad, Set.mem_ofPred_eq, not_le] at hr
    rw [abs_mul]
    have h1 : |⟪x, q⟫| ≤ |⟪x, q⟫| + 1 := by linarith
    calc |⟪x, q⟫| * |maxAbsInner hD r q - Real.sqrt (2 * Real.log (D : ℝ))|
        ≤ (|⟪x, q⟫| + 1) * (δ / (|⟪x, q⟫| + 1)) :=
          mul_le_mul h1 hr.le (abs_nonneg _) (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  -- Upper bound: `E_target ⊆ {r | U r ≤ a + δ} ∪ E_bad`.
  have hsub_upper : E_target ⊆ {r | U r ≤ a + δ} ∪ E_bad := by
    intro r hr
    by_cases hrb : r ∈ E_bad
    · exact Or.inr hrb
    · refine Or.inl ?_
      have herr := (abs_le.1 (hsmall_err r hrb)).1
      have hr' : ⟪x, q⟫ * (maxAbsInner hD r q - Real.sqrt (2 * Real.log (D : ℝ))) + U r ≤ a := by
        simpa only [E_target, Set.mem_ofPred_eq, hshift] using hr
      simp only [Set.mem_ofPred_eq]
      linarith
  -- Lower bound: `{r | U r ≤ a - δ} ⊆ E_target ∪ E_bad`.
  have hsub_lower : {r | U r ≤ a - δ} ⊆ E_target ∪ E_bad := by
    intro r hr
    by_cases hrb : r ∈ E_bad
    · exact Or.inr hrb
    · refine Or.inl ?_
      have herr := (abs_le.1 (hsmall_err r hrb)).2
      simp only [E_target, Set.mem_ofPred_eq, hshift]
      simp only [Set.mem_ofPred_eq] at hr
      linarith
  have hU_prob (b : ℝ) : (crossPolytopeMeasure E D).real {r | U r ≤ b} =
      cdf (gaussianReal 0 v) b := by
    rw [hU_law.measureReal_eq (p := fun y : ℝ ↦ y ≤ b) measurableSet_Iic]
    change (gaussianReal 0 v).real (Iic b) = _
    rw [← cdf_eq_real]
  have hupper_le : (crossPolytopeMeasure E D).real E_target ≤
      cdf (gaussianReal 0 v) (a + δ) + (crossPolytopeMeasure E D).real E_bad := by
    calc (crossPolytopeMeasure E D).real E_target
        ≤ (crossPolytopeMeasure E D).real ({r | U r ≤ a + δ} ∪ E_bad) :=
          measureReal_mono hsub_upper
      _ ≤ (crossPolytopeMeasure E D).real {r | U r ≤ a + δ} +
            (crossPolytopeMeasure E D).real E_bad := measureReal_union_le _ _
      _ = cdf (gaussianReal 0 v) (a + δ) + (crossPolytopeMeasure E D).real E_bad := by
          rw [hU_prob]
  have hlower_le : cdf (gaussianReal 0 v) (a - δ) ≤
      (crossPolytopeMeasure E D).real E_target + (crossPolytopeMeasure E D).real E_bad := by
    rw [← hU_prob]
    exact (measureReal_mono hsub_lower).trans (measureReal_union_le _ _)
  -- Anticoncentration of `gaussianReal 0 v`: `cdf (a + δ) - cdf a ≤ δ / √(2πv) < ε / 2`.
  have hlip_hi : cdf (gaussianReal 0 v) (a + δ) ≤
      cdf (gaussianReal 0 v) a + δ / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    simpa only [cdf_eq_real] using gaussianReal_real_Iic_add_le 0 a hv hδ.le
  have hlip_lo : cdf (gaussianReal 0 v) a ≤
      cdf (gaussianReal 0 v) (a - δ) + δ / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    have h := gaussianReal_real_Iic_add_le 0 (a - δ) hv hδ.le
    simpa only [cdf_eq_real, sub_add_cancel] using h
  have hδ_val : δ / Real.sqrt (2 * Real.pi * (v : ℝ)) = ε / 4 := by
    dsimp [δ]
    have hsq : Real.sqrt (2 * Real.pi * (v : ℝ)) ≠ 0 := by positivity
    field_simp [hsq]
    ring
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lemma 2 on the unit sphere (`lm:CEOs`, `eq:CEOs`, Section 2.3)**: for unit vectors
`‖x‖ = ‖q‖ = 1` with `|⟪x, q⟫| < 1` (i.e. `x ≠ ±q`), `⟪x, h_D(q)⟫ - ⟪x, q⟫ * √(2 ln D)`
converges in distribution to `N(0, 1 - ⟪x, q⟫ ^ 2)`. -/
theorem ceos_asymptotic_cdf_unit {x q : E} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hinner : |⟪x, q⟫| < 1) (a : ℝ) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        (crossPolytopeMeasure E D).real
          {r | ⟪x, crossPolytopeHash hD r q⟫ - ceosMean x q D ≤ a}
      else 0) atTop (𝓝 (cdf (gaussianReal 0 (ceosVar x q)) a)) := by
  have hv : ceosVar x q ≠ 0 := by
    intro h0
    have h1 := ceosVar_coe_of_norm_eq_one hx hq
    rw [h0, NNReal.coe_zero] at h1
    have hsq : ⟪x, q⟫ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ⟪x, q⟫]
    linarith
  exact ceos_asymptotic_cdf x hq hv a

end CEOs

/-! ### Unconditioned CEOs Filter Asymptotics (Actual `D` Gaussian Vectors) -/

section UnconditionedCEOsFilter

/-- **Unconditioned CEOs close-point boundary (`‖x - q‖ = r`)**: for unit `x, q` with
`‖x - q‖ = r ∈ (0, 2)`, the unconditioned survival probability `Pr[⟪x, h_D(q)⟫ ≥ t(r, D)]`
converges to `q₁ = 1 / 2` as `D → ∞`. -/
theorem ceos_unconditioned_close_eq {x q : E} {r : ℝ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hr0 : 0 < r) (hr2 : r < 2) (hdist : ‖x - q‖ = r) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        (crossPolytopeMeasure E D).real
          {r_vec | falconnThreshold r D ≤ ⟪x, crossPolytopeHash hD r_vec q⟫}
      else 0) atTop (𝓝 falconnQ1) := by
  have hinner : ⟪x, q⟫ = 1 - r ^ 2 / 2 := by
    rw [inner_eq_one_sub_half_norm_sub_sq hx hq, hdist]
  have habs : |⟪x, q⟫| < 1 := by
    rw [hinner, abs_lt]
    constructor <;> nlinarith
  have hv : ceosVar x q ≠ 0 := by
    intro h0
    have h1 := ceosVar_coe_of_norm_eq_one hx hq
    rw [h0, NNReal.coe_zero] at h1
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg ⟪x, q⟫]
  have hv_neg : ceosVar (-x) q ≠ 0 := by
    intro h0
    apply hv
    apply NNReal.coe_injective
    have h1 := ceosVar_coe_eq (x := -x) hq
    rw [h0, NNReal.coe_zero, norm_neg, inner_neg_left, neg_sq] at h1
    rw [ceosVar_coe_eq hq, NNReal.coe_zero, ← h1]
  have hcdf := ceos_asymptotic_cdf (-x) hq hv_neg 0
  rw [TauCeti.Probability.cdf_gaussianReal_self 0 hv_neg] at hcdf
  refine hcdf.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  rw [dite_eq_left hD, dite_eq_left hD]
  congr 1
  ext r_vec
  simp only [Set.mem_ofPred_eq, inner_neg_left, ceosMean_eq_inner_mul_sqrt,
    falconnThreshold_eq_mul_sqrt, hinner]
  constructor <;> intro h <;> linarith

/-- **Unconditioned CEOs close-point interior (`‖x - q‖ < r`)**: for unit `x, q` with
`‖x - q‖ < r`, the unconditioned survival probability `Pr[⟪x, h_D(q)⟫ ≥ t(r, D)]` converges to `1`
as `D → ∞`. -/
theorem ceos_unconditioned_close_lt {x q : E} {r : ℝ} (hx : ‖x‖ = 1) (hq : ‖q‖ = 1)
    (hdist : ‖x - q‖ < r) :
    Tendsto (fun D : ℕ ↦ if hD : 0 < D then
        (crossPolytopeMeasure E D).real
          {r_vec | falconnThreshold r D ≤ ⟪x, crossPolytopeHash hD r_vec q⟫}
      else 0) atTop (𝓝 1) := by
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hdist
  set gap : ℝ := ⟪x, q⟫ - (1 - r ^ 2 / 2)
  have hgap : 0 < gap := by
    dsimp [gap]
    rw [inner_eq_one_sub_half_norm_sub_sq hx hq]
    nlinarith [norm_nonneg (x - q)]
  -- Show the failure probability `Pr[⟪x, h_D(q)⟫ < t(r, D)] → 0`.
  have hfail : Tendsto (fun D : ℕ ↦ if hD : 0 < D then
      (crossPolytopeMeasure E D).real
        {r_vec | ⟪x, crossPolytopeHash hD r_vec q⟫ < falconnThreshold r D}
    else 0) atTop (𝓝 0) := by
    have hconc := tendsto_measureReal_abs_maxAbsInner_sub_sqrt_two_log (E := E) hq
      (show (0 : ℝ) < 1 by norm_num)
    have hsqrt_top : Tendsto (fun D : ℕ ↦ Real.sqrt (2 * Real.log (D : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two)
    -- Bound by `Pr[|M_D - √(2 ln D)| ≥ 1] + Pr[U < -(gap * √(2 ln D) - |⟪x, q⟫|)]`.
    have hU_tail : Tendsto (fun D : ℕ ↦
        (gaussianReal 0 (ceosVar x q)).real
          (Iic (-(gap * Real.sqrt (2 * Real.log (D : ℝ)) - |⟪x, q⟫|)))) atTop (𝓝 0) := by
      have harg_bot : Tendsto (fun D : ℕ ↦
          -(gap * Real.sqrt (2 * Real.log (D : ℝ)) - |⟪x, q⟫|)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          ((hsqrt_top.const_mul_atTop hgap).atTop_add tendsto_const_nhds)
      have hcdf_bot : Tendsto (cdf (gaussianReal 0 (ceosVar x q))) atBot (𝓝 0) :=
        tendsto_cdf_atBot _
      exact (hcdf_bot.comp harg_bot).congr fun D ↦ by
        simp only [Function.comp_apply, cdf_eq_real]
    have hsum := hconc.add hU_tail
    rw [add_zero] at hsum
    refine squeeze_zero' ?_ ?_ hsum
    · exact Eventually.of_forall fun D ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]
    · filter_upwards [eventually_gt_atTop 0] with D hD
      rw [dite_eq_left hD, dite_eq_left hD]
      set U : (Fin D → E) → ℝ := fun r_vec ↦ ⟪orthComponent q x, crossPolytopeHash hD r_vec q⟫
      have hsub : {r_vec : Fin D → E | ⟪x, crossPolytopeHash hD r_vec q⟫ < falconnThreshold r D} ⊆
          {r_vec | (1 : ℝ) ≤ |maxAbsInner hD r_vec q - Real.sqrt (2 * Real.log (D : ℝ))|} ∪
          {r_vec | U r_vec ≤ -(gap * Real.sqrt (2 * Real.log (D : ℝ)) - |⟪x, q⟫|)} := by
        intro r_vec hr
        by_cases h1 : (1 : ℝ) ≤ |maxAbsInner hD r_vec q - Real.sqrt (2 * Real.log (D : ℝ))|
        · exact Or.inl h1
        · refine Or.inr ?_
          push Not at h1
          have herr : -|⟪x, q⟫| ≤
              ⟪x, q⟫ * (maxAbsInner hD r_vec q - Real.sqrt (2 * Real.log (D : ℝ))) := by
            have hmul : |⟪x, q⟫ * (maxAbsInner hD r_vec q - Real.sqrt (2 * Real.log (D : ℝ)))| ≤
                |⟪x, q⟫| := by
              rw [abs_mul]
              exact mul_le_of_le_one_right (abs_nonneg _) h1.le
            exact (abs_le.1 hmul).1
          have hdec := inner_crossPolytopeHash_decomp hD r_vec x q
          simp only [Set.mem_ofPred_eq] at hr ⊢
          rw [falconnThreshold_eq_mul_sqrt] at hr
          dsimp [gap, U] at *
          linarith
      have hU_eq : (crossPolytopeMeasure E D).real
          {r_vec | U r_vec ≤ -(gap * Real.sqrt (2 * Real.log (D : ℝ)) - |⟪x, q⟫|)} =
          (gaussianReal 0 (ceosVar x q)).real
            (Iic (-(gap * Real.sqrt (2 * Real.log (D : ℝ)) - |⟪x, q⟫|))) :=
        (hasLaw_orthComponent_crossPolytopeHash hD x hq).measureReal_eq measurableSet_Iic
      rw [← hU_eq]
      exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h1 : Tendsto (fun D : ℕ ↦ 1 - (if hD : 0 < D then
      (crossPolytopeMeasure E D).real
        {r_vec | ⟪x, crossPolytopeHash hD r_vec q⟫ < falconnThreshold r D}
    else 0)) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hfail
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with D hD
  rw [dite_eq_left hD, dite_eq_left hD]
  have hmeas : MeasurableSet
      {r_vec : Fin D → E | falconnThreshold r D ≤ ⟪x, crossPolytopeHash hD r_vec q⟫} :=
    measurableSet_le measurable_const
      ((continuous_const.inner continuous_id).measurable.comp (measurable_crossPolytopeHash hD q))
  have hcompl : {r_vec : Fin D → E | ⟪x, crossPolytopeHash hD r_vec q⟫ < falconnThreshold r D} =
      {r_vec : Fin D → E | falconnThreshold r D ≤ ⟪x, crossPolytopeHash hD r_vec q⟫}ᶜ := by
    ext r_vec; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas]
  ring

/-- **Unconditioned CEOs far-point upper exponent**: for unit `y, q` with `c * r ≤ ‖y - q‖`
(`0 < r`, `1 < c`, `c * r < 2`), the unconditioned CEOs filter survival probability satisfies
`Pr[⟪y, h_D(q)⟫ ≥ t(r, D)] ≤ D ^ (-((1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1)) + ε)` for
every `ε > 0` and all sufficiently large `D`. -/
theorem ceos_unconditioned_far_upper_exponent {y q : E} {c r ε : ℝ} (hy : ‖y‖ = 1) (hq : ‖q‖ = 1)
    (hr : 0 < r) (hc : 1 < c) (hcr : c * r < 2) (hfar : c * r ≤ ‖y - q‖) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ hD : 0 < D,
      (crossPolytopeMeasure E D).real
        {r_vec | falconnThreshold r D ≤ ⟪y, crossPolytopeHash hD r_vec q⟫} ≤
        (D : ℝ) ^ (-((1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1)) + ε) := by
  have hr2 : r < 2 := by nlinarith
  set α : ℝ := 1 - r ^ 2 / 2
  set β : ℝ := ⟪y, q⟫
  have hα_lt1 : α < 1 := by dsimp [α]; nlinarith
  have hα_gt : -1 < α := by dsimp [α]; nlinarith
  have hβ_le : β ≤ 1 - (c * r) ^ 2 / 2 :=
    (le_norm_sub_iff_inner_le_one_sub_half_sq hy hq (mul_pos (one_pos.trans hc) hr).le).1 hfar
  have hβ_ge : -1 ≤ β := by
    have hcs := (abs_le.1 (by simpa [hy, hq] using abs_real_inner_le_norm y q)).1
    exact hcs
  have hαβ : β < α := by
    dsimp [α]
    have hc2 : 1 < c ^ 2 := by nlinarith
    have : r ^ 2 < (c * r) ^ 2 := by rw [mul_pow]; nlinarith [sq_pos_of_pos hr]
    linarith
  set targetExp : ℝ := (1 - 1 / c ^ 2) ^ 2 / (4 / (c ^ 2 * r ^ 2) - 1)
  -- Check antipodal boundary `β = -1` first (`y = -q`).
  rcases eq_or_lt_of_le hβ_ge with hβ_neg1 | hβ_gt_neg1
  · -- When `⟪y, q⟫ = -1`, `y = -q`, so `⟪y, h_D(q)⟫ = -maxAbsInner hD r q ≤ 0`.
    have hyq : y = -q := by
      have hnorm : ‖y + q‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hy, hq]
        change 1 ^ 2 + 2 * β + 1 ^ 2 = 0
        rw [← hβ_neg1]
        ring
      have h0 : ‖y + q‖ = 0 := by nlinarith [norm_nonneg (y + q)]
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 h0)
    -- If `α > 0`, then `t > 0 ≥ ⟪y, h_D(q)⟫`, so probability is `0`!
    -- If `α ≤ 0`, `⟪y, h_D(q)⟫ = -maxAbsInner ≥ α * √(2 ln D) ↔ maxAbsInner ≤ (-α) * √(2 ln D)`
    -- with `0 ≤ -α < 1`, which decays super-polynomially!
    by_cases hα0 : 0 < α
    · filter_upwards [eventually_gt_atTop 1] with D hD1 hD
      have ht : 0 < falconnThreshold r D := by
        rw [falconnThreshold_eq_mul_sqrt]
        have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD1)
        exact mul_pos hα0 (Real.sqrt_pos.2 (by positivity))
      have hempty : {r_vec : Fin D → E |
          falconnThreshold r D ≤ ⟪y, crossPolytopeHash hD r_vec q⟫} = ∅ := by
        ext r_vec
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hyq,
          inner_neg_left, inner_self_crossPolytopeHash]
        linarith [maxAbsInner_nonneg hD r_vec q]
      rw [hempty, measureReal_empty]
      exact (Real.rpow_pos_of_pos (by exact_mod_cast hD) _).le
    · push Not at hα0
      have hnegα0 : 0 ≤ -α := neg_nonneg.2 hα0
      have hnegα1 : -α < 1 := by linarith
      filter_upwards [eventually_measureReal_maxAbsInner_le_rpow_neg (E := E) hq hnegα0 hnegα1
        (targetExp - ε)] with D hsuper hD
      have hset : {r_vec : Fin D → E |
          falconnThreshold r D ≤ ⟪y, crossPolytopeHash hD r_vec q⟫} =
          {r_vec | maxAbsInner hD r_vec q ≤ (-α) * Real.sqrt (2 * Real.log (D : ℝ))} := by
        ext r_vec
        simp only [Set.mem_ofPred_eq, hyq, inner_neg_left, inner_self_crossPolytopeHash,
          falconnThreshold_eq_mul_sqrt, α]
        constructor <;> intro h <;> linarith
      rw [hset]
      convert hsuper hD using 2
      ring
  · -- Main case `-1 < β < α < 1`: optimal positive linear combination `lam * q + mu * y`.
    have h1β2 : 0 < 1 - β ^ 2 := by nlinarith
    -- First show `targetExp ≤ (α - β) ^ 2 / (1 - β ^ 2)` via `strictMonoOn_deltaMuDivSigma`.
    have htarget_le : targetExp ≤ (α - β) ^ 2 / (1 - β ^ 2) := by
      have hny_lt2 : ‖y - q‖ < 2 := by
        have hsq : ‖y - q‖ ^ 2 < 4 := by
          rw [norm_sub_sq_eq_of_norm_eq_one hy hq]
          change 2 - 2 * β < 4
          linarith
        nlinarith [norm_nonneg (y - q)]
      have hmono := (strictMonoOn_deltaMuDivSigma hr).monotoneOn
        ⟨by nlinarith, hcr⟩ ⟨by nlinarith, hny_lt2⟩ hfar
      have hsq_le : deltaMuDivSigma r (c * r) ^ 2 ≤ deltaMuDivSigma r ‖y - q‖ ^ 2 := by
        refine (sq_le_sq₀ (deltaMuDivSigma_nonneg hr.le (by nlinarith))
          (deltaMuDivSigma_nonneg hr.le (by nlinarith))).2 hmono
      have htarget_eq : deltaMuDivSigma r (c * r) ^ 2 = targetExp := by
        have hc0 : 0 < c := one_pos.trans hc
        have h4 : 0 < 4 - c ^ 2 * r ^ 2 := by
          have : (c * r) ^ 2 < 2 ^ 2 :=
            (sq_lt_sq₀ (mul_pos hc0 hr).le (by positivity)).2 hcr
          nlinarith [mul_pow c r 2]
        rw [deltaMuDivSigma_sq_eq (mul_pos hc0 hr) hcr]
        dsimp [targetExp]
        have h4cr : 4 / (c ^ 2 * r ^ 2) - 1 = (4 - c ^ 2 * r ^ 2) / (c ^ 2 * r ^ 2) := by
          field_simp [hc0.ne', hr.ne']
        rw [h4cr]
        field_simp [hc0.ne', hr.ne', h4.ne']
        ring
      have hny_eq : deltaMuDivSigma r ‖y - q‖ ^ 2 = (α - β) ^ 2 / (1 - β ^ 2) := by
        have hden : ‖y - q‖ ^ 2 * (1 - ‖y - q‖ ^ 2 / 4) = 1 - β ^ 2 :=
          (one_sub_inner_sq_eq hy hq).symm
        have hnum : ‖y - q‖ ^ 2 / 2 - r ^ 2 / 2 = α - β := by
          dsimp [α, β]
          rw [inner_eq_one_sub_half_norm_sub_sq hy hq]
          ring
        have hny_pos : 0 < ‖y - q‖ := lt_of_lt_of_le (mul_pos (one_pos.trans hc) hr) hfar
        rw [deltaMuDivSigma_sq_eq hny_pos hny_lt2, hden, hnum]
      rw [← htarget_eq, ← hny_eq]
      exact hsq_le
    -- Pick small `δ ∈ (0, 1)` so the continuous exponent function is within `ε / 2`.
    set fExp : ℝ → ℝ := fun δ ↦ (1 - δ) ^ 2 - 1 + (α - β * (1 - δ)) ^ 2 / (1 - β ^ 2)
    have hf_cont : Continuous fExp := by dsimp [fExp]; fun_prop
    have hf_zero : fExp 0 = (α - β) ^ 2 / (1 - β ^ 2) := by dsimp [fExp]; ring
    have hcont_at : Tendsto fExp (𝓝 0) (𝓝 ((α - β) ^ 2 / (1 - β ^ 2))) := by
      rw [← hf_zero]; exact hf_cont.continuousAt
    have hnear_δ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < α - β * (1 - δ) ∧
        0 < 1 - δ - α * β ∧ (α - β) ^ 2 / (1 - β ^ 2) - ε / 2 < fExp δ := by
      have hαβ_prod : α * β < 1 := by
        have h1 : |α * β| < 1 := by
          rw [abs_mul]
          have hα1 : |α| < 1 := abs_lt.2 ⟨hα_gt, hα_lt1⟩
          have hβ1 : |β| < 1 := abs_lt.2 ⟨hβ_gt_neg1, hαβ.trans hα_lt1⟩
          nlinarith [abs_nonneg α, abs_nonneg β]
        exact (abs_lt.1 h1).2
      have hmem1 : ∀ᶠ δ in 𝓝 (0 : ℝ), (α - β) ^ 2 / (1 - β ^ 2) - ε / 2 < fExp δ :=
        hcont_at.eventually (Ioi_mem_nhds (by linarith))
      have hcont2 : ContinuousAt (fun δ : ℝ ↦ α - β * (1 - δ)) 0 := by fun_prop
      have hmem2 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < α - β * (1 - δ) :=
        hcont2.tendsto.eventually (Ioi_mem_nhds (by simp only [sub_zero, mul_one]; linarith))
      have hcont3 : ContinuousAt (fun δ : ℝ ↦ 1 - δ - α * β) 0 := by fun_prop
      have hmem3 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < 1 - δ - α * β :=
        hcont3.tendsto.eventually (Ioi_mem_nhds (by simp only [sub_zero]; linarith))
      have hmem4 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 :=
        tendsto_id.eventually (Iio_mem_nhds zero_lt_one)
      have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          (((α - β) ^ 2 / (1 - β ^ 2) - ε / 2 < fExp δ ∧ 0 < α - β * (1 - δ)) ∧
            0 < 1 - δ - α * β ∧ δ < 1) :=
        ((hmem1.and hmem2).and (hmem3.and hmem4)).filter_mono nhdsWithin_le_nhds
      obtain ⟨δ, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hδpos⟩ :=
        (hall.and self_mem_nhdsWithin).exists
      exact ⟨δ, hδpos, h4, h2, h3, h1⟩
    obtain ⟨δ, hδ0, hδ1, hμ_pos, hlam_pos, hf_gt⟩ := hnear_δ
    set lam : ℝ := (1 - δ - α * β) / (1 - β ^ 2)
    set mu : ℝ := (α - β * (1 - δ)) / (1 - β ^ 2)
    have hlam : 0 < lam := div_pos hlam_pos h1β2
    have hmu : 0 < mu := div_pos hμ_pos h1β2
    set w : E := lam • q + mu • y
    have hw_sq : ‖w‖ ^ 2 = (1 - δ) ^ 2 + (α - β * (1 - δ)) ^ 2 / (1 - β ^ 2) := by
      dsimp [w]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hq, hy,
        mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm y q]
      change lam ^ 2 + 2 * (lam * (mu * β)) + mu ^ 2 = _
      dsimp [lam, mu]
      field_simp [h1β2.ne']
      ring
    have hw_pos : 0 < ‖w‖ := by
      have : 0 < ‖w‖ ^ 2 := by rw [hw_sq]; positivity
      exact lt_of_le_of_ne (norm_nonneg w) (fun h ↦ by rw [← h] at this; norm_num at this)
    have hcomb_eq : lam * (1 - δ) + mu * α = ‖w‖ ^ 2 := by
      rw [hw_sq]
      dsimp [lam, mu]
      field_simp [h1β2.ne']
      ring
    -- Now combine the super-polynomial lower tail of `maxAbsInner` with union bound over `2 * D`.
    have hsuper := eventually_measureReal_maxAbsInner_le_rpow_neg (E := E) hq
      (sub_nonneg.2 hδ1.le) (by linarith) (targetExp - ε + 1)
    have hD_large : ∀ᶠ D : ℕ in atTop,
        2 * (D : ℝ) ^ (-(fExp δ)) ≤ (1 / 2) * (D : ℝ) ^ (-targetExp + ε) ∧
        (D : ℝ) ^ (-(targetExp - ε + 1)) ≤ (1 / 2) * (D : ℝ) ^ (-targetExp + ε) := by
      have hgap_exp : 0 < fExp δ - (targetExp - ε) := by linarith
      have h1 : Tendsto (fun D : ℕ ↦ 2 * (D : ℝ) ^ (-(fExp δ - (targetExp - ε)))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hgap_exp).comp tendsto_natCast_atTop_atTop).const_mul 2
      have h2 : Tendsto (fun D : ℕ ↦ (D : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_gt_atTop 1,
        h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        h2.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with D hD1 hb1 hb2
      have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans hD1)
      have hpow_pos : 0 < (D : ℝ) ^ (-targetExp + ε) := Real.rpow_pos_of_pos hDpos _
      constructor
      · have heq : 2 * (D : ℝ) ^ (-fExp δ) =
            (2 * (D : ℝ) ^ (-(fExp δ - (targetExp - ε)))) * (D : ℝ) ^ (-targetExp + ε) := by
          rw [mul_assoc, ← Real.rpow_add hDpos]
          congr 2; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hb1.le hpow_pos.le
      · have heq : (D : ℝ) ^ (-(targetExp - ε + 1)) =
            (D : ℝ) ^ (-(1 : ℝ)) * (D : ℝ) ^ (-targetExp + ε) := by
          rw [← Real.rpow_add hDpos]
          congr 1; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hb2.le hpow_pos.le
    filter_upwards [eventually_gt_atTop 1, hsuper, hD_large] with D hD1 hsup ⟨hb1, hb2⟩ hD
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    have hlog : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast hD1)
    set sD : ℝ := Real.sqrt (2 * Real.log (D : ℝ))
    have hsD : 0 < sD := Real.sqrt_pos.2 (by positivity)
    set E_low : Set (Fin D → E) := {r_vec | maxAbsInner hD r_vec q ≤ (1 - δ) * sD}
    set E_pair : Set (Fin D → E) := ⋃ i : Fin D, {r_vec | ‖w‖ ^ 2 * sD ≤ |⟪w, r_vec i⟫|}
    have hsub : {r_vec : Fin D → E |
        falconnThreshold r D ≤ ⟪y, crossPolytopeHash hD r_vec q⟫} ⊆ E_low ∪ E_pair := by
      intro r_vec hr
      by_cases hlow : r_vec ∈ E_low
      · exact Or.inl hlow
      · refine Or.inr ?_
        simp only [E_low, Set.mem_ofPred_eq, not_le] at hlow
        simp only [E_pair, Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨crossPolytopeArgMax hD r_vec q, ?_⟩
        have hq_ge : (1 - δ) * sD ≤ ⟪q, crossPolytopeHash hD r_vec q⟫ := by
          rw [inner_self_crossPolytopeHash]; exact hlow.le
        have hy_ge : α * sD ≤ ⟪y, crossPolytopeHash hD r_vec q⟫ := hr
        have hw_ge : ‖w‖ ^ 2 * sD ≤ ⟪w, crossPolytopeHash hD r_vec q⟫ := by
          dsimp [w]
          rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real]
          calc ‖w‖ ^ 2 * sD = lam * ((1 - δ) * sD) + mu * (α * sD) := by rw [← hcomb_eq]; ring
            _ ≤ lam * ⟪q, crossPolytopeHash hD r_vec q⟫ + mu * ⟪y, crossPolytopeHash hD r_vec q⟫ :=
                add_le_add (mul_le_mul_of_nonneg_left hq_ge hlam.le)
                  (mul_le_mul_of_nonneg_left hy_ge hmu.le)
        have habs_eq : |⟪w, crossPolytopeHash hD r_vec q⟫| =
            |⟪w, r_vec (crossPolytopeArgMax hD r_vec q)⟫| :=
          abs_inner_crossPolytopeHash hD r_vec w q
        rw [← habs_eq]
        exact hw_ge.trans (le_abs_self _)
    -- Bound `(crossPolytopeMeasure E D).real E_pair ≤ 2 * D ^ (-fExp δ)`.
    have hpair_le : (crossPolytopeMeasure E D).real E_pair ≤ 2 * (D : ℝ) ^ (-fExp δ) := by
      have hsum_le : (crossPolytopeMeasure E D).real E_pair ≤
          ∑ i : Fin D, (crossPolytopeMeasure E D).real {r_vec | ‖w‖ ^ 2 * sD ≤ |⟪w, r_vec i⟫|} :=
        measureReal_iUnion_fintype_le _
      refine hsum_le.trans ?_
      have heach (i : Fin D) : (crossPolytopeMeasure E D).real
          {r_vec | ‖w‖ ^ 2 * sD ≤ |⟪w, r_vec i⟫|} ≤
          2 * Real.exp (-(‖w‖ ^ 2 * Real.log (D : ℝ))) := by
        have hlaw := hasLaw_inner_crossPolytopeMeasure (D := D) i w
        have hmeas : MeasurableSet {z : ℝ | ‖w‖ ^ 2 * sD ≤ |z|} :=
          measurableSet_le measurable_const continuous_abs.measurable
        rw [hlaw.measureReal_eq (p := fun z : ℝ ↦ ‖w‖ ^ 2 * sD ≤ |z|) hmeas]
        -- Rescale `N(0, ‖w‖ ^ 2)` to `N(0, 1)`.
        have hmap : gaussianReal 0 (‖w‖₊ ^ 2) = (gaussianReal 0 1).map (fun z : ℝ ↦ ‖w‖ * z) := by
          rw [gaussianReal_map_const_mul, mul_zero, mul_one]
          congr 1
        rw [hmap, map_measureReal_apply (measurable_const_mul ‖w‖) hmeas]
        have hpre : (fun z : ℝ ↦ ‖w‖ * z) ⁻¹' {z : ℝ | ‖w‖ ^ 2 * sD ≤ |z|} =
            {z : ℝ | ‖w‖ * sD ≤ |z|} := by
          ext z
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hw_pos]
          have hrew : ‖w‖ ^ 2 * sD = ‖w‖ * (‖w‖ * sD) := by ring
          rw [hrew, mul_le_mul_iff_right₀ hw_pos]
        rw [hpre]
        have ha : 0 < ‖w‖ * sD := mul_pos hw_pos hsD
        have h2 := measureReal_abs_ge_stdGaussian_le_two_exp ha.le
        have hsq_sD : (‖w‖ * sD) ^ 2 / 2 = ‖w‖ ^ 2 * Real.log (D : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
        rw [neg_div, hsq_sD] at h2
        exact h2
      calc ∑ i : Fin D, (crossPolytopeMeasure E D).real {r_vec | ‖w‖ ^ 2 * sD ≤ |⟪w, r_vec i⟫|}
          ≤ ∑ _i : Fin D, 2 * Real.exp (-(‖w‖ ^ 2 * Real.log (D : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦ heach i
        _ = 2 * ((D : ℝ) * Real.exp (-(‖w‖ ^ 2 * Real.log (D : ℝ)))) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ = 2 * (D : ℝ) ^ (-fExp δ) := by
            congr 1
            rw [Real.rpow_def_of_pos hDpos]
            conv_lhs => arg 1; rw [← Real.exp_log hDpos]
            rw [← Real.exp_add]
            congr 1
            rw [hw_sq]
            dsimp [fExp]
            ring
    calc (crossPolytopeMeasure E D).real
            {r_vec | falconnThreshold r D ≤ ⟪y, crossPolytopeHash hD r_vec q⟫}
        ≤ (crossPolytopeMeasure E D).real (E_low ∪ E_pair) := measureReal_mono hsub
      _ ≤ (crossPolytopeMeasure E D).real E_low + (crossPolytopeMeasure E D).real E_pair :=
          measureReal_union_le _ _
      _ ≤ (D : ℝ) ^ (-(targetExp - ε + 1)) + 2 * (D : ℝ) ^ (-fExp δ) :=
          add_le_add (hsup hD) hpair_le
      _ ≤ (1 / 2) * (D : ℝ) ^ (-targetExp + ε) + (1 / 2) * (D : ℝ) ^ (-targetExp + ε) :=
          add_le_add hb2 hb1
      _ = (D : ℝ) ^ (-targetExp + ε) := by ring

end UnconditionedCEOsFilter

end Papers.arxiv_2206_01382

end
