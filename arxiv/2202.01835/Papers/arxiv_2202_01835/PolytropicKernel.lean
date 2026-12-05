module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andreasson, Markus Kunze, "Static
   Solutions to the Spherically Symmetric Einstein–Vlasov System: A Particle Number–Casimir
   Approach", arXiv:2202.01835, https://arxiv.org/abs/2202.01835, DOI:
   https://doi.org/10.1137/22m1522887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_01835.AuxPhi
public import Papers.arxiv_2202_01835.PolytropicAnsatz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Polytropic Kernel `G`, Derivatives, Cutoff Convexity, and Local Lipschitz Estimate

This module formalizes the singular integral kernel `G(\varepsilon)` associated with the polytropic
Casimir ansatz `\phi(s) = s_+^\sigma`, its representation via the auxiliary integral family
`\Phi_{a, b}(\theta)`, uniform two-regime power-law asymptotics and `C^2` regularity of `G`, `G'`,
`G''` on `(0, \infty)`, the `IsCutoffConvexProfile` proof for `G`, and the local Lipschitz
estimate for `G''` on `[\alpha / \sqrt{2}, q \alpha]`, following Håkan Andréasson and Markus Kunze,
*Static solutions to the spherically symmetric Einstein-Vlasov system: a particle-number-Casimir
approach* (arXiv:2202.01835).

## Main declarations

- **Polytropic kernel `G` and asymptotics**: `polytropicG`, `cutoffTheta`, `polytropicG_eq_auxPhi`,
  `polytropicG_eq_truncated_integral`, `gNearLower`, `gNearUpper`, `gFarLower`, `gFarUpper`,
  `polytropicG_bounds_near`, `polytropicG_bounds_far`, `polytropicG_pos`,
  `continuousOn_polytropicG_Ioi`, `tendsto_polytropicG_zero_right`.
- **First and second derivatives `G'`, `G''`**: `hasDerivAt_polytropicG`,
  `deriv_polytropicG_eq_auxPhi`, `deriv_polytropicG_eq_integral`, `gDerivNearLower`,
  `gDerivNearUpper`, `gDerivFarLower`, `gDerivFarUpper`, `deriv_polytropicG_bounds_near`,
  `deriv_polytropicG_bounds_far`, `hasDerivAt_deriv_polytropicG`, `deriv2_polytropicG_eq_auxPhi`,
  `deriv2_polytropicG_eq_integral`, `gSecondDerivNearLower`, `gSecondDerivNearUpper`,
  `gSecondDerivFarLower`, `gSecondDerivFarUpper`, `deriv2_polytropicG_bounds_near`,
  `deriv2_polytropicG_bounds_far`.
- **`C^2` cutoff convexity and Lipschitz `G''`**: `contDiffOn_polytropicG_Ioi`,
  `isCutoffConvexProfile_polytropicG`, `gSecondDerivLipConst`, `abs_deriv2_polytropicG_sub_le`.

## Source correspondence

- Section 3 (, lines 325--328): `polytropicG`.
- Appendix Section 7.1 (, , , ,
  , , , , ,
  , , , lines 1870--2061):
  `polytropicG_bounds_near`, `polytropicG_bounds_far`, `deriv_polytropicG_eq_integral`,
  `deriv_polytropicG_bounds_near`, `deriv_polytropicG_bounds_far`,
  `deriv2_polytropicG_eq_integral`, `deriv2_polytropicG_bounds_near`,
  `deriv2_polytropicG_bounds_far`, `isCutoffConvexProfile_polytropicG`,
  `abs_deriv2_polytropicG_sub_le`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

section PolytropicKernel

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt zero_le_one]; norm_num

private lemma rpow_le_max_endpoints {x lo hi : ℝ} (hlo : 0 < lo) (hx : x ∈ Set.Icc lo hi)
    (p : ℝ) : x ^ p ≤ max (lo ^ p) (hi ^ p) := by
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_rpow (hlo.le.trans hx.1) hx.2 hp).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hlo hx.1 hp.le).trans (le_max_left _ _)

/-- The polytropic singular integral kernel
`G(\varepsilon) = \int_0^\infty \xi^2 (\alpha - \varepsilon \sqrt{1 + \xi^2})_+^{\sigma + 1}\,d\xi`
for parameters `\alpha > 0` and `\sigma > 0`. -/
noncomputable def polytropicG (α σ ε : ℝ) : ℝ :=
  ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * max (α - ε * Real.sqrt (1 + ξ ^ 2)) 0 ^ (σ + 1)

theorem polytropicG_def (α σ ε : ℝ) :
    polytropicG α σ ε =
      ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * max (α - ε * Real.sqrt (1 + ξ ^ 2)) 0 ^ (σ + 1) := (rfl)

/-- Cutoff vanishing: `G(\varepsilon) = 0` for all `\varepsilon \ge \alpha` when `\alpha > 0`
and `\sigma > -1`. -/
@[simp, grind =] theorem polytropicG_of_ge {α σ ε : ℝ} (hα : 0 < α) (hσ : -1 < σ)
    (hε : α ≤ ε) : polytropicG α σ ε = 0 := by
  rw [polytropicG_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun ξ _ ↦ ?_
  have h1 : 1 ≤ Real.sqrt (1 + ξ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ξ])
  have hle : α - ε * Real.sqrt (1 + ξ ^ 2) ≤ 0 := by nlinarith
  rw [max_eq_right hle, Real.zero_rpow (by linarith : σ + 1 ≠ 0), mul_zero]

/-- Momentum cutoff `\theta(\alpha, \varepsilon) = \sqrt{(\alpha / \varepsilon)^2 - 1}`. -/
noncomputable def cutoffTheta (α ε : ℝ) : ℝ := Real.sqrt ((α / ε) ^ 2 - 1)

theorem cutoffTheta_def (α ε : ℝ) : cutoffTheta α ε = Real.sqrt ((α / ε) ^ 2 - 1) := (rfl)

@[simp, grind =] theorem cutoffTheta_self {α : ℝ} (hα : 0 < α) : cutoffTheta α α = 0 := by
  rw [cutoffTheta_def, div_self hα.ne', one_pow, sub_self, Real.sqrt_zero]

private lemma sq_cutoffTheta {α ε : ℝ} (hε : ε ∈ Set.Ioc 0 α) :
    cutoffTheta α ε ^ 2 = (α / ε) ^ 2 - 1 := by
  rw [cutoffTheta_def, Real.sq_sqrt]
  have h1 : 1 ≤ α / ε := (one_le_div hε.1).2 hε.2
  nlinarith

private lemma sqrt_one_add_sq_cutoffTheta {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioc 0 α) :
    Real.sqrt (1 + cutoffTheta α ε ^ 2) = α / ε := by
  rw [sq_cutoffTheta hε, add_sub_cancel, Real.sqrt_sq (div_pos hα hε.1).le]

private lemma cutoffTheta_pos {α ε : ℝ} (hε : ε ∈ Set.Ioo 0 α) : 0 < cutoffTheta α ε := by
  rw [cutoffTheta_def, Real.sqrt_pos]
  have h1 : 1 < α / ε := (one_lt_div hε.1).2 hε.2
  nlinarith

private lemma cutoffTheta_mem_Icc_of_near {α ε : ℝ} (hα : 0 < α)
    (hε : ε ∈ Set.Icc (α / Real.sqrt 2) α) : cutoffTheta α ε ∈ Set.Icc 0 1 := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hε.1
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩⟩
  have hdiv : α / ε ≤ Real.sqrt 2 := (div_le_iff₀ hε_pos).2 (by
    have h := mul_le_mul_of_nonneg_right hε.1 (Real.sqrt_nonneg 2)
    rwa [div_mul_cancel₀ _ (Real.sqrt_pos.2 zero_lt_two).ne', mul_comm] at h)
  have hsq : (α / ε) ^ 2 ≤ 2 := by
    have := mul_le_mul hdiv hdiv (div_pos hα hε_pos).le (Real.sqrt_nonneg 2)
    rwa [← sq, ← sq, Real.sq_sqrt zero_le_two] at this
  linarith

private lemma one_le_cutoffTheta_of_far {α ε : ℝ} (hα : 0 < α)
    (hε : ε ∈ Set.Ioc 0 (α / Real.sqrt 2)) : 1 ≤ cutoffTheta α ε := by
  rw [cutoffTheta_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hdiv : Real.sqrt 2 ≤ α / ε := (le_div_iff₀ hε.1).2 (by
    have h := mul_le_mul_of_nonneg_right hε.2 (Real.sqrt_nonneg 2)
    rwa [div_mul_cancel₀ _ (Real.sqrt_pos.2 zero_lt_two).ne', mul_comm] at h)
  have hsq : 2 ≤ (α / ε) ^ 2 := by
    have := mul_le_mul hdiv hdiv (Real.sqrt_nonneg 2) (div_pos hα hε.1).le
    rwa [← sq, ← sq, Real.sq_sqrt zero_le_two] at this
  linarith

private lemma hasDerivAt_cutoffTheta {α ε : ℝ} (hε : ε ∈ Set.Ioo 0 α) :
    HasDerivAt (cutoffTheta α) (-(α ^ 2) / (ε ^ 3 * cutoffTheta α ε)) ε := by
  have hq_pos : 0 < (α / ε) ^ 2 - 1 := by
    have h1 : 1 < α / ε := (one_lt_div hε.1).2 hε.2
    nlinarith
  have hdiv : HasDerivAt (fun x : ℝ ↦ α / x) (-(α / ε ^ 2)) ε := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hε.1.ne').const_mul α
  have hsq : HasDerivAt (fun x : ℝ ↦ (α / x) ^ 2 - 1) (2 * (α / ε) * (-(α / ε ^ 2))) ε := by
    simpa using (hdiv.pow 2).sub_const 1
  refine ((Real.hasDerivAt_sqrt hq_pos.ne').comp ε hsq).congr_deriv ?_
  rw [cutoffTheta_def]
  have hne_s : Real.sqrt ((α / ε) ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 hq_pos).ne'
  have hne_ε : ε ≠ 0 := hε.1.ne'
  field_simp

private lemma continuousOn_cutoffTheta_Ioc (α : ℝ) :
    ContinuousOn (cutoffTheta α) (Set.Ioc 0 α) :=
  ContinuousOn.sqrt
    (((continuousOn_const.div continuousOn_id fun _ (hε : _ ∈ Set.Ioc 0 α) ↦ hε.1.ne').pow 2).sub
      continuousOn_const)

private lemma integral_radial_cutoff_eq_auxPhi (a : ℝ) {b α ε : ℝ} (hα : 0 < α)
    (hε : ε ∈ Set.Ioc 0 α) :
    ∫ ξ in Set.Ioi (0 : ℝ),
        ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a *
          (if ξ < cutoffTheta α ε then (α - ε * Real.sqrt (1 + ξ ^ 2)) ^ b else 0) =
      ε ^ b * auxPhi a b (cutoffTheta α ε) := by
  set θ : ℝ := cutoffTheta α ε
  have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
  have hset_eq : (∫ ξ in Set.Ioi (0 : ℝ),
      ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a *
        (if ξ < θ then (α - ε * Real.sqrt (1 + ξ ^ 2)) ^ b else 0)) =
      ∫ ξ in Set.Ioo (0 : ℝ) θ,
        ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a * (α - ε * Real.sqrt (1 + ξ ^ 2)) ^ b := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1; ext ξ
    by_cases h1 : 0 < ξ
    · by_cases h2 : ξ < θ <;> simp [Set.indicator, h1, h2]
    · have hnot : ξ ∉ Set.Ioo 0 θ := fun h ↦ h1 h.1
      simp [Set.indicator, h1, hnot]
  rw [hset_eq, auxPhi_eq_conj_integral a b hθ_nn, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
  have hsq : Real.sqrt (1 + θ ^ 2) = α / ε := sqrt_one_add_sq_cutoffTheta hα hε
  have hsub_nn : 0 ≤ Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2) :=
    sub_nonneg.2 (Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2]))
  have hfact : α - ε * Real.sqrt (1 + ξ ^ 2) =
      ε * (Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2)) := by
    rw [hsq]; field_simp [hε.1.ne']
  rw [hfact, Real.mul_rpow hε.1.le hsub_nn]; ring

/-- Representation `G(\varepsilon) = \varepsilon^{\sigma + 1} \Phi_{0, \sigma + 1}(\theta)`
for `\varepsilon \in (0, \alpha]`, `\alpha > 0`, and `\sigma > -1`. -/
theorem polytropicG_eq_auxPhi {α σ ε : ℝ} (hα : 0 < α) (hσ : -1 < σ) (hε : ε ∈ Set.Ioc 0 α) :
    polytropicG α σ ε = ε ^ (σ + 1) * auxPhi 0 (σ + 1) (cutoffTheta α ε) := by
  rw [polytropicG_def, ← integral_radial_cutoff_eq_auxPhi 0 hα hε]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
  rw [Real.rpow_zero, mul_one]
  have hsq := sqrt_one_add_sq_cutoffTheta hα hε
  by_cases hlt : ξ < cutoffTheta α ε
  · have hpos : 0 ≤ α - ε * Real.sqrt (1 + ξ ^ 2) := by
      have h1 : Real.sqrt (1 + ξ ^ 2) ≤ Real.sqrt (1 + cutoffTheta α ε ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hξ, hlt])
      rw [hsq, le_div_iff₀ hε.1] at h1; linarith
    simp [hlt, max_eq_left hpos]
  · have hle : α - ε * Real.sqrt (1 + ξ ^ 2) ≤ 0 := by
      have hθ_nn : 0 ≤ cutoffTheta α ε := Real.sqrt_nonneg _
      have h1 : Real.sqrt (1 + cutoffTheta α ε ^ 2) ≤ Real.sqrt (1 + ξ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hθ_nn, not_lt.1 hlt])
      rw [hsq, div_le_iff₀ hε.1] at h1; linarith
    simp [hlt, max_eq_right hle, Real.zero_rpow (by linarith : σ + 1 ≠ 0)]

/-- Exact truncated-integral form
`G(\varepsilon) = \int_0^\theta \xi^2 (\alpha - \varepsilon\sqrt{1+\xi^2})^{\sigma+1}\,d\xi`
on `(0, \alpha]`. -/
theorem polytropicG_eq_truncated_integral {α σ ε : ℝ} (hα : 0 < α) (hσ : -1 < σ)
    (hε : ε ∈ Set.Ioc 0 α) :
    polytropicG α σ ε =
      ∫ ξ in Set.Ioo (0 : ℝ) (cutoffTheta α ε),
        ξ ^ 2 * (α - ε * Real.sqrt (1 + ξ ^ 2)) ^ (σ + 1) := by
  have hθ_nn : 0 ≤ cutoffTheta α ε := Real.sqrt_nonneg _
  rw [polytropicG_eq_auxPhi hα hσ hε, auxPhi_eq_conj_integral 0 (σ + 1) hθ_nn, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
  have hsq := sqrt_one_add_sq_cutoffTheta hα hε
  have hsub_nn : 0 ≤ Real.sqrt (1 + cutoffTheta α ε ^ 2) - Real.sqrt (1 + ξ ^ 2) :=
    sub_nonneg.2 (Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2]))
  rw [Real.rpow_zero, mul_one,
    show α - ε * Real.sqrt (1 + ξ ^ 2) =
      ε * (Real.sqrt (1 + cutoffTheta α ε ^ 2) - Real.sqrt (1 + ξ ^ 2)) by
      rw [hsq]; field_simp [hε.1.ne'],
    Real.mul_rpow hε.1.le hsub_nn]
  ring

private lemma near_power_transfer {α ε b p : ℝ} (hα : 0 < α)
    (hε : ε ∈ Set.Icc (α / Real.sqrt 2) α) (hb : -1 < b) (hp : p = (3 + 2 * b) / 2) :
    (1 + 1 / Real.sqrt 2) ^ p * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ p) ≤
        ε ^ b * cutoffTheta α ε ^ (3 + 2 * b) ∧
      ε ^ b * cutoffTheta α ε ^ (3 + 2 * b) ≤
        Real.sqrt 2 ^ (3 + b) * 2 ^ p * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ p) := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hε.1
  have hp_pos : 0 < p := by rw [hp]; linarith
  have hsub_nn : 0 ≤ α - ε := sub_nonneg.2 hε.2
  have hadd_lo : (1 + 1 / Real.sqrt 2) * α ≤ α + ε := by
    have : α / Real.sqrt 2 ≤ ε := hε.1
    linarith [show (1 + 1 / Real.sqrt 2) * α = α + α / Real.sqrt 2 by ring]
  have hadd_hi : α + ε ≤ 2 * α := by linarith [hε.2]
  have hθ_pow : ε ^ b * cutoffTheta α ε ^ (3 + 2 * b) =
      ε ^ (-3 - b) * ((α - ε) * (α + ε)) ^ p := by
    have hq_nn : 0 ≤ (α / ε) ^ 2 - 1 := by
      have h1 : 1 ≤ α / ε := (one_le_div hε_pos).2 hε.2; nlinarith
    have hθ_eq : cutoffTheta α ε ^ (3 + 2 * b) = ((α / ε) ^ 2 - 1) ^ p := by
      rw [cutoffTheta_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hq_nn, hp]; congr 1; ring
    have hfac : (α / ε) ^ 2 - 1 = (α - ε) * (α + ε) / ε ^ 2 := by field_simp [hε_pos.ne']; ring
    have hε2p : (ε ^ 2) ^ p = ε ^ (2 * p) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_pos.le, Nat.cast_ofNat]
    have hcomb : ε ^ b * ε ^ (-(2 * p)) = ε ^ (-3 - b) := by
      rw [← Real.rpow_add hε_pos, hp]; congr 1; ring
    calc
      ε ^ b * cutoffTheta α ε ^ (3 + 2 * b) =
          ε ^ b * (((α - ε) * (α + ε)) ^ p / (ε ^ 2) ^ p) := by
        rw [hθ_eq, hfac, Real.div_rpow (mul_nonneg hsub_nn (by linarith)) (sq_nonneg ε)]
      _ = (ε ^ b * ε ^ (-(2 * p))) * ((α - ε) * (α + ε)) ^ p := by
        rw [hε2p, div_eq_mul_inv, ← Real.rpow_neg hε_pos.le]; ring
      _ = ε ^ (-3 - b) * ((α - ε) * (α + ε)) ^ p := by rw [hcomb]
  have hε_neg : α ^ (-3 - b) ≤ ε ^ (-3 - b) ∧
      ε ^ (-3 - b) ≤ Real.sqrt 2 ^ (3 + b) * α ^ (-3 - b) := by
    have h1 : α ^ (-3 - b) ≤ ε ^ (-3 - b) :=
      Real.rpow_le_rpow_of_nonpos hε_pos hε.2 (by linarith)
    have h2 : ε ^ (-3 - b) ≤ (α / Real.sqrt 2) ^ (-3 - b) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hε.1 (by linarith)
    have h3 : (α / Real.sqrt 2) ^ (-3 - b) = Real.sqrt 2 ^ (3 + b) * α ^ (-3 - b) := by
      rw [Real.div_rpow hα.le (Real.sqrt_nonneg 2), div_eq_mul_inv,
        ← Real.rpow_neg (Real.sqrt_nonneg 2), mul_comm]
      congr 2; ring
    exact ⟨h1, h3 ▸ h2⟩
  have hα_comb : α ^ (-3 - b) * α ^ p = α ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_add hα, hp]; congr 1; ring
  rw [hθ_pow, Real.mul_rpow hsub_nn (by linarith)]
  refine ⟨?_, ?_⟩
  · have hadd_p : (1 + 1 / Real.sqrt 2) ^ p * α ^ p ≤ (α + ε) ^ p := by
      rw [← Real.mul_rpow (by positivity) hα.le]
      exact Real.rpow_le_rpow (by positivity) hadd_lo hp_pos.le
    calc
      (1 + 1 / Real.sqrt 2) ^ p * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ p) =
          α ^ (-3 - b) * (α - ε) ^ p * ((1 + 1 / Real.sqrt 2) ^ p * α ^ p) := by
        rw [← hα_comb]; ring
      _ ≤ ε ^ (-3 - b) * (α - ε) ^ p * (α + ε) ^ p :=
        mul_le_mul (mul_le_mul_of_nonneg_right hε_neg.1 (Real.rpow_nonneg hsub_nn p)) hadd_p
          (by positivity) (mul_nonneg (by positivity) (Real.rpow_nonneg hsub_nn p))
      _ = ε ^ (-3 - b) * ((α - ε) ^ p * (α + ε) ^ p) := by ring
  · have hadd_p : (α + ε) ^ p ≤ 2 ^ p * α ^ p := by
      rw [← Real.mul_rpow zero_le_two hα.le]
      exact Real.rpow_le_rpow (by linarith) hadd_hi hp_pos.le
    calc
      ε ^ (-3 - b) * ((α - ε) ^ p * (α + ε) ^ p) =
          (ε ^ (-3 - b) * (α - ε) ^ p) * (α + ε) ^ p := by ring
      _ ≤ (Real.sqrt 2 ^ (3 + b) * α ^ (-3 - b) * (α - ε) ^ p) * (2 ^ p * α ^ p) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hε_neg.2 (Real.rpow_nonneg hsub_nn p)) hadd_p
          (Real.rpow_nonneg (by linarith) p)
          (mul_nonneg (by positivity) (Real.rpow_nonneg hsub_nn p))
      _ = Real.sqrt 2 ^ (3 + b) * 2 ^ p * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ p) := by
        rw [← hα_comb]; ring

private lemma far_power_transfer {α ε a b : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioc 0 (α / Real.sqrt 2))
    (ha : 0 ≤ a) (hb : -1 < b) :
    (1 / 2 : ℝ) ^ ((3 + b + a) / 2) * (ε ^ (-(3 + a)) * α ^ (3 + b + a)) ≤
        ε ^ b * cutoffTheta α ε ^ (3 + b + a) ∧
      ε ^ b * cutoffTheta α ε ^ (3 + b + a) ≤
        ε ^ (-(3 + a)) * α ^ (3 + b + a) := by
  have hθ_ge : 1 ≤ cutoffTheta α ε := one_le_cutoffTheta_of_far hα hε
  have hθ_sq : (α / ε) ^ 2 - 1 ∈ Set.Icc ((1 / 2) * (α / ε) ^ 2) ((α / ε) ^ 2) := by
    have hε_le : ε ≤ α := hε.2.trans (div_le_self hα.le one_lt_sqrt_two.le)
    have hge1 : 1 ≤ (α / ε) ^ 2 - 1 := by
      have := sq_cutoffTheta ⟨hε.1, hε_le⟩; nlinarith
    exact ⟨by linarith, by linarith⟩
  have hexp_pos : 0 < (3 + b + a) / 2 := by linarith
  have hθ_eq : cutoffTheta α ε ^ (3 + b + a) = ((α / ε) ^ 2 - 1) ^ ((3 + b + a) / 2) := by
    rw [cutoffTheta_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith [hθ_sq.1])]
    congr 1; ring
  have hbase : ((α / ε) ^ 2) ^ ((3 + b + a) / 2) = α ^ (3 + b + a) * ε ^ (-(3 + b + a)) := by
    rw [div_pow, Real.div_rpow (sq_nonneg α) (sq_nonneg ε), ← Real.rpow_natCast α 2,
      ← Real.rpow_natCast ε 2, ← Real.rpow_mul hα.le, ← Real.rpow_mul hε.1.le, Nat.cast_ofNat,
      div_eq_mul_inv, ← Real.rpow_neg hε.1.le]
    congr 2 <;> ring
  have hε_comb : ε ^ b * ε ^ (-(3 + b + a)) = ε ^ (-(3 + a)) := by
    rw [← Real.rpow_add hε.1]; congr 1; ring
  rw [hθ_eq]
  refine ⟨?_, ?_⟩
  · have hlo := Real.rpow_le_rpow (by positivity) hθ_sq.1 hexp_pos.le
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), hbase] at hlo
    calc
      (1 / 2 : ℝ) ^ ((3 + b + a) / 2) * (ε ^ (-(3 + a)) * α ^ (3 + b + a)) =
          ε ^ b * ((1 / 2 : ℝ) ^ ((3 + b + a) / 2) *
            (α ^ (3 + b + a) * ε ^ (-(3 + b + a)))) := by
        rw [← hε_comb]; ring
      _ ≤ ε ^ b * ((α / ε) ^ 2 - 1) ^ ((3 + b + a) / 2) :=
        mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hε.1.le b)
  · have hhi := Real.rpow_le_rpow (by linarith [hθ_sq.1]) hθ_sq.2 hexp_pos.le
    rw [hbase] at hhi
    calc
      ε ^ b * ((α / ε) ^ 2 - 1) ^ ((3 + b + a) / 2) ≤
          ε ^ b * (α ^ (3 + b + a) * ε ^ (-(3 + b + a))) :=
        mul_le_mul_of_nonneg_left hhi (Real.rpow_nonneg hε.1.le b)
      _ = ε ^ (-(3 + a)) * α ^ (3 + b + a) := by rw [← hε_comb]; ring

/-- Lower constant for `G(\varepsilon)` on `[\alpha/\sqrt{2}, \alpha]` (`\alpha`-independent). -/
noncomputable def gNearLower (σ : ℝ) : ℝ :=
  auxPhiLowerSmall 0 (σ + 1) * (1 + 1 / Real.sqrt 2) ^ (5 / 2 + σ)

/-- Upper constant for `G(\varepsilon)` on `[\alpha/\sqrt{2}, \alpha]` (`\alpha`-independent). -/
noncomputable def gNearUpper (σ : ℝ) : ℝ :=
  auxPhiUpperSmall 0 (σ + 1) * (Real.sqrt 2 ^ (4 + σ) * 2 ^ (5 / 2 + σ))

/-- Lower constant for `G(\varepsilon)` on `(0, \alpha/\sqrt{2}]` (`\alpha`-independent). -/
noncomputable def gFarLower (σ : ℝ) : ℝ :=
  auxPhiLowerLarge 0 (σ + 1) * (1 / 2 : ℝ) ^ (2 + σ / 2)

/-- Upper constant for `G(\varepsilon)` on `(0, \alpha/\sqrt{2}]` (`\alpha`-independent). -/
noncomputable def gFarUpper (σ : ℝ) : ℝ := auxPhiUpperLarge 0 (σ + 1)

theorem gNearLower_pos {σ : ℝ} (hσ : -1 < σ) : 0 < gNearLower σ :=
  mul_pos (auxPhiLowerSmall_pos 0 (by linarith)) (by positivity)

theorem gNearUpper_pos {σ : ℝ} (hσ : -1 < σ) : 0 < gNearUpper σ :=
  mul_pos (auxPhiUpperSmall_pos le_rfl (by linarith)) (by positivity)

theorem gFarLower_pos {σ : ℝ} (hσ : -1 < σ) : 0 < gFarLower σ :=
  mul_pos (auxPhiLowerLarge_pos 0 (by linarith)) (by positivity)

theorem gFarUpper_pos {σ : ℝ} (hσ : -1 < σ) : 0 < gFarUpper σ :=
  auxPhiUpperLarge_pos le_rfl (by linarith)

/-- Near-cutoff bound `G(\varepsilon) \sim \alpha^{-3/2} (\alpha - \varepsilon)^{5/2+\sigma}`
on `[\alpha / \sqrt{2}, \alpha]` with `\alpha`-independent constants. -/
theorem polytropicG_bounds_near {α σ ε : ℝ} (hα : 0 < α) (hσ : -1 < σ)
    (hε : ε ∈ Set.Icc (α / Real.sqrt 2) α) :
    gNearLower σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (5 / 2 + σ)) ≤ polytropicG α σ ε ∧
      polytropicG α σ ε ≤ gNearUpper σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (5 / 2 + σ)) := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hε.1
  have hphi := auxPhi_bounds_Icc (a := 0) (b := σ + 1) le_rfl (by linarith)
    (cutoffTheta_mem_Icc_of_near hα hε)
  have htr := near_power_transfer (b := σ + 1) (p := 5 / 2 + σ) hα hε (by linarith) (by ring)
  rw [polytropicG_eq_auxPhi hα hσ ⟨hε_pos, hε.2⟩]
  have hlo : auxPhiLowerSmall 0 (σ + 1) * (ε ^ (σ + 1) * cutoffTheta α ε ^ (3 + 2 * (σ + 1))) ≤
      ε ^ (σ + 1) * auxPhi 0 (σ + 1) (cutoffTheta α ε) := by
    have := mul_le_mul_of_nonneg_left hphi.1 (Real.rpow_nonneg hε_pos.le (σ + 1)); linarith
  have hhi : ε ^ (σ + 1) * auxPhi 0 (σ + 1) (cutoffTheta α ε) ≤
      auxPhiUpperSmall 0 (σ + 1) * (ε ^ (σ + 1) * cutoffTheta α ε ^ (3 + 2 * (σ + 1))) := by
    have := mul_le_mul_of_nonneg_left hphi.2 (Real.rpow_nonneg hε_pos.le (σ + 1)); linarith
  have h31 : 3 + (σ + 1) = 4 + σ := by ring
  refine ⟨?_, ?_⟩
  · calc
      gNearLower σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (5 / 2 + σ)) =
          auxPhiLowerSmall 0 (σ + 1) * ((1 + 1 / Real.sqrt 2) ^ (5 / 2 + σ) *
            (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (5 / 2 + σ))) := by rw [gNearLower]; ring
      _ ≤ auxPhiLowerSmall 0 (σ + 1) * (ε ^ (σ + 1) * cutoffTheta α ε ^ (3 + 2 * (σ + 1))) :=
        mul_le_mul_of_nonneg_left htr.1 (auxPhiLowerSmall_pos 0 (by linarith)).le
      _ ≤ _ := hlo
  · calc
      _ ≤ auxPhiUpperSmall 0 (σ + 1) * (ε ^ (σ + 1) * cutoffTheta α ε ^ (3 + 2 * (σ + 1))) := hhi
      _ ≤ auxPhiUpperSmall 0 (σ + 1) * (Real.sqrt 2 ^ (3 + (σ + 1)) * 2 ^ (5 / 2 + σ) *
            (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (5 / 2 + σ))) :=
        mul_le_mul_of_nonneg_left htr.2 (auxPhiUpperSmall_pos le_rfl (by linarith)).le
      _ = gNearUpper σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (5 / 2 + σ)) := by
        rw [gNearUpper, h31]; ring

/-- Small-`\varepsilon` two-sided bound `G(\varepsilon) \sim \varepsilon^{-3} \alpha^{4 + \sigma}`
on `(0, \alpha / \sqrt{2}]` with `\alpha`-independent constants. -/
theorem polytropicG_bounds_far {α σ ε : ℝ} (hα : 0 < α) (hσ : -1 < σ)
    (hε : ε ∈ Set.Ioc 0 (α / Real.sqrt 2)) :
    gFarLower σ * (ε ^ (-3 : ℝ) * α ^ (4 + σ)) ≤ polytropicG α σ ε ∧
      polytropicG α σ ε ≤ gFarUpper σ * (ε ^ (-3 : ℝ) * α ^ (4 + σ)) := by
  have hε_le : ε ≤ α := hε.2.trans (div_le_self hα.le one_lt_sqrt_two.le)
  have hphi := auxPhi_bounds_Ici (a := 0) (b := σ + 1) le_rfl (by linarith)
    (one_le_cutoffTheta_of_far hα hε)
  have htr := far_power_transfer (a := 0) (b := σ + 1) hα hε le_rfl (by linarith)
  rw [polytropicG_eq_auxPhi hα hσ ⟨hε.1, hε_le⟩]
  have hlo : auxPhiLowerLarge 0 (σ + 1) * (ε ^ (σ + 1) * cutoffTheta α ε ^ (3 + (σ + 1) + 0)) ≤
      ε ^ (σ + 1) * auxPhi 0 (σ + 1) (cutoffTheta α ε) := by
    have := mul_le_mul_of_nonneg_left hphi.1 (Real.rpow_nonneg hε.1.le (σ + 1)); linarith
  have hhi : ε ^ (σ + 1) * auxPhi 0 (σ + 1) (cutoffTheta α ε) ≤
      auxPhiUpperLarge 0 (σ + 1) * (ε ^ (σ + 1) * cutoffTheta α ε ^ (3 + (σ + 1) + 0)) := by
    have := mul_le_mul_of_nonneg_left hphi.2 (Real.rpow_nonneg hε.1.le (σ + 1)); linarith
  have h1 : (3 + (σ + 1) + 0) / 2 = 2 + σ / 2 := by ring
  have h2 : -(3 + (0 : ℝ)) = -3 := by ring
  have h3 : 3 + (σ + 1) + 0 = 4 + σ := by ring
  refine ⟨?_, ?_⟩
  · calc
      gFarLower σ * (ε ^ (-3 : ℝ) * α ^ (4 + σ)) =
          auxPhiLowerLarge 0 (σ + 1) * ((1 / 2 : ℝ) ^ ((3 + (σ + 1) + 0) / 2) *
            (ε ^ (-(3 + (0 : ℝ))) * α ^ (3 + (σ + 1) + 0))) := by
        rw [gFarLower, h1, h2, h3]; ring
      _ ≤ auxPhiLowerLarge 0 (σ + 1) * (ε ^ (σ + 1) * cutoffTheta α ε ^ (3 + (σ + 1) + 0)) :=
        mul_le_mul_of_nonneg_left htr.1 (auxPhiLowerLarge_pos 0 (by linarith)).le
      _ ≤ _ := hlo
  · calc
      _ ≤ auxPhiUpperLarge 0 (σ + 1) * (ε ^ (σ + 1) * cutoffTheta α ε ^ (3 + (σ + 1) + 0)) := hhi
      _ ≤ auxPhiUpperLarge 0 (σ + 1) * (ε ^ (-(3 + (0 : ℝ))) * α ^ (3 + (σ + 1) + 0)) :=
        mul_le_mul_of_nonneg_left htr.2 (auxPhiUpperLarge_pos le_rfl (by linarith)).le
      _ = gFarUpper σ * (ε ^ (-3 : ℝ) * α ^ (4 + σ)) := by rw [gFarUpper, h2, h3]

/-- Strict positivity `G(\varepsilon) > 0` for `\varepsilon \in (0, \alpha)`. -/
theorem polytropicG_pos {α σ ε : ℝ} (hα : 0 < α) (hσ : -1 < σ) (hε : ε ∈ Set.Ioo 0 α) :
    0 < polytropicG α σ ε := by
  rw [polytropicG_eq_auxPhi hα hσ ⟨hε.1, hε.2.le⟩]
  exact mul_pos (Real.rpow_pos_of_pos hε.1 _) (auxPhi_pos le_rfl (by linarith) (cutoffTheta_pos hε))

/-- Continuity of `G` on `(0, \infty)`. -/
theorem continuousOn_polytropicG_Ioi {α σ : ℝ} (hα : 0 < α) (hσ : -1 < σ) :
    ContinuousOn (polytropicG α σ) (Set.Ioi 0) := by
  have h1 : ContinuousOn (fun ε : ℝ ↦ ε ^ (σ + 1) * auxPhi 0 (σ + 1) (cutoffTheta α ε))
      (Set.Ioc 0 α) :=
    (continuousOn_id.rpow_const fun _ (hε : _ ∈ Set.Ioc 0 α) ↦ Or.inl hε.1.ne').mul
      ((continuous_auxPhi 0 (by linarith)).comp_continuousOn (continuousOn_cutoffTheta_Ioc α))
  have hleft : ContinuousOn (polytropicG α σ) (Set.Ioc 0 α) :=
    h1.congr fun ε hε ↦ polytropicG_eq_auxPhi hα hσ hε
  have hright : ContinuousOn (polytropicG α σ) (Set.Ici α) :=
    continuousOn_const.congr fun ε hε ↦ polytropicG_of_ge hα hσ hε
  intro ε hε
  rcases lt_trichotomy ε α with hlt | rfl | hgt
  · exact (hleft.continuousAt (Ioc_mem_nhds hε hlt)).continuousWithinAt
  · refine (continuousAt_iff_continuous_left_right.2 ⟨?_, hright ε le_rfl⟩).continuousWithinAt
    exact (hleft ε ⟨hε, le_rfl⟩).mono_left (nhdsWithin_le_iff.2 (Ioc_mem_nhdsLE hε))
  · exact (hright.continuousAt (Ici_mem_nhds hgt)).continuousWithinAt

/-- Divergence `G(\varepsilon) \to +\infty` as `\varepsilon \to 0^+`. -/
theorem tendsto_polytropicG_zero_right {α σ : ℝ} (hα : 0 < α) (hσ : -1 < σ) :
    Tendsto (polytropicG α σ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hc : 0 < gFarLower σ * α ^ (4 + σ) := mul_pos (gFarLower_pos hσ) (Real.rpow_pos_of_pos hα _)
  have hinv3 : Tendsto (fun ε : ℝ ↦ ε ^ (-3 : ℝ)) (𝓝[>] 0) atTop := by
    have hcube : Tendsto (fun ε : ℝ ↦ ε ^ 3) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using ((continuous_pow 3).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using pow_pos hε 3⟩
    refine (tendsto_inv_nhdsGT_zero.comp hcube).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_apply]
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast]
  refine tendsto_atTop_mono' _ ?_ (hinv3.const_mul_atTop hc)
  filter_upwards [Ioc_mem_nhdsGT (div_pos hα (Real.sqrt_pos.2 zero_lt_two))] with ε hε
  have h := (polytropicG_bounds_far hα hσ hε).1
  linarith [show gFarLower σ * (ε ^ (-3 : ℝ) * α ^ (4 + σ)) =
    gFarLower σ * α ^ (4 + σ) * ε ^ (-3 : ℝ) by ring]

/-! ### Part 2: Derivatives `G'`, `G''`, cutoff convexity, and Lipschitz `G''` -/

private lemma hasDerivAt_of_left_right {f : ℝ → ℝ} {f' a : ℝ}
    (hL : HasDerivWithinAt f f' (Set.Iic a) a) (hR : HasDerivWithinAt f f' (Set.Ici a) a) :
    HasDerivAt f f' a := by
  rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  refine ⟨?_, ?_⟩
  · exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1
      (hasDerivWithinAt_Iio_iff_Iic.2 hL)
  · exact (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hasDerivWithinAt_Ioi_iff_Ici.2 hR)

private lemma hasDerivAt_eps_rpow_mul_auxPhi (a : ℝ) {b α ε : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hε : ε ∈ Set.Ioo 0 α) :
    HasDerivAt (fun x : ℝ ↦ x ^ b * auxPhi a b (cutoffTheta α x))
      (-b * ε ^ (b - 1) * auxPhi (a + 1) (b - 1) (cutoffTheta α ε)) ε := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ b) (b * ε ^ (b - 1)) ε :=
    Real.hasDerivAt_rpow_const (Or.inl hε.1.ne')
  have hθ_pos : 0 < cutoffTheta α ε := cutoffTheta_pos hε
  have hphi : HasDerivAt (fun x : ℝ ↦ auxPhi a b (cutoffTheta α x))
      ((b * cutoffTheta α ε / Real.sqrt (1 + cutoffTheta α ε ^ 2) *
          auxPhi a (b - 1) (cutoffTheta α ε)) *
        (-(α ^ 2) / (ε ^ 3 * cutoffTheta α ε))) ε :=
    (hasDerivAt_auxPhi a hb hθ_pos).comp ε (hasDerivAt_cutoffTheta hε)
  refine (hpow.mul hphi).congr_deriv ?_
  have hsq : Real.sqrt (1 + cutoffTheta α ε ^ 2) = α / ε :=
    sqrt_one_add_sq_cutoffTheta hα ⟨hε.1, hε.2.le⟩
  have hshift := auxPhi_sub_sqrt_mul_auxPhi a hb hθ_pos.le
  have hpow_split : ε ^ b = ε ^ (b - 1) * ε := by rw [← Real.rpow_add_one hε.1.ne', sub_add_cancel]
  have hθ_ne : cutoffTheta α ε ≠ 0 := hθ_pos.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hε_ne : ε ≠ 0 := hε.1.ne'
  have hsimp : b * cutoffTheta α ε / (α / ε) * auxPhi a (b - 1) (cutoffTheta α ε) *
      (-(α ^ 2) / (ε ^ 3 * cutoffTheta α ε)) =
      -(b * (α / ε) / ε) * auxPhi a (b - 1) (cutoffTheta α ε) := by
    field_simp
  rw [hsq, hsimp, hpow_split]
  have hcomb : b * ε ^ (b - 1) * auxPhi a b (cutoffTheta α ε) +
      ε ^ (b - 1) * ε * (-(b * (α / ε) / ε) * auxPhi a (b - 1) (cutoffTheta α ε)) =
      b * ε ^ (b - 1) * (auxPhi a b (cutoffTheta α ε) -
        Real.sqrt (1 + cutoffTheta α ε ^ 2) * auxPhi a (b - 1) (cutoffTheta α ε)) := by
    rw [hsq]; field_simp; ring
  rw [hcomb, hshift]; ring

/-- First derivative `G'(\varepsilon)` on `(0, \infty)`:
`G'(\varepsilon) = -(\sigma + 1) \varepsilon^\sigma \Phi_{1, \sigma}(\theta)` on `(0, \alpha)`
and `0` on `[\alpha, \infty)`. -/
theorem hasDerivAt_polytropicG {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hε : 0 < ε) :
    HasDerivAt (polytropicG α σ)
      (if ε < α then -((σ + 1) * ε ^ σ * auxPhi 1 σ (cutoffTheta α ε)) else 0) ε := by
  rcases lt_trichotomy ε α with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    have hd := hasDerivAt_eps_rpow_mul_auxPhi 0 (b := σ + 1) (by linarith) hα ⟨hε, hlt⟩
    rw [zero_add, add_sub_cancel_right] at hd
    refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hε hlt] with x hx
      using polytropicG_eq_auxPhi hα (by linarith) ⟨hx.1, hx.2.le⟩
  · simp only [lt_irrefl, ↓reduceIte]
    have hR : HasDerivWithinAt (polytropicG ε σ) 0 (Set.Ici ε) ε :=
      (hasDerivWithinAt_const ε (Set.Ici ε) (0 : ℝ)).congr
        (fun x hx ↦ polytropicG_of_ge hε (by linarith) hx)
        (polytropicG_of_ge hε (by linarith) le_rfl)
    have hL : HasDerivWithinAt (polytropicG ε σ) 0 (Set.Iic ε) ε := by
      rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
      refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ ↦
        gNearUpper σ * ε ^ (-3 / 2 : ℝ) * (ε - x) ^ (3 / 2 + σ)) (𝓝[<] ε) (𝓝 0) by
          have hsub : Tendsto (fun x : ℝ ↦ ε - x) (𝓝[<] ε) (𝓝 0) := by
            simpa using ((tendsto_const_nhds (x := ε)).sub
              (continuous_id.continuousAt (x := ε)).tendsto).mono_left nhdsWithin_le_nhds
          have hpow : Tendsto (fun x : ℝ ↦ (ε - x) ^ (3 / 2 + σ)) (𝓝[<] ε) (𝓝 0) := by
            have hc := (Real.continuousAt_rpow_const 0 (3 / 2 + σ) (Or.inr (by linarith))).tendsto
            rw [Real.zero_rpow (by linarith : 3 / 2 + σ ≠ 0)] at hc
            exact hc.comp hsub
          simpa using hpow.const_mul (gNearUpper σ * ε ^ (-3 / 2 : ℝ)))
      filter_upwards [Ioo_mem_nhdsLT (div_lt_self hε one_lt_sqrt_two)] with x hx
      rw [Real.norm_eq_abs, slope_def_field, polytropicG_of_ge hε (by linarith) le_rfl, sub_zero,
        abs_div, abs_of_pos (polytropicG_pos (σ := σ) hε (by linarith)
          ⟨lt_trans (by positivity) hx.1, hx.2⟩),
        abs_of_neg (sub_neg.2 hx.2), neg_sub]
      have hup := (polytropicG_bounds_near (σ := σ) hε (by linarith) ⟨hx.1.le, hx.2.le⟩).2
      have hsub_pos : 0 < ε - x := sub_pos.2 hx.2
      rw [div_le_iff₀ hsub_pos]
      have hpow_mul : (ε - x) ^ (3 / 2 + σ) * (ε - x) = (ε - x) ^ (5 / 2 + σ) := by
        rw [← Real.rpow_add_one hsub_pos.ne']; congr 1; ring
      linarith [show gNearUpper σ * ε ^ (-3 / 2 : ℝ) * (ε - x) ^ (3 / 2 + σ) * (ε - x) =
        gNearUpper σ * (ε ^ (-3 / 2 : ℝ) * (ε - x) ^ (5 / 2 + σ)) by rw [mul_assoc, hpow_mul]; ring]
    exact hasDerivAt_of_left_right hL hR
  · simp only [not_lt.2 hgt.le, ↓reduceIte]
    refine (hasDerivAt_const ε (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx using polytropicG_of_ge hα (by linarith) hx.le

/-- Identity `G'(\varepsilon) = -(\sigma + 1) \varepsilon^\sigma \Phi_{1, \sigma}(\theta)`
on `(0, \alpha]`. -/
theorem deriv_polytropicG_eq_auxPhi {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hε : ε ∈ Set.Ioc 0 α) :
    deriv (polytropicG α σ) ε = -((σ + 1) * ε ^ σ * auxPhi 1 σ (cutoffTheta α ε)) := by
  rw [(hasDerivAt_polytropicG hα hσ hε.1).deriv]
  rcases eq_or_lt_of_le hε.2 with rfl | hlt
  · simp [cutoffTheta_self hα]
  · simp [hlt]

/-- Integral representation
`G'(\varepsilon) = -(\sigma + 1) \int_0^\infty \xi^2 \sqrt{1 + \xi^2}
(\alpha - \varepsilon \sqrt{1 + \xi^2})_+^\sigma \, d\xi` on `(0, \alpha]`. -/
theorem deriv_polytropicG_eq_integral {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Ioc 0 α) :
    deriv (polytropicG α σ) ε =
      -(σ + 1) * ∫ ξ in Set.Ioi (0 : ℝ),
        ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) * max (α - ε * Real.sqrt (1 + ξ ^ 2)) 0 ^ σ := by
  rw [deriv_polytropicG_eq_auxPhi hα hσ hε]
  have hrad := integral_radial_cutoff_eq_auxPhi 1 (b := σ) hα hε
  have heq : (∫ ξ in Set.Ioi (0 : ℝ),
      ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) * max (α - ε * Real.sqrt (1 + ξ ^ 2)) 0 ^ σ) =
      ε ^ σ * auxPhi 1 σ (cutoffTheta α ε) := by
    rw [← hrad]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
    rw [Real.rpow_one]
    have hsq := sqrt_one_add_sq_cutoffTheta hα hε
    by_cases hlt : ξ < cutoffTheta α ε
    · have hpos : 0 ≤ α - ε * Real.sqrt (1 + ξ ^ 2) := by
        have h1 : Real.sqrt (1 + ξ ^ 2) ≤ Real.sqrt (1 + cutoffTheta α ε ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hξ, hlt])
        rw [hsq, le_div_iff₀ hε.1] at h1; linarith
      simp [hlt, max_eq_left hpos]
    · have hle : α - ε * Real.sqrt (1 + ξ ^ 2) ≤ 0 := by
        have hθ_nn : 0 ≤ cutoffTheta α ε := Real.sqrt_nonneg _
        have h1 : Real.sqrt (1 + cutoffTheta α ε ^ 2) ≤ Real.sqrt (1 + ξ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hθ_nn, not_lt.1 hlt])
        rw [hsq, div_le_iff₀ hε.1] at h1; linarith
      simp [hlt, max_eq_right hle, Real.zero_rpow hσ.ne']
  rw [heq]; ring

/-- Lower constant for `|G'(\varepsilon)|` on `[\alpha/\sqrt{2}, \alpha]`. -/
noncomputable def gDerivNearLower (σ : ℝ) : ℝ :=
  (σ + 1) * auxPhiLowerSmall 1 σ * (1 + 1 / Real.sqrt 2) ^ (3 / 2 + σ)

/-- Upper constant for `|G'(\varepsilon)|` on `[\alpha/\sqrt{2}, \alpha]`. -/
noncomputable def gDerivNearUpper (σ : ℝ) : ℝ :=
  (σ + 1) * auxPhiUpperSmall 1 σ * (Real.sqrt 2 ^ (3 + σ) * 2 ^ (3 / 2 + σ))

/-- Lower constant for `|G'(\varepsilon)|` on `(0, \alpha/\sqrt{2}]`. -/
noncomputable def gDerivFarLower (σ : ℝ) : ℝ :=
  (σ + 1) * auxPhiLowerLarge 1 σ * (1 / 2 : ℝ) ^ (2 + σ / 2)

/-- Upper constant for `|G'(\varepsilon)|` on `(0, \alpha/\sqrt{2}]`. -/
noncomputable def gDerivFarUpper (σ : ℝ) : ℝ := (σ + 1) * auxPhiUpperLarge 1 σ

theorem gDerivNearLower_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gDerivNearLower σ :=
  mul_pos (mul_pos (by linarith) (auxPhiLowerSmall_pos 1 (by linarith))) (by positivity)

theorem gDerivNearUpper_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gDerivNearUpper σ :=
  mul_pos (mul_pos (by linarith) (auxPhiUpperSmall_pos zero_le_one (by linarith))) (by positivity)

theorem gDerivFarLower_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gDerivFarLower σ :=
  mul_pos (mul_pos (by linarith) (auxPhiLowerLarge_pos 1 (by linarith))) (by positivity)

theorem gDerivFarUpper_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gDerivFarUpper σ :=
  mul_pos (by linarith) (auxPhiUpperLarge_pos zero_le_one (by linarith))

/-- Near-cutoff two-sided estimate for `G'(\varepsilon)` on `[\alpha/\sqrt{2}, \alpha]`. -/
theorem deriv_polytropicG_bounds_near {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Icc (α / Real.sqrt 2) α) :
    -(gDerivNearUpper σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (3 / 2 + σ))) ≤
        deriv (polytropicG α σ) ε ∧
      deriv (polytropicG α σ) ε ≤
        -(gDerivNearLower σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (3 / 2 + σ))) := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hε.1
  have hphi := auxPhi_bounds_Icc (a := 1) (b := σ) zero_le_one (by linarith)
    (cutoffTheta_mem_Icc_of_near hα hε)
  have htr := near_power_transfer (b := σ) (p := 3 / 2 + σ) hα hε (by linarith) (by ring)
  rw [deriv_polytropicG_eq_auxPhi hα hσ ⟨hε_pos, hε.2⟩]
  have hlo : gDerivNearLower σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (3 / 2 + σ)) ≤
      (σ + 1) * ε ^ σ * auxPhi 1 σ (cutoffTheta α ε) := by
    have h1 := mul_le_mul_of_nonneg_left htr.1 (mul_pos (by linarith : 0 < σ + 1)
      (auxPhiLowerSmall_pos 1 (b := σ) (by linarith))).le
    have h2 := mul_le_mul_of_nonneg_left hphi.1
      (mul_nonneg (by linarith : 0 ≤ σ + 1) (Real.rpow_nonneg hε_pos.le σ))
    rw [gDerivNearLower]; linarith
  have hhi : (σ + 1) * ε ^ σ * auxPhi 1 σ (cutoffTheta α ε) ≤
      gDerivNearUpper σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (3 / 2 + σ)) := by
    have h1 := mul_le_mul_of_nonneg_left hphi.2
      (mul_nonneg (by linarith : 0 ≤ σ + 1) (Real.rpow_nonneg hε_pos.le σ))
    have h2 := mul_le_mul_of_nonneg_left htr.2 (mul_pos (by linarith : 0 < σ + 1)
      (auxPhiUpperSmall_pos (a := 1) (b := σ) zero_le_one (by linarith))).le
    rw [gDerivNearUpper]; linarith
  exact ⟨by linarith, by linarith⟩

/-- Small-`\varepsilon` two-sided estimate for `G'(\varepsilon)` on `(0, \alpha/\sqrt{2}]`. -/
theorem deriv_polytropicG_bounds_far {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Ioc 0 (α / Real.sqrt 2)) :
    -(gDerivFarUpper σ * (ε ^ (-4 : ℝ) * α ^ (4 + σ))) ≤ deriv (polytropicG α σ) ε ∧
      deriv (polytropicG α σ) ε ≤ -(gDerivFarLower σ * (ε ^ (-4 : ℝ) * α ^ (4 + σ))) := by
  have hε_le : ε ≤ α := hε.2.trans (div_le_self hα.le one_lt_sqrt_two.le)
  have hphi := auxPhi_bounds_Ici (a := 1) (b := σ) zero_le_one (by linarith)
    (one_le_cutoffTheta_of_far hα hε)
  have htr := far_power_transfer (a := 1) (b := σ) hα hε zero_le_one (by linarith)
  rw [deriv_polytropicG_eq_auxPhi hα hσ ⟨hε.1, hε_le⟩]
  have h1 : (3 + σ + 1) / 2 = 2 + σ / 2 := by ring
  have h2 : -(3 + (1 : ℝ)) = -4 := by ring
  have h3 : 3 + σ + 1 = 4 + σ := by ring
  have hlo : gDerivFarLower σ * (ε ^ (-4 : ℝ) * α ^ (4 + σ)) ≤
      (σ + 1) * ε ^ σ * auxPhi 1 σ (cutoffTheta α ε) := by
    have ha := mul_le_mul_of_nonneg_left htr.1 (mul_pos (by linarith : 0 < σ + 1)
      (auxPhiLowerLarge_pos 1 (b := σ) (by linarith))).le
    have hb := mul_le_mul_of_nonneg_left hphi.1
      (mul_nonneg (by linarith : 0 ≤ σ + 1) (Real.rpow_nonneg hε.1.le σ))
    rw [gDerivFarLower, ← h1, ← h2, ← h3]; linarith
  have hhi : (σ + 1) * ε ^ σ * auxPhi 1 σ (cutoffTheta α ε) ≤
      gDerivFarUpper σ * (ε ^ (-4 : ℝ) * α ^ (4 + σ)) := by
    have ha := mul_le_mul_of_nonneg_left hphi.2
      (mul_nonneg (by linarith : 0 ≤ σ + 1) (Real.rpow_nonneg hε.1.le σ))
    have hb := mul_le_mul_of_nonneg_left htr.2 (mul_pos (by linarith : 0 < σ + 1)
      (auxPhiUpperLarge_pos (a := 1) (b := σ) zero_le_one (by linarith))).le
    rw [gDerivFarUpper, ← h2, ← h3]; linarith
  exact ⟨by linarith, by linarith⟩

/-- Second derivative formula for `G''(\varepsilon)` on `(0, \infty)`:
`G''(\varepsilon) = \sigma (\sigma + 1) \varepsilon^{\sigma - 1} \Phi_{2, \sigma - 1}(\theta)` on
`(0, \alpha)` and `0` on `[\alpha, \infty)`. -/
theorem hasDerivAt_deriv_polytropicG {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hε : 0 < ε) :
    HasDerivAt (deriv (polytropicG α σ))
      (if ε < α then σ * (σ + 1) * ε ^ (σ - 1) * auxPhi 2 (σ - 1) (cutoffTheta α ε) else 0) ε := by
  rcases lt_trichotomy ε α with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte]
    have hd := (hasDerivAt_eps_rpow_mul_auxPhi 1 (b := σ) hσ hα ⟨hε, hlt⟩).const_mul (-(σ + 1))
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hd
    refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hε hlt] with x hx
      using (deriv_polytropicG_eq_auxPhi hα hσ ⟨hx.1, hx.2.le⟩).trans (by ring)
  · simp only [lt_irrefl, ↓reduceIte]
    have hzero : ∀ x ≥ ε, deriv (polytropicG ε σ) x = 0 := fun x hx ↦ by
      rw [(hasDerivAt_polytropicG hε hσ (hε.trans_le hx)).deriv]
      simp only [not_lt.2 hx, ↓reduceIte]
    have hR : HasDerivWithinAt (deriv (polytropicG ε σ)) 0 (Set.Ici ε) ε :=
      (hasDerivWithinAt_const ε (Set.Ici ε) (0 : ℝ)).congr (fun x hx ↦ hzero x hx) (hzero ε le_rfl)
    have hL : HasDerivWithinAt (deriv (polytropicG ε σ)) 0 (Set.Iic ε) ε := by
      rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
      refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ ↦
        gDerivNearUpper σ * ε ^ (-3 / 2 : ℝ) * (ε - x) ^ (1 / 2 + σ)) (𝓝[<] ε) (𝓝 0) by
          have hsub : Tendsto (fun x : ℝ ↦ ε - x) (𝓝[<] ε) (𝓝 0) := by
            simpa using ((tendsto_const_nhds (x := ε)).sub
              (continuous_id.continuousAt (x := ε)).tendsto).mono_left nhdsWithin_le_nhds
          have hpow : Tendsto (fun x : ℝ ↦ (ε - x) ^ (1 / 2 + σ)) (𝓝[<] ε) (𝓝 0) := by
            have hc := (Real.continuousAt_rpow_const 0 (1 / 2 + σ) (Or.inr (by linarith))).tendsto
            rw [Real.zero_rpow (by linarith : 1 / 2 + σ ≠ 0)] at hc
            exact hc.comp hsub
          simpa using hpow.const_mul (gDerivNearUpper σ * ε ^ (-3 / 2 : ℝ)))
      filter_upwards [Ioo_mem_nhdsLT (div_lt_self hε one_lt_sqrt_two)] with x hx
      have hbd := deriv_polytropicG_bounds_near (σ := σ) hε hσ ⟨hx.1.le, hx.2.le⟩
      have hsub_pos : 0 < ε - x := sub_pos.2 hx.2
      have hneg : deriv (polytropicG ε σ) x ≤ 0 :=
        hbd.2.trans (neg_nonpos.2 (mul_nonneg (gDerivNearLower_pos hσ).le (by positivity)))
      rw [Real.norm_eq_abs, slope_def_field, hzero ε le_rfl, sub_zero, abs_div,
        abs_of_nonpos hneg, abs_of_neg (sub_neg.2 hx.2), neg_sub, div_le_iff₀ hsub_pos]
      have hpow_mul : (ε - x) ^ (1 / 2 + σ) * (ε - x) = (ε - x) ^ (3 / 2 + σ) := by
        rw [← Real.rpow_add_one hsub_pos.ne']; congr 1; ring
      linarith [show gDerivNearUpper σ * ε ^ (-3 / 2 : ℝ) * (ε - x) ^ (1 / 2 + σ) * (ε - x) =
        gDerivNearUpper σ * (ε ^ (-3 / 2 : ℝ) * (ε - x) ^ (3 / 2 + σ)) by
          rw [mul_assoc, hpow_mul]; ring]
    exact hasDerivAt_of_left_right hL hR
  · simp only [not_lt.2 hgt.le, ↓reduceIte]
    refine (hasDerivAt_const ε (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x hx
    rw [(hasDerivAt_polytropicG hα hσ (hα.trans hx)).deriv]
    simp only [not_lt.2 hx.le, ↓reduceIte]

/-- Second derivative identity
`G''(\varepsilon) = \sigma (\sigma + 1) \varepsilon^{\sigma - 1} \Phi_{2, \sigma - 1}(\theta)`
on `(0, \alpha]`. -/
theorem deriv2_polytropicG_eq_auxPhi {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Ioc 0 α) :
    deriv (deriv (polytropicG α σ)) ε =
      σ * (σ + 1) * ε ^ (σ - 1) * auxPhi 2 (σ - 1) (cutoffTheta α ε) := by
  rw [(hasDerivAt_deriv_polytropicG hα hσ hε.1).deriv]
  rcases eq_or_lt_of_le hε.2 with rfl | hlt
  · simp [cutoffTheta_self hα]
  · simp [hlt]

/-- Integral representation
`G''(\varepsilon) = \sigma (\sigma + 1) \int_0^\infty \xi^2 (1 + \xi^2)
(\alpha - \varepsilon \sqrt{1 + \xi^2})_+^{\sigma - 1} \, d\xi` on `(0, \alpha]`, supported on
`\{\xi > 0 : \xi < \theta\}`. -/
theorem deriv2_polytropicG_eq_integral {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Ioc 0 α) :
    deriv (deriv (polytropicG α σ)) ε =
      σ * (σ + 1) * ∫ ξ in Set.Ioi (0 : ℝ),
        ξ ^ 2 * (1 + ξ ^ 2) *
          (if ξ < cutoffTheta α ε then (α - ε * Real.sqrt (1 + ξ ^ 2)) ^ (σ - 1) else 0) := by
  rw [deriv2_polytropicG_eq_auxPhi hα hσ hε]
  have hrad := integral_radial_cutoff_eq_auxPhi 2 (b := σ - 1) hα hε
  have heq : (∫ ξ in Set.Ioi (0 : ℝ),
      ξ ^ 2 * (1 + ξ ^ 2) *
        (if ξ < cutoffTheta α ε then (α - ε * Real.sqrt (1 + ξ ^ 2)) ^ (σ - 1) else 0)) =
      ε ^ (σ - 1) * auxPhi 2 (σ - 1) (cutoffTheta α ε) := by
    rw [← hrad]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (by positivity)]
  rw [heq]; ring

/-- Lower constant for `G''(\varepsilon)` on `[\alpha/\sqrt{2}, \alpha]`. -/
noncomputable def gSecondDerivNearLower (σ : ℝ) : ℝ :=
  σ * (σ + 1) * auxPhiLowerSmall 2 (σ - 1) * (1 + 1 / Real.sqrt 2) ^ (1 / 2 + σ)

/-- Upper constant for `G''(\varepsilon)` on `[\alpha/\sqrt{2}, \alpha]`. -/
noncomputable def gSecondDerivNearUpper (σ : ℝ) : ℝ :=
  σ * (σ + 1) * auxPhiUpperSmall 2 (σ - 1) * (Real.sqrt 2 ^ (2 + σ) * 2 ^ (1 / 2 + σ))

/-- Lower constant for `G''(\varepsilon)` on `(0, \alpha/\sqrt{2}]`. -/
noncomputable def gSecondDerivFarLower (σ : ℝ) : ℝ :=
  σ * (σ + 1) * auxPhiLowerLarge 2 (σ - 1) * (1 / 2 : ℝ) ^ (2 + σ / 2)

/-- Upper constant for `G''(\varepsilon)` on `(0, \alpha/\sqrt{2}]`. -/
noncomputable def gSecondDerivFarUpper (σ : ℝ) : ℝ := σ * (σ + 1) * auxPhiUpperLarge 2 (σ - 1)

theorem gSecondDerivNearLower_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gSecondDerivNearLower σ :=
  mul_pos (mul_pos (mul_pos hσ (by linarith)) (auxPhiLowerSmall_pos 2 (by linarith)))
    (by positivity)

theorem gSecondDerivNearUpper_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gSecondDerivNearUpper σ :=
  mul_pos (mul_pos (mul_pos hσ (by linarith))
    (auxPhiUpperSmall_pos zero_le_two (by linarith))) (by positivity)

theorem gSecondDerivFarLower_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gSecondDerivFarLower σ :=
  mul_pos (mul_pos (mul_pos hσ (by linarith)) (auxPhiLowerLarge_pos 2 (by linarith)))
    (by positivity)

theorem gSecondDerivFarUpper_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gSecondDerivFarUpper σ :=
  mul_pos (mul_pos hσ (by linarith)) (auxPhiUpperLarge_pos zero_le_two (by linarith))

/-- Near-cutoff bound `G''(\varepsilon) \sim \alpha^{-3/2} (\alpha - \varepsilon)^{1/2+\sigma}`
on `[\alpha/\sqrt{2}, \alpha]`. -/
theorem deriv2_polytropicG_bounds_near {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Icc (α / Real.sqrt 2) α) :
    gSecondDerivNearLower σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (1 / 2 + σ)) ≤
        deriv (deriv (polytropicG α σ)) ε ∧
      deriv (deriv (polytropicG α σ)) ε ≤
        gSecondDerivNearUpper σ * (α ^ (-3 / 2 : ℝ) * (α - ε) ^ (1 / 2 + σ)) := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hε.1
  have hphi := auxPhi_bounds_Icc (a := 2) (b := σ - 1) zero_le_two (by linarith)
    (cutoffTheta_mem_Icc_of_near hα hε)
  have htr := near_power_transfer (b := σ - 1) (p := 1 / 2 + σ) hα hε (by linarith) (by ring)
  rw [deriv2_polytropicG_eq_auxPhi hα hσ ⟨hε_pos, hε.2⟩]
  have h3m1 : 3 + (σ - 1) = 2 + σ := by ring
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left htr.1
      (mul_pos (mul_pos hσ (by linarith : 0 < σ + 1))
        (auxPhiLowerSmall_pos 2 (b := σ - 1) (by linarith))).le
    have h2 := mul_le_mul_of_nonneg_left hphi.1
      (mul_nonneg (mul_nonneg hσ.le (by linarith : 0 ≤ σ + 1))
        (Real.rpow_nonneg hε_pos.le (σ - 1)))
    rw [gSecondDerivNearLower]; linarith
  · have h1 := mul_le_mul_of_nonneg_left hphi.2
      (mul_nonneg (mul_nonneg hσ.le (by linarith : 0 ≤ σ + 1))
        (Real.rpow_nonneg hε_pos.le (σ - 1)))
    have h2 := mul_le_mul_of_nonneg_left htr.2 (mul_pos (mul_pos hσ (by linarith : 0 < σ + 1))
      (auxPhiUpperSmall_pos (a := 2) (b := σ - 1) zero_le_two (by linarith))).le
    rw [gSecondDerivNearUpper, ← h3m1]; linarith

/-- Small-`\varepsilon` bound `G''(\varepsilon) \sim \varepsilon^{-5} \alpha^{4 + \sigma}`
on `(0, \alpha/\sqrt{2}]`. -/
theorem deriv2_polytropicG_bounds_far {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Ioc 0 (α / Real.sqrt 2)) :
    gSecondDerivFarLower σ * (ε ^ (-5 : ℝ) * α ^ (4 + σ)) ≤ deriv (deriv (polytropicG α σ)) ε ∧
      deriv (deriv (polytropicG α σ)) ε ≤
        gSecondDerivFarUpper σ * (ε ^ (-5 : ℝ) * α ^ (4 + σ)) := by
  have hε_le : ε ≤ α := hε.2.trans (div_le_self hα.le one_lt_sqrt_two.le)
  have hphi := auxPhi_bounds_Ici (a := 2) (b := σ - 1) zero_le_two (by linarith)
    (one_le_cutoffTheta_of_far hα hε)
  have htr := far_power_transfer (a := 2) (b := σ - 1) hα hε zero_le_two (by linarith)
  rw [deriv2_polytropicG_eq_auxPhi hα hσ ⟨hε.1, hε_le⟩]
  have h1 : (3 + (σ - 1) + 2) / 2 = 2 + σ / 2 := by ring
  have h2 : -(3 + (2 : ℝ)) = -5 := by ring
  have h3 : 3 + (σ - 1) + 2 = 4 + σ := by ring
  refine ⟨?_, ?_⟩
  · have ha := mul_le_mul_of_nonneg_left htr.1
      (mul_pos (mul_pos hσ (by linarith : 0 < σ + 1))
        (auxPhiLowerLarge_pos 2 (b := σ - 1) (by linarith))).le
    have hb := mul_le_mul_of_nonneg_left hphi.1
      (mul_nonneg (mul_nonneg hσ.le (by linarith : 0 ≤ σ + 1))
        (Real.rpow_nonneg hε.1.le (σ - 1)))
    rw [gSecondDerivFarLower, ← h1, ← h2, ← h3]; linarith
  · have ha := mul_le_mul_of_nonneg_left hphi.2
      (mul_nonneg (mul_nonneg hσ.le (by linarith : 0 ≤ σ + 1))
        (Real.rpow_nonneg hε.1.le (σ - 1)))
    have hb := mul_le_mul_of_nonneg_left htr.2 (mul_pos (mul_pos hσ (by linarith : 0 < σ + 1))
      (auxPhiUpperLarge_pos (a := 2) (b := σ - 1) zero_le_two (by linarith))).le
    rw [gSecondDerivFarUpper, ← h2, ← h3]; linarith

/-- Continuity of `G''` on `(0, \infty)`. -/
theorem continuousOn_deriv2_polytropicG_Ioi {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ContinuousOn (deriv (deriv (polytropicG α σ))) (Set.Ioi 0) := by
  have h1 : ContinuousOn (fun ε : ℝ ↦
      σ * (σ + 1) * ε ^ (σ - 1) * auxPhi 2 (σ - 1) (cutoffTheta α ε)) (Set.Ioc 0 α) :=
    (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ (hε : _ ∈ Set.Ioc 0 α) ↦ Or.inl hε.1.ne')).mul
      ((continuous_auxPhi 2 (by linarith)).comp_continuousOn (continuousOn_cutoffTheta_Ioc α))
  have hleft : ContinuousOn (deriv (deriv (polytropicG α σ))) (Set.Ioc 0 α) :=
    h1.congr fun ε hε ↦ deriv2_polytropicG_eq_auxPhi hα hσ hε
  have hright : ContinuousOn (deriv (deriv (polytropicG α σ))) (Set.Ici α) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun ε (hε : α ≤ ε) ↦ by
      rw [(hasDerivAt_deriv_polytropicG hα hσ (hα.trans_le hε)).deriv]
      simp only [not_lt.2 hε, ↓reduceIte]
  intro ε hε
  rcases lt_trichotomy ε α with hlt | rfl | hgt
  · exact (hleft.continuousAt (Ioc_mem_nhds hε hlt)).continuousWithinAt
  · refine (continuousAt_iff_continuous_left_right.2 ⟨?_, hright ε le_rfl⟩).continuousWithinAt
    exact (hleft ε ⟨hε, le_rfl⟩).mono_left (nhdsWithin_le_iff.2 (Ioc_mem_nhdsLE hε))
  · exact (hright.continuousAt (Ici_mem_nhds hgt)).continuousWithinAt

/-- `C^2` smoothness of `G` on `(0, \infty)`. -/
theorem contDiffOn_polytropicG_Ioi {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ContDiffOn ℝ 2 (polytropicG α σ) (Set.Ioi 0) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ hε ↦ (hasDerivAt_polytropicG hα hσ hε).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ hε ↦
    (hasDerivAt_deriv_polytropicG hα hσ hε).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact continuousOn_deriv2_polytropicG_Ioi hα hσ

/-- Divergence `G'(\varepsilon) \to -\infty` as `\varepsilon \to 0^+`. -/
theorem tendsto_deriv_polytropicG_zero_right {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    Tendsto (deriv (polytropicG α σ)) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have hc : 0 < gDerivFarLower σ * α ^ (4 + σ) :=
    mul_pos (gDerivFarLower_pos hσ) (Real.rpow_pos_of_pos hα _)
  have hinv4 : Tendsto (fun ε : ℝ ↦ ε ^ (-4 : ℝ)) (𝓝[>] 0) atTop := by
    have h4 : Tendsto (fun ε : ℝ ↦ ε ^ 4) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using ((continuous_pow 4).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using pow_pos hε 4⟩
    refine (tendsto_inv_nhdsGT_zero.comp h4).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_apply]
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast]
  refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp (hinv4.const_mul_atTop hc))
  filter_upwards [Ioc_mem_nhdsGT (div_pos hα (Real.sqrt_pos.2 zero_lt_two))] with ε hε
  have h := (deriv_polytropicG_bounds_far hα hσ hε).2
  dsimp only [Function.comp_apply]
  linarith [show gDerivFarLower σ * (ε ^ (-4 : ℝ) * α ^ (4 + σ)) =
    gDerivFarLower σ * α ^ (4 + σ) * ε ^ (-4 : ℝ) by ring]

/-- Every polytropic kernel `G(\cdot)` with `\alpha > 0` and `\sigma > 0` satisfies the abstract
cutoff-convexity interface `IsCutoffConvexProfile \alpha (polytropicG \alpha \sigma)`. -/
theorem isCutoffConvexProfile_polytropicG {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    IsCutoffConvexProfile α (polytropicG α σ) where
  alpha_pos := hα
  contDiffOn_Ioi := contDiffOn_polytropicG_Ioi hα hσ
  eq_zero_of_ge _ hε := polytropicG_of_ge hα (by linarith) hε
  pos_of_mem_Ioo _ hε := polytropicG_pos hα (by linarith) hε
  deriv2_pos_of_mem_Ioo ε hε := by
    rw [deriv2_polytropicG_eq_auxPhi hα hσ ⟨hε.1, hε.2.le⟩]
    exact mul_pos (mul_pos (mul_pos hσ (by linarith)) (Real.rpow_pos_of_pos hε.1 _))
      (auxPhi_pos zero_le_two (by linarith) (cutoffTheta_pos hε))
  tendsto_zero_right := tendsto_polytropicG_zero_right hα (by linarith)
  tendsto_deriv_zero_right := tendsto_deriv_polytropicG_zero_right hα hσ

/-- Explicit `\alpha`-independent Lipschitz constant `C_q > 0` for `G''` on
`[\alpha/\sqrt{2}, q \alpha]` for `q \in [1/\sqrt{2}, 1)`. -/
noncomputable def gSecondDerivLipConst (σ q : ℝ) : ℝ :=
  auxPhiLipConst 2 (σ - 1) * (σ * (σ + 1)) *
    (|σ - 1| * max (Real.sqrt 2 ^ (2 - σ)) 1 +
      4 / Real.sqrt ((1 / q) ^ 2 - 1) * max (Real.sqrt 2 ^ (1 - σ)) 1)

theorem gSecondDerivLipConst_def (σ q : ℝ) :
    gSecondDerivLipConst σ q =
      auxPhiLipConst 2 (σ - 1) * (σ * (σ + 1)) *
        (|σ - 1| * max (Real.sqrt 2 ^ (2 - σ)) 1 +
          4 / Real.sqrt ((1 / q) ^ 2 - 1) * max (Real.sqrt 2 ^ (1 - σ)) 1) := (rfl)

theorem gSecondDerivLipConst_pos {σ q : ℝ} (hσ : 0 < σ) (hq : q ∈ Set.Ico (1 / Real.sqrt 2) 1) :
    0 < gSecondDerivLipConst σ q := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq.1
  have h1q : 1 < 1 / q := (one_lt_div hq_pos).2 hq.2
  have hsq : 0 < Real.sqrt ((1 / q) ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  rw [gSecondDerivLipConst_def]
  refine mul_pos
    (mul_pos (auxPhiLipConst_pos zero_le_two (by linarith)) (mul_pos hσ (by linarith))) ?_
  have h1 : 0 ≤ |σ - 1| * max (Real.sqrt 2 ^ (2 - σ)) 1 :=
    mul_nonneg (abs_nonneg _) (le_max_of_le_right zero_le_one)
  have h2 : 0 < 4 / Real.sqrt ((1 / q) ^ 2 - 1) * max (Real.sqrt 2 ^ (1 - σ)) 1 :=
    mul_pos (div_pos (by norm_num) hsq) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  linarith

/-- Local Lipschitz estimate for `G''` on `[\alpha/\sqrt{2}, q \alpha]` for any
`q \in [1/\sqrt{2}, 1)` with `\alpha`-independent constant `gSecondDerivLipConst \sigma q`. -/
theorem abs_deriv2_polytropicG_sub_le {α σ q ε ε' : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hq : q ∈ Set.Ico (1 / Real.sqrt 2) 1)
    (hε : ε ∈ Set.Icc (α / Real.sqrt 2) (q * α))
    (hε' : ε' ∈ Set.Icc (α / Real.sqrt 2) (q * α)) :
    |deriv (deriv (polytropicG α σ)) ε - deriv (deriv (polytropicG α σ)) ε'| ≤
      gSecondDerivLipConst σ q * α ^ (-(2 - σ)) * |ε - ε'| := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq.1
  have hqα_le : q * α ≤ α := (mul_le_mul_of_nonneg_right hq.2.le hα.le).trans_eq (one_mul α)
  have hε_near : ε ∈ Set.Icc (α / Real.sqrt 2) α := ⟨hε.1, hε.2.trans hqα_le⟩
  have hε'_near : ε' ∈ Set.Icc (α / Real.sqrt 2) α := ⟨hε'.1, hε'.2.trans hqα_le⟩
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hε.1
  have hε'_pos : 0 < ε' := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hε'.1
  set θ : ℝ := cutoffTheta α ε
  set θ' : ℝ := cutoffTheta α ε'
  set θq : ℝ := Real.sqrt ((1 / q) ^ 2 - 1)
  have hθq_pos : 0 < θq := Real.sqrt_pos.2 (by
    have : 1 < 1 / q := (one_lt_div hq_pos).2 hq.2; nlinarith)
  have hθ_mem : θ ∈ Set.Icc 0 1 := cutoffTheta_mem_Icc_of_near hα hε_near
  have hθ'_mem : θ' ∈ Set.Icc 0 1 := cutoffTheta_mem_Icc_of_near hα hε'_near
  have hθ_ge : θq ≤ θ := Real.sqrt_le_sqrt (by
    have h1 : 1 / q ≤ α / ε := (div_le_div_iff₀ hq_pos hε_pos).2 (by linarith [hε.2])
    nlinarith [div_pos zero_lt_one hq_pos])
  have hθ'_ge : θq ≤ θ' := Real.sqrt_le_sqrt (by
    have h1 : 1 / q ≤ α / ε' := (div_le_div_iff₀ hq_pos hε'_pos).2 (by linarith [hε'.2])
    nlinarith [div_pos zero_lt_one hq_pos])
  have hθ_lip : |θ - θ'| ≤ (4 / θq) * α⁻¹ * |ε - ε'| := by
    have hsum_pos : 0 < θ + θ' := by linarith
    have hdiff : θ - θ' = α ^ 2 * (ε' ^ 2 - ε ^ 2) / ((θ + θ') * (ε ^ 2 * ε' ^ 2)) := by
      have hsq1 := sq_cutoffTheta ⟨hε_pos, hε_near.2⟩
      have hsq2 := sq_cutoffTheta ⟨hε'_pos, hε'_near.2⟩
      have hne1 : ε ≠ 0 := hε_pos.ne'
      have hne2 : ε' ≠ 0 := hε'_pos.ne'
      have hne3 : θ + θ' ≠ 0 := hsum_pos.ne'
      have hprod : (θ - θ') * (θ + θ') = (α / ε) ^ 2 - (α / ε') ^ 2 := by
        calc
          (θ - θ') * (θ + θ') = θ ^ 2 - θ' ^ 2 := by ring
          _ = ((α / ε) ^ 2 - 1) - ((α / ε') ^ 2 - 1) := by rw [hsq1, hsq2]
          _ = (α / ε) ^ 2 - (α / ε') ^ 2 := by ring
      rw [eq_div_iff (mul_ne_zero hne3 (mul_ne_zero (pow_ne_zero 2 hne1) (pow_ne_zero 2 hne2)))]
      calc
        (θ - θ') * ((θ + θ') * (ε ^ 2 * ε' ^ 2)) =
            ((θ - θ') * (θ + θ')) * (ε ^ 2 * ε' ^ 2) := by ring
        _ = ((α / ε) ^ 2 - (α / ε') ^ 2) * (ε ^ 2 * ε' ^ 2) := by rw [hprod]
        _ = α ^ 2 * (ε' ^ 2 - ε ^ 2) := by field_simp
    rw [hdiff, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hα),
      abs_of_pos (mul_pos hsum_pos (mul_pos (sq_pos_of_pos hε_pos) (sq_pos_of_pos hε'_pos))),
      show ε' ^ 2 - ε ^ 2 = (ε' + ε) * (ε' - ε) by ring, abs_mul, abs_sub_comm ε',
      abs_of_pos (add_pos hε'_pos hε_pos)]
    have hden_lo : 2 * θq * (α ^ 4 / 4) ≤ (θ + θ') * (ε ^ 2 * ε' ^ 2) := by
      have hε2 : α ^ 2 / 2 ≤ ε ^ 2 := by
        have := mul_le_mul hε.1 hε.1 (div_pos hα (Real.sqrt_pos.2 zero_lt_two)).le hε_pos.le
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt zero_le_two, ← sq] at this; exact this
      have hε'2 : α ^ 2 / 2 ≤ ε' ^ 2 := by
        have := mul_le_mul hε'.1 hε'.1 (div_pos hα (Real.sqrt_pos.2 zero_lt_two)).le hε'_pos.le
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt zero_le_two, ← sq] at this; exact this
      have hprod4 : α ^ 4 / 4 ≤ ε ^ 2 * ε' ^ 2 := by
        have := mul_le_mul hε2 hε'2 (by positivity) (sq_nonneg ε); linarith
      exact mul_le_mul (by linarith) hprod4 (by positivity) (by linarith)
    have hnum_hi : α ^ 2 * ((ε' + ε) * |ε - ε'|) ≤ α ^ 2 * (2 * α * |ε - ε'|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [hε_near.2, hε'_near.2])
        (abs_nonneg _)) (sq_nonneg α)
    have hquot : α ^ 2 * (2 * α * |ε - ε'|) / (2 * θq * (α ^ 4 / 4)) =
        4 / θq * α⁻¹ * |ε - ε'| := by
      have hα_ne : α ≠ 0 := hα.ne'; have hθq_ne : θq ≠ 0 := hθq_pos.ne'; field_simp
    rw [← hquot]
    exact div_le_div₀ (by positivity) hnum_hi (by positivity) hden_lo
  have hphi_bd : |auxPhi 2 (σ - 1) θ| ≤ auxPhiLipConst 2 (σ - 1) := by
    have h := abs_auxPhi_sub_le (a := 2) (b := σ - 1) zero_le_two (by linarith)
      hθ_mem ⟨le_rfl, zero_le_one⟩
    rw [auxPhi_zero, sub_zero, sub_zero, abs_of_nonneg hθ_mem.1] at h
    have hpos_lip := auxPhiLipConst_pos zero_le_two (b := σ - 1) (by linarith)
    exact h.trans (by nlinarith [hθ_mem.2])
  have hphi_lip := abs_auxPhi_sub_le (a := 2) (b := σ - 1) zero_le_two (by linarith) hθ_mem hθ'_mem
  have hrpow_lip : ∀ x y : ℝ, x ∈ Set.Icc (α / Real.sqrt 2) α → y ∈ Set.Icc (α / Real.sqrt 2) α →
      |x ^ (σ - 1) - y ^ (σ - 1)| ≤
        |σ - 1| * max (Real.sqrt 2 ^ (2 - σ)) 1 * α ^ (-(2 - σ)) * |x - y| := by
    intro x y hx hy
    wlog hle : x ≤ y generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x]; exact this y x hy hx (le_of_not_ge hle)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hx.1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (σ - 1))
        (fun t : ℝ ↦ (σ - 1) * t ^ (σ - 2)) hlt
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le hx_pos ht.1).ne')
        (fun t ht ↦ by
          refine (Real.hasDerivAt_rpow_const (Or.inl (lt_trans hx_pos ht.1).ne')).congr_deriv ?_
          congr 2; ring)
      have hc_mem : c ∈ Set.Icc (α / Real.sqrt 2) α := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
      have hc_pos : 0 < c := lt_trans hx_pos hc.1
      have hc_bd : c ^ (σ - 2) ≤ max (Real.sqrt 2 ^ (2 - σ)) 1 * α ^ (-(2 - σ)) := by
        have hr := rpow_le_max_endpoints (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hc_mem (σ - 2)
        have hdiv : (α / Real.sqrt 2) ^ (σ - 2) = Real.sqrt 2 ^ (2 - σ) * α ^ (-(2 - σ)) := by
          rw [Real.div_rpow hα.le (Real.sqrt_nonneg 2), div_eq_mul_inv,
            ← Real.rpow_neg (Real.sqrt_nonneg 2), mul_comm]
          congr 2 <;> ring
        have h2 : α ^ (σ - 2) = 1 * α ^ (-(2 - σ)) := by rw [one_mul]; congr 1; ring
        rw [hdiv, h2, ← max_mul_of_nonneg _ _ (Real.rpow_nonneg hα.le _)] at hr
        exact hr
      rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope
      rw [abs_sub_comm, ← hslope, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hc_pos.le _),
        abs_sub_comm x, abs_of_pos (sub_pos.2 hlt)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hc_bd (abs_nonneg _)).trans_eq (by ring)) (sub_pos.2 hlt).le
  have hε'_pow : ε' ^ (σ - 1) ≤ max (Real.sqrt 2 ^ (1 - σ)) 1 * α ^ (σ - 1) := by
    have hr := rpow_le_max_endpoints (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hε'_near (σ - 1)
    have hdiv : (α / Real.sqrt 2) ^ (σ - 1) = Real.sqrt 2 ^ (1 - σ) * α ^ (σ - 1) := by
      rw [Real.div_rpow hα.le (Real.sqrt_nonneg 2), div_eq_mul_inv,
        ← Real.rpow_neg (Real.sqrt_nonneg 2), mul_comm]
      congr 2; ring
    rw [hdiv] at hr
    calc
      ε' ^ (σ - 1) ≤ max (Real.sqrt 2 ^ (1 - σ) * α ^ (σ - 1)) (1 * α ^ (σ - 1)) := by
        simpa [one_mul] using hr
      _ = max (Real.sqrt 2 ^ (1 - σ)) 1 * α ^ (σ - 1) :=
        (max_mul_of_nonneg _ _ (Real.rpow_nonneg hα.le _)).symm
  have hα_pow : α ^ (σ - 1) * α⁻¹ = α ^ (-(2 - σ)) := by
    rw [← Real.rpow_neg_one α, ← Real.rpow_add hα]; congr 1; ring
  rw [deriv2_polytropicG_eq_auxPhi hα hσ ⟨hε_pos, hε_near.2⟩,
    deriv2_polytropicG_eq_auxPhi hα hσ ⟨hε'_pos, hε'_near.2⟩]
  have hsplit : σ * (σ + 1) * ε ^ (σ - 1) * auxPhi 2 (σ - 1) θ -
      σ * (σ + 1) * ε' ^ (σ - 1) * auxPhi 2 (σ - 1) θ' =
      (σ * (σ + 1)) * (auxPhi 2 (σ - 1) θ * (ε ^ (σ - 1) - ε' ^ (σ - 1)) +
        ε' ^ (σ - 1) * (auxPhi 2 (σ - 1) θ - auxPhi 2 (σ - 1) θ')) := by ring
  rw [hsplit, abs_mul, abs_of_pos (mul_pos hσ (by linarith))]
  have hterm1 : |auxPhi 2 (σ - 1) θ * (ε ^ (σ - 1) - ε' ^ (σ - 1))| ≤
      auxPhiLipConst 2 (σ - 1) *
        (|σ - 1| * max (Real.sqrt 2 ^ (2 - σ)) 1 * α ^ (-(2 - σ)) * |ε - ε'|) := by
    rw [abs_mul]
    exact mul_le_mul hphi_bd (hrpow_lip ε ε' hε_near hε'_near) (abs_nonneg _)
      (auxPhiLipConst_pos zero_le_two (by linarith)).le
  have hterm2 : |ε' ^ (σ - 1) * (auxPhi 2 (σ - 1) θ - auxPhi 2 (σ - 1) θ')| ≤
      auxPhiLipConst 2 (σ - 1) *
        (4 / θq * max (Real.sqrt 2 ^ (1 - σ)) 1 * α ^ (-(2 - σ)) * |ε - ε'|) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hε'_pos.le _)]
    have h2a := hphi_lip.trans (mul_le_mul_of_nonneg_left hθ_lip
      (auxPhiLipConst_pos zero_le_two (by linarith)).le)
    calc
      ε' ^ (σ - 1) * |auxPhi 2 (σ - 1) θ - auxPhi 2 (σ - 1) θ'| ≤
          (max (Real.sqrt 2 ^ (1 - σ)) 1 * α ^ (σ - 1)) *
            (auxPhiLipConst 2 (σ - 1) * (4 / θq * α⁻¹ * |ε - ε'|)) :=
        mul_le_mul hε'_pow h2a (abs_nonneg _) (mul_nonneg (le_max_of_le_right zero_le_one)
          (Real.rpow_nonneg hα.le _))
      _ = auxPhiLipConst 2 (σ - 1) *
            (4 / θq * max (Real.sqrt 2 ^ (1 - σ)) 1 * (α ^ (σ - 1) * α⁻¹) * |ε - ε'|) := by ring
      _ = _ := by rw [hα_pow]
  have hsum := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_pos hσ (by linarith : 0 < σ + 1)).le
  exact hmul.trans_eq (by rw [gSecondDerivLipConst_def]; dsimp only [θq]; ring)

end PolytropicKernel

end Papers.arxiv_2202_01835
