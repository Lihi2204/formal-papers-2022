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
public import Papers.arxiv_2202_01835.PolytropicAnsatz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Auxiliary Integral `\Phi_{a, b}(\theta)` for the Polytropic Kernel

This module formalizes the two-parameter singular integral family `\Phi_{a, b}(\theta)` that
governs the polytropic kernel `G(\varepsilon)` and its first two derivatives in Håkan Andréasson
and Markus Kunze, *Static solutions to the spherically symmetric Einstein-Vlasov system: a
particle-number-Casimir approach* (arXiv:2202.01835).

## Main declarations

- `auxPhi`: the singular integral `\Phi_{a, b}(\theta)` on `[0, \infty)`.
- `auxPhi_eq_unit_integral`, `continuous_auxPhi`, `continuousOn_auxPhi`: rescaled unit-interval
  formula and continuity for `b > -1`.
- `auxPhiLowerSmall`, `auxPhiUpperSmall`, `auxPhiLowerLarge`, `auxPhiUpperLarge`,
  `auxPhi_bounds_Icc`, `auxPhi_bounds_Ici`, `auxPhi_pos`: uniform two-regime power-law asymptotics
  on `[0, 1]` and `[1, \infty)`.
- `auxPhiLipConst`, `abs_auxPhi_sub_le`: uniform Lipschitz bound on `[0, 1]`.
- `hasDerivAt_auxPhi`, `auxPhi_sub_sqrt_mul_auxPhi`: differentiation identity and algebraic shift
  identity for `b > 0`.

## Source correspondence

- Appendix Section 7.1 (, , , ,
  lines 1795--1872): `auxPhi`, `auxPhi_bounds_Icc`, `auxPhi_bounds_Ici`, `abs_auxPhi_sub_le`,
  `hasDerivAt_auxPhi`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

section AuxPhi

private lemma rpow_mem_Icc_of_mem_Icc {x lo hi : ℝ} (hlo : 0 < lo) (hx : x ∈ Set.Icc lo hi)
    (p : ℝ) : x ^ p ∈ Set.Icc (min (lo ^ p) (hi ^ p)) (max (lo ^ p) (hi ^ p)) := by
  rcases le_or_gt 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hlo.le hx.1 hp),
      (Real.rpow_le_rpow (hlo.le.trans hx.1) hx.2 hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hlo hx.1) hx.2 hp.le),
      (Real.rpow_le_rpow_of_nonpos hlo hx.1 hp.le).trans (le_max_left _ _)⟩

/-- Auxiliary integral `\Phi_{a, b}(\theta) = \int_0^\theta \xi^2 (\sqrt{1 + \xi^2})^a
(\theta^2 - \xi^2)^b / (\sqrt{1 + \theta^2} + \sqrt{1 + \xi^2})^b \, d\xi` on `[0, \infty)`. -/
noncomputable def auxPhi (a b θ : ℝ) : ℝ :=
  ∫ ξ in Set.Ioo (0 : ℝ) θ,
    ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a *
      (θ ^ 2 - ξ ^ 2) ^ b / (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2)) ^ b

theorem auxPhi_def (a b θ : ℝ) :
    auxPhi a b θ =
      ∫ ξ in Set.Ioo (0 : ℝ) θ,
        ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a *
          (θ ^ 2 - ξ ^ 2) ^ b / (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2)) ^ b := (rfl)

/-- For `\theta \le 0`, `\Phi_{a, b}(\theta) = 0`. -/
@[grind =] theorem auxPhi_of_nonpos (a b : ℝ) {θ : ℝ} (hθ : θ ≤ 0) : auxPhi a b θ = 0 := by
  rw [auxPhi_def, Set.Ioo_eq_empty (not_lt.2 hθ), Measure.restrict_empty, integral_zero_measure]

@[simp, grind =] theorem auxPhi_zero (a b : ℝ) : auxPhi a b 0 = 0 := auxPhi_of_nonpos a b le_rfl

private noncomputable def auxPhiUnitIntegrand (a b θ τ : ℝ) : ℝ :=
  τ ^ 2 * Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
    (1 - τ ^ 2) ^ b / (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ b

private noncomputable def auxPhiUnit (a b θ : ℝ) : ℝ :=
  ∫ τ in Set.Ioo (0 : ℝ) 1, auxPhiUnitIntegrand a b θ τ

private lemma conj_sqrt_sub_eq {θ ξ : ℝ} :
    (θ ^ 2 - ξ ^ 2) / (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2)) =
      Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2) := by
  have hpos : 0 < Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2) := by
    linarith [Real.sqrt_pos.2 (by positivity : 0 < 1 + θ ^ 2), Real.sqrt_nonneg (1 + ξ ^ 2)]
  rw [div_eq_iff hpos.ne', eq_comm]
  calc
    (Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2)) *
        (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2)) =
      Real.sqrt (1 + θ ^ 2) ^ 2 - Real.sqrt (1 + ξ ^ 2) ^ 2 := by ring
    _ = (1 + θ ^ 2) - (1 + ξ ^ 2) := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    _ = θ ^ 2 - ξ ^ 2 := by ring

/-- Conjugate-difference integral form of `\Phi_{a, b}(\theta)` for `\theta \ge 0`. -/
theorem auxPhi_eq_conj_integral (a b : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    auxPhi a b θ =
      ∫ ξ in Set.Ioo (0 : ℝ) θ,
        ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a *
          (Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2)) ^ b := by
  rw [auxPhi_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
  rw [mul_div_assoc, ← Real.div_rpow (by nlinarith [hξ.1, hξ.2, hθ]) (by positivity),
    conj_sqrt_sub_eq]

/-- Rescaled unit-interval formula for `\Phi_{a, b}(\theta)` (`b > -1`, `\theta \ge 0`). -/
theorem auxPhi_eq_unit_integral (a : ℝ) {b θ : ℝ} (hb : -1 < b) (hθ : 0 ≤ θ) :
    auxPhi a b θ =
      θ ^ (3 + 2 * b) *
        ∫ τ in Set.Ioo (0 : ℝ) 1,
          τ ^ 2 * Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
            (1 - τ ^ 2) ^ b / (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ b := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · rw [auxPhi_zero, Real.zero_rpow (by linarith : 3 + 2 * b ≠ 0), zero_mul]
  · rw [auxPhi_def, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ_pos.le]
    have hcomp := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun ξ ↦ ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a * (θ ^ 2 - ξ ^ 2) ^ b /
        (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2)) ^ b) θ
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [← hcomp, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have h1 : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
    have hθ2 : (θ ^ 2) ^ b = θ ^ (2 * b) := by
      rw [← Real.rpow_natCast θ 2, ← Real.rpow_mul hθ_pos.le]; norm_num
    have hpow : θ * θ ^ 2 * θ ^ (2 * b) = θ ^ (3 + 2 * b) := by
      rw [show θ * θ ^ 2 = θ ^ (3 : ℝ) by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring, ← Real.rpow_add hθ_pos]
    have hmul_sq : (θ * τ) ^ 2 = θ ^ 2 * τ ^ 2 := mul_pow θ τ 2
    have hsub_sq : θ ^ 2 - θ ^ 2 * τ ^ 2 = θ ^ 2 * (1 - τ ^ 2) := by ring
    rw [hmul_sq, hsub_sq, Real.mul_rpow (sq_nonneg θ) h1, hθ2]
    calc
      θ * (θ ^ 2 * τ ^ 2 * Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a * (θ ^ (2 * b) * (1 - τ ^ 2) ^ b) /
          (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ b) =
        (θ * θ ^ 2 * θ ^ (2 * b)) *
          (τ ^ 2 * Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a * (1 - τ ^ 2) ^ b /
            (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ b) := by ring
      _ = _ := by rw [hpow]

private lemma integrableOn_sub_rpow {r c d : ℝ} (hr : -1 < r) (hcd : c ≤ d) :
    IntegrableOn (fun τ : ℝ ↦ (d - τ) ^ r) (Set.Ioo c d) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ r) volume 0 (d - c) :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hsub : IntervalIntegrable (fun τ : ℝ ↦ (d - τ) ^ r) volume c d := by
    simpa [sub_sub_cancel] using (hint.comp_sub_left d).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).1 hsub

private lemma integral_one_sub_rpow_Ioo {r c : ℝ} (hr : -1 < r) (hc : c ≤ 1) :
    ∫ τ in Set.Ioo c 1, (1 - τ) ^ r = (1 - c) ^ (r + 1) / (r + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ r) 1, sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

private lemma integrableOn_sq_mul_one_sub_rpow {b : ℝ} (hb : -1 < b) :
    IntegrableOn (fun τ : ℝ ↦ τ ^ 2 * (1 - τ) ^ b) (Set.Ioo (0 : ℝ) 1) := by
  have hint : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ) ^ b) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      (integrableOn_sub_rpow hb zero_le_one)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (hint.continuousOn_mul (continuous_pow 2).continuousOn)

private lemma integral_sq_mul_one_sub_rpow {b : ℝ} (hb : -1 < b) :
    ∫ τ in Set.Ioo (0 : ℝ) 1, τ ^ 2 * (1 - τ) ^ b =
      2 / ((b + 1) * (b + 2) * (b + 3)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [show ∀ τ : ℝ, τ ^ 2 * (1 - τ) ^ b = (1 - (1 - τ)) ^ 2 * (1 - τ) ^ b from fun _ ↦ by ring]
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (1 - u) ^ 2 * u ^ b) 1,
    sub_self, sub_zero]
  have heq : EqOn (fun u : ℝ ↦ (1 - u) ^ 2 * u ^ b)
      (fun u : ℝ ↦ u ^ b - 2 * u ^ (b + 1) + u ^ (b + 2)) (Set.uIoc 0 1) := by
    intro u hu; rw [Set.uIoc_of_le zero_le_one] at hu
    have h1 : u * u ^ b = u ^ (b + 1) := by
      rw [← Real.rpow_one_add' hu.1.le (by linarith), add_comm]
    have h2 : u ^ 2 * u ^ b = u ^ (b + 2) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu.1, Nat.cast_ofNat, add_comm]
    calc
      (1 - u) ^ 2 * u ^ b = u ^ b - 2 * (u * u ^ b) + u ^ 2 * u ^ b := by ring
      _ = u ^ b - 2 * u ^ (b + 1) + u ^ (b + 2) := by rw [h1, h2]
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ heq (by rwa [Set.uIoc_of_le zero_le_one]),
    ← intervalIntegral.integral_of_le zero_le_one]
  have hi0 : IntervalIntegrable (fun u : ℝ ↦ u ^ b) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hb
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ 2 * u ^ (b + 1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (b + 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_add (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl hb),
    integral_rpow (Or.inl (by linarith : -1 < b + 1)),
    integral_rpow (Or.inl (by linarith : -1 < b + 2))]
  have hb1 : b + 1 ≠ 0 := by linarith
  have hb2 : b + 2 ≠ 0 := by linarith
  have hb3 : b + 3 ≠ 0 := by linarith
  rw [show b + 1 + 1 = b + 2 by ring, show b + 2 + 1 = b + 3 by ring]
  simp only [Real.zero_rpow hb1, Real.zero_rpow hb2, Real.zero_rpow hb3, Real.one_rpow, sub_zero]
  field_simp; ring

private lemma one_sub_sq_rpow_le_one_sub_min (b : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - τ ^ 2) ^ b ≤ (1 - τ) ^ min b 0 := by
  rcases le_or_gt 0 b with hb0 | hb0
  · rw [min_eq_right hb0, Real.rpow_zero]
    exact Real.rpow_le_one (by nlinarith [hτ.1, hτ.2]) (by nlinarith [hτ.1, hτ.2]) hb0
  · rw [min_eq_left hb0.le]
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.2 hτ.2) (by nlinarith [hτ.1, hτ.2]) hb0.le

private lemma integrableOn_auxPhiUnitIntegrand (a : ℝ) {b : ℝ} (hb : -1 < b) (θ : ℝ) :
    IntegrableOn (auxPhiUnitIntegrand a b θ) (Set.Ioo (0 : ℝ) 1) := by
  set R : ℝ := |θ| + 1
  set C : ℝ := max (1 ^ a) (Real.sqrt (1 + R ^ 2) ^ a) *
    max (2 ^ (-b)) ((2 * Real.sqrt (1 + R ^ 2)) ^ (-b))
  have hmin : -1 < min b 0 := lt_min hb (by norm_num : (-1 : ℝ) < 0)
  refine ((integrableOn_sub_rpow hmin zero_le_one).const_mul C).mono'
    (Measurable.aestronglyMeasurable (by unfold auxPhiUnitIntegrand; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
  have hθ2 : θ ^ 2 ≤ R ^ 2 := by
    have : |θ| ≤ R := by dsimp only [R]; linarith
    nlinarith [abs_nonneg θ, sq_abs θ]
  have hθτ2 : θ ^ 2 * τ ^ 2 ≤ R ^ 2 :=
    (mul_le_mul hθ2 (by nlinarith [hτ.1, hτ.2] : τ ^ 2 ≤ 1) (sq_nonneg τ) (sq_nonneg R)).trans_eq
      (mul_one _)
  have hv_mem : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ∈ Set.Icc 1 (Real.sqrt (1 + R ^ 2)) :=
    ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (θ * τ)]), Real.sqrt_le_sqrt (by linarith)⟩
  have hd_mem : Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2) ∈
      Set.Icc 2 (2 * Real.sqrt (1 + R ^ 2)) :=
    ⟨by
      have hu1 := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg θ] : (1 : ℝ) ^ 2 ≤ 1 + θ ^ 2)
      linarith [hv_mem.1],
      by
        have hu2 := Real.sqrt_le_sqrt (by linarith : 1 + θ ^ 2 ≤ 1 + R ^ 2)
        linarith [hv_mem.2]⟩
  have hv_le := (rpow_mem_Icc_of_mem_Icc zero_lt_one hv_mem a).2
  have hd_le := (rpow_mem_Icc_of_mem_Icc zero_lt_two hd_mem (-b)).2
  have hnonneg : 0 ≤ auxPhiUnitIntegrand a b θ τ := by
    unfold auxPhiUnitIntegrand
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg τ) (by positivity))
      (Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2]) b)) (by positivity)
  rw [Real.norm_of_nonneg hnonneg, auxPhiUnitIntegrand, div_eq_mul_inv,
    ← Real.rpow_neg (by linarith [hd_mem.1])]
  have hprod : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
      (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ (-b) ≤ C :=
    mul_le_mul hv_le hd_le (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans hv_le)
  calc
    τ ^ 2 * Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a * (1 - τ ^ 2) ^ b *
        (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ (-b) =
      τ ^ 2 * (Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
        (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ (-b)) * (1 - τ ^ 2) ^ b := by ring
    _ ≤ 1 * C * (1 - τ) ^ min b 0 :=
      mul_le_mul (mul_le_mul (by nlinarith [hτ.1, hτ.2]) hprod (by positivity) zero_le_one)
        (one_sub_sq_rpow_le_one_sub_min b hτ) (Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2]) b)
        (by linarith [(by positivity : (0 : ℝ) ≤ C)])
    _ = C * (1 - τ) ^ min b 0 := by rw [one_mul]

private noncomputable def auxPhiUnitIntegrandDeriv (a b θ τ : ℝ) : ℝ :=
  τ ^ 2 * (1 - τ ^ 2) ^ b *
    (a * Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ (a - 1) * (θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2)) *
        (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ (-b) +
      Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
        ((-b) * (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ (-b - 1) *
          (θ / Real.sqrt (1 + θ ^ 2) + θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2))))

private noncomputable def unitDerivBoundConst (a b R : ℝ) : ℝ :=
  |a| * max 1 (Real.sqrt (1 + R ^ 2) ^ (a - 1)) *
      max (2 ^ (-b)) ((2 * Real.sqrt (1 + R ^ 2)) ^ (-b)) +
    max 1 (Real.sqrt (1 + R ^ 2) ^ a) *
      (2 * |b| * max (2 ^ (-b - 1)) ((2 * Real.sqrt (1 + R ^ 2)) ^ (-b - 1)))

private lemma hasDerivAt_sqrt_one_add_mul_sq (c θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2 * c ^ 2))
      (θ * c ^ 2 / Real.sqrt (1 + θ ^ 2 * c ^ 2)) θ := by
  have hq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 * c ^ 2) (2 * θ * c ^ 2) θ := by
    simpa using ((hasDerivAt_pow 2 θ).mul_const (c ^ 2)).const_add 1
  refine ((Real.hasDerivAt_sqrt (by positivity)).comp θ hq).congr_deriv ?_
  have hne : Real.sqrt (1 + θ ^ 2 * c ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

private lemma hasDerivAt_auxPhiUnitIntegrand (a b θ τ : ℝ) :
    HasDerivAt (fun x ↦ auxPhiUnitIntegrand a b x τ) (auxPhiUnitIntegrandDeriv a b θ τ) θ := by
  have hu : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) (θ / Real.sqrt (1 + θ ^ 2)) θ := by
    simpa using hasDerivAt_sqrt_one_add_mul_sq 1 θ
  have hv := hasDerivAt_sqrt_one_add_mul_sq τ θ
  have hva : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2 * τ ^ 2) ^ a)
      (a * Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ (a - 1) *
        (θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2))) θ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      hv.rpow_const (p := a) (Or.inl (Real.sqrt_pos.2 (by positivity)).ne')
  have hsum_pos : 0 < Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2) := by
    linarith [Real.sqrt_pos.2 (by positivity : 0 < 1 + θ ^ 2),
      Real.sqrt_nonneg (1 + θ ^ 2 * τ ^ 2)]
  have hdb : HasDerivAt
      (fun x : ℝ ↦ (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + x ^ 2 * τ ^ 2)) ^ (-b))
      ((-b) * (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ (-b - 1) *
        (θ / Real.sqrt (1 + θ ^ 2) + θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2))) θ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (hu.add hv).rpow_const (p := -b) (Or.inl hsum_pos.ne')
  refine ((hva.mul hdb).const_mul (τ ^ 2 * (1 - τ ^ 2) ^ b)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [auxPhiUnitIntegrand, Pi.mul_apply]
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]; ring

private lemma norm_auxPhiUnitIntegrandDeriv_le (a b : ℝ) {R θ τ : ℝ} (hR : 0 < R)
    (hθ : θ ∈ Set.Ioo (-R) R) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    ‖auxPhiUnitIntegrandDeriv a b θ τ‖ ≤ unitDerivBoundConst a b R * (1 - τ) ^ min b 0 := by
  have hθ2 : θ ^ 2 ≤ R ^ 2 := by
    have : |θ| ≤ R := abs_le.2 ⟨hθ.1.le, hθ.2.le⟩
    nlinarith [abs_nonneg θ, sq_abs θ]
  have hθτ2 : θ ^ 2 * τ ^ 2 ≤ R ^ 2 :=
    (mul_le_mul hθ2 (by nlinarith [hτ.1, hτ.2] : τ ^ 2 ≤ 1) (sq_nonneg τ) (sq_nonneg R)).trans_eq
      (mul_one _)
  have hv_mem : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ∈ Set.Icc 1 (Real.sqrt (1 + R ^ 2)) :=
    ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (θ * τ)]), Real.sqrt_le_sqrt (by linarith)⟩
  have hd_mem : Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2) ∈
      Set.Icc 2 (2 * Real.sqrt (1 + R ^ 2)) :=
    ⟨by
      have hu1 := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg θ] : (1 : ℝ) ^ 2 ≤ 1 + θ ^ 2)
      linarith [hv_mem.1],
      by
        have hu2 := Real.sqrt_le_sqrt (by linarith : 1 + θ ^ 2 ≤ 1 + R ^ 2)
        linarith [hv_mem.2]⟩
  have hquot1 : |θ / Real.sqrt (1 + θ ^ 2)| ≤ 1 := by
    have hsp : 0 < Real.sqrt (1 + θ ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [abs_div, abs_of_pos hsp, div_le_one hsp]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs θ])
  have hquot2 : |θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2)| ≤ 1 := by
    have hsp : 0 < Real.sqrt (1 + θ ^ 2 * τ ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [abs_div, abs_of_pos hsp, div_le_one hsp, abs_mul, abs_of_nonneg (sq_nonneg τ)]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [hτ.1, hτ.2] : τ ^ 2 ≤ τ) (abs_nonneg θ)).trans
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_abs θ, sq_nonneg τ]))
  have hqsum : |θ / Real.sqrt (1 + θ ^ 2) + θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith)
  have hva1 : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ (a - 1) ≤
      max 1 (Real.sqrt (1 + R ^ 2) ^ (a - 1)) := by
    simpa using (rpow_mem_Icc_of_mem_Icc zero_lt_one hv_mem (a - 1)).2
  have hva : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a ≤ max 1 (Real.sqrt (1 + R ^ 2) ^ a) := by
    simpa using (rpow_mem_Icc_of_mem_Icc zero_lt_one hv_mem a).2
  have hdb := (rpow_mem_Icc_of_mem_Icc zero_lt_two hd_mem (-b)).2
  have hdb1 := (rpow_mem_Icc_of_mem_Icc zero_lt_two hd_mem (-b - 1)).2
  rw [Real.norm_eq_abs, auxPhiUnitIntegrandDeriv, abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg τ) (Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2]) b))]
  have hpref_le : τ ^ 2 * (1 - τ ^ 2) ^ b ≤ (1 - τ) ^ min b 0 :=
    (mul_le_mul_of_nonneg_right (by nlinarith [hτ.1, hτ.2] : τ ^ 2 ≤ 1)
      (Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2]) b)).trans
      (by rw [one_mul]; exact one_sub_sq_rpow_le_one_sub_min b hτ)
  have hinner :
      |a * Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ (a - 1) * (θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2)) *
          (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ (-b) +
        Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
          ((-b) * (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ (-b - 1) *
            (θ / Real.sqrt (1 + θ ^ 2) + θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2)))| ≤
        unitDerivBoundConst a b R := by
    refine (abs_add_le _ _).trans ?_
    rw [unitDerivBoundConst]
    refine add_le_add ?_ ?_
    · rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) (a - 1)),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) (-b))]
      have h1 : |a| * Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ (a - 1) *
          |θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2)| ≤
          |a| * max 1 (Real.sqrt (1 + R ^ 2) ^ (a - 1)) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hva1 (abs_nonneg a)) hquot2 (abs_nonneg _)
          (mul_nonneg (abs_nonneg a) (le_max_of_le_left zero_le_one))).trans_eq (mul_one _)
      exact mul_le_mul h1 hdb (by positivity)
        (mul_nonneg (abs_nonneg a) (le_max_of_le_left zero_le_one))
    · rw [abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) a),
        abs_of_nonneg (Real.rpow_nonneg (by positivity) (-b - 1))]
      have h2 : |b| * (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) ^ (-b - 1) *
          |θ / Real.sqrt (1 + θ ^ 2) + θ * τ ^ 2 / Real.sqrt (1 + θ ^ 2 * τ ^ 2)| ≤
          2 * |b| * max (2 ^ (-b - 1)) ((2 * Real.sqrt (1 + R ^ 2)) ^ (-b - 1)) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hdb1 (abs_nonneg b)) hqsum (abs_nonneg _)
          (mul_nonneg (abs_nonneg b) (le_max_of_le_left (by positivity)))).trans_eq (by ring)
      exact mul_le_mul hva h2
        (mul_nonneg (mul_nonneg (abs_nonneg b) (by positivity)) (abs_nonneg _))
        (le_max_of_le_left zero_le_one)
  rw [mul_comm (unitDerivBoundConst a b R)]
  exact mul_le_mul hpref_le hinner (abs_nonneg _) (Real.rpow_nonneg (sub_pos.2 hτ.2).le _)

private lemma hasDerivAt_auxPhiUnit (a : ℝ) {b : ℝ} (hb : -1 < b) (θ₀ : ℝ) :
    HasDerivAt (auxPhiUnit a b) (∫ τ in Set.Ioo (0 : ℝ) 1, auxPhiUnitIntegrandDeriv a b θ₀ τ) θ₀ ∧
      ∀ R : ℝ, |θ₀| < R →
        |∫ τ in Set.Ioo (0 : ℝ) 1, auxPhiUnitIntegrandDeriv a b θ₀ τ| ≤
          unitDerivBoundConst a b R / (min b 0 + 1) := by
  have hmain : ∀ R : ℝ, |θ₀| < R →
      HasDerivAt (auxPhiUnit a b)
        (∫ τ in Set.Ioo (0 : ℝ) 1, auxPhiUnitIntegrandDeriv a b θ₀ τ) θ₀ ∧
      |∫ τ in Set.Ioo (0 : ℝ) 1, auxPhiUnitIntegrandDeriv a b θ₀ τ| ≤
        unitDerivBoundConst a b R / (min b 0 + 1) := by
    intro R hR_lt
    have hR : 0 < R := lt_of_le_of_lt (abs_nonneg θ₀) hR_lt
    have hθ_mem : θ₀ ∈ Set.Ioo (-R) R := abs_lt.1 hR_lt
    have hmin : -1 < min b 0 := lt_min hb (by norm_num : (-1 : ℝ) < 0)
    have hbound_int : IntegrableOn (fun τ : ℝ ↦ unitDerivBoundConst a b R * (1 - τ) ^ min b 0)
        (Set.Ioo (0 : ℝ) 1) := (integrableOn_sub_rpow hmin zero_le_one).const_mul _
    obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun x τ ↦ auxPhiUnitIntegrandDeriv a b x τ)
      (Ioo_mem_nhds hθ_mem.1 hθ_mem.2)
      (Eventually.of_forall fun _ ↦
        Measurable.aestronglyMeasurable (by unfold auxPhiUnitIntegrand; fun_prop))
      (integrableOn_auxPhiUnitIntegrand a hb θ₀)
      (Measurable.aestronglyMeasurable (by unfold auxPhiUnitIntegrandDeriv; fun_prop))
      ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ x hx ↦
        norm_auxPhiUnitIntegrandDeriv_le a b hR hx hτ)
      hbound_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun τ _ x _ ↦
        hasDerivAt_auxPhiUnitIntegrand a b x τ)
    refine ⟨hderiv, ?_⟩
    calc
      |∫ τ in Set.Ioo (0 : ℝ) 1, auxPhiUnitIntegrandDeriv a b θ₀ τ| ≤
          ∫ τ in Set.Ioo (0 : ℝ) 1, unitDerivBoundConst a b R * (1 - τ) ^ min b 0 := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hbound_int ((ae_restrict_mem measurableSet_Ioo).mono
          fun τ hτ ↦ norm_auxPhiUnitIntegrandDeriv_le a b hR hθ_mem hτ)
      _ = unitDerivBoundConst a b R / (min b 0 + 1) := by
        rw [integral_const_mul, integral_one_sub_rpow_Ioo hmin zero_le_one, sub_zero,
          Real.one_rpow, mul_one_div]
  exact ⟨(hmain (|θ₀| + 1) (lt_add_one _)).1, fun R hR ↦ (hmain R hR).2⟩

/-- For `b > -1`, `\Phi_{a, b}` is continuous on `\mathbb{R}`. -/
theorem continuous_auxPhi (a : ℝ) {b : ℝ} (hb : -1 < b) : Continuous (auxPhi a b) := by
  have hcont_unit : Continuous (auxPhiUnit a b) :=
    Differentiable.continuous fun θ ↦ (hasDerivAt_auxPhiUnit a hb θ).1.differentiableAt
  have hpow : Continuous (fun θ : ℝ ↦ max θ 0 ^ (3 + 2 * b)) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)
  have heq : auxPhi a b = fun θ : ℝ ↦ max θ 0 ^ (3 + 2 * b) * auxPhiUnit a b θ := by
    ext θ; rcases le_or_gt θ 0 with hθ | hθ
    · rw [auxPhi_of_nonpos a b hθ, max_eq_right hθ, Real.zero_rpow (by linarith), zero_mul]
    · rw [max_eq_left hθ.le, auxPhi_eq_unit_integral a hb hθ.le]; rfl
  exact heq ▸ hpow.mul hcont_unit

/-- For `b > -1`, `\Phi_{a, b}` is continuous on `[0, \infty)`. -/
theorem continuousOn_auxPhi (a : ℝ) {b : ℝ} (hb : -1 < b) :
    ContinuousOn (auxPhi a b) (Set.Ici 0) :=
  (continuous_auxPhi a hb).continuousOn

/-- Explicit small-`\theta` lower constant for `\Phi_{a, b}(\theta)` on `[0, 1]`. -/
noncomputable def auxPhiLowerSmall (_a b : ℝ) : ℝ :=
  min 1 ((2 * Real.sqrt 2) ^ (-b)) * (2 / ((b + 1) * (b + 2) * (b + 3)))

theorem auxPhiLowerSmall_def (a b : ℝ) :
    auxPhiLowerSmall a b =
      min 1 ((2 * Real.sqrt 2) ^ (-b)) * (2 / ((b + 1) * (b + 2) * (b + 3))) := (rfl)

/-- Explicit small-`\theta` upper constant for `\Phi_{a, b}(\theta)` on `[0, 1]`. -/
noncomputable def auxPhiUpperSmall (a b : ℝ) : ℝ :=
  Real.sqrt 2 ^ a * max 1 ((2 * Real.sqrt 2) ^ (-b)) * (2 / ((b + 1) * (b + 2) * (b + 3)))

theorem auxPhiUpperSmall_def (a b : ℝ) :
    auxPhiUpperSmall a b =
      Real.sqrt 2 ^ a * max 1 ((2 * Real.sqrt 2) ^ (-b)) * (2 / ((b + 1) * (b + 2) * (b + 3))) :=
  (rfl)

/-- Explicit large-`\theta` lower constant for `\Phi_{a, b}(\theta)` on `[1, \infty)`. -/
noncomputable def auxPhiLowerLarge (a b : ℝ) : ℝ :=
  (1 / 4) * 2 ^ (-a) * min (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * ((1 / 2) ^ (b + 1) / (b + 1))

theorem auxPhiLowerLarge_def (a b : ℝ) :
    auxPhiLowerLarge a b =
      (1 / 4) * 2 ^ (-a) * min (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) *
        ((1 / 2) ^ (b + 1) / (b + 1)) := (rfl)

/-- Explicit large-`\theta` upper constant for `\Phi_{a, b}(\theta)` on `[1, \infty)`. -/
noncomputable def auxPhiUpperLarge (a b : ℝ) : ℝ :=
  Real.sqrt 2 ^ a * max (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * (2 / ((b + 1) * (b + 2) * (b + 3)))

theorem auxPhiUpperLarge_def (a b : ℝ) :
    auxPhiUpperLarge a b =
      Real.sqrt 2 ^ a * max (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) *
        (2 / ((b + 1) * (b + 2) * (b + 3))) := (rfl)

/-- Positivity of `auxPhiLowerSmall a b` for `b > -1`. -/
theorem auxPhiLowerSmall_pos (a : ℝ) {b : ℝ} (hb : -1 < b) : 0 < auxPhiLowerSmall a b := by
  rw [auxPhiLowerSmall_def]
  refine mul_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)) ?_
  exact div_pos zero_lt_two (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))

/-- Positivity of `auxPhiLowerLarge a b` for `b > -1`. -/
theorem auxPhiLowerLarge_pos (a : ℝ) {b : ℝ} (hb : -1 < b) : 0 < auxPhiLowerLarge a b := by
  rw [auxPhiLowerLarge_def]
  refine mul_pos (mul_pos (mul_pos (by norm_num) (by positivity))
    (lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _))) ?_
  exact div_pos (by positivity) (by linarith)

private lemma auxPhiUnitIntegrand_rewrite (a b θ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    auxPhiUnitIntegrand a b θ τ =
      Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
        ((Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) / (1 + τ)) ^ (-b) *
        (τ ^ 2 * (1 - τ) ^ b) := by
  set D : ℝ := Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)
  have hDpos : 0 < D := by
    linarith [Real.sqrt_pos.2 (by positivity : 0 < 1 + θ ^ 2), Real.sqrt_nonneg (1 + θ ^ 2 * τ ^ 2)]
  have h1add : 0 < 1 + τ := by linarith [hτ.1]
  rw [auxPhiUnitIntegrand, show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring,
    Real.mul_rpow (sub_pos.2 hτ.2).le h1add.le, mul_div_assoc, mul_assoc (τ ^ 2),
    mul_div_assoc ((1 - τ) ^ b), ← Real.div_rpow h1add.le hDpos.le,
    Real.rpow_neg (div_nonneg hDpos.le h1add.le), ← Real.inv_rpow (div_nonneg hDpos.le h1add.le),
    inv_div]
  ring

private lemma auxPhiUnit_bounds_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hb : -1 < b) (hθ : θ ∈ Set.Icc 0 1) :
    auxPhiLowerSmall a b ≤ auxPhiUnit a b θ ∧ auxPhiUnit a b θ ≤ auxPhiUpperSmall a b := by
  have hint := integrableOn_auxPhiUnitIntegrand a hb θ
  have hbeta := integrableOn_sq_mul_one_sub_rpow hb
  have hpoint : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      min 1 ((2 * Real.sqrt 2) ^ (-b)) * (τ ^ 2 * (1 - τ) ^ b) ≤ auxPhiUnitIntegrand a b θ τ ∧
        auxPhiUnitIntegrand a b θ τ ≤
          Real.sqrt 2 ^ a * max 1 ((2 * Real.sqrt 2) ^ (-b)) * (τ ^ 2 * (1 - τ) ^ b) := by
    intro τ hτ
    have hθτ2 : θ ^ 2 * τ ^ 2 ≤ 1 :=
      (mul_le_mul (by nlinarith [hθ.1, hθ.2] : θ ^ 2 ≤ 1) (by nlinarith [hτ.1, hτ.2] : τ ^ 2 ≤ 1)
        (sq_nonneg τ) zero_le_one).trans_eq (mul_one _)
    have hva1 : 1 ≤ Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a :=
      Real.one_le_rpow (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (θ * τ)])) ha
    have hva2 : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a ≤ Real.sqrt 2 ^ a :=
      Real.rpow_le_rpow (by positivity) (Real.sqrt_le_sqrt (by linarith)) ha
    set D : ℝ := Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)
    have hD1 : 2 ≤ D := by
      linarith [Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg θ] : (1 : ℝ) ^ 2 ≤ 1 + θ ^ 2),
        Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (θ * τ)] : (1 : ℝ) ^ 2 ≤ 1 + θ ^ 2 * τ ^ 2)]
    have hD2 : D ≤ 2 * Real.sqrt 2 := by
      linarith [Real.sqrt_le_sqrt (by nlinarith [hθ.1, hθ.2] : 1 + θ ^ 2 ≤ 2),
        Real.sqrt_le_sqrt (by linarith : 1 + θ ^ 2 * τ ^ 2 ≤ 2)]
    have hratio_mem : D / (1 + τ) ∈ Set.Icc 1 (2 * Real.sqrt 2) :=
      ⟨(one_le_div (by linarith [hτ.1])).2 (by linarith [hτ.2]),
        (div_le_iff₀ (by linarith [hτ.1])).2 (by nlinarith [hτ.1, Real.sqrt_nonneg 2, hD2])⟩
    have hrpow := rpow_mem_Icc_of_mem_Icc zero_lt_one hratio_mem (-b)
    rw [Real.one_rpow] at hrpow
    rw [auxPhiUnitIntegrand_rewrite a b θ hτ]
    have hfac_nn : 0 ≤ τ ^ 2 * (1 - τ) ^ b :=
      mul_nonneg (sq_nonneg τ) (Real.rpow_nonneg (sub_pos.2 hτ.2).le b)
    have hmin_nn : 0 ≤ min 1 ((2 * Real.sqrt 2) ^ (-b)) :=
      (lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)).le
    refine ⟨?_, mul_le_mul_of_nonneg_right
      (mul_le_mul hva2 hrpow.2 (hmin_nn.trans hrpow.1) (by positivity)) hfac_nn⟩
    calc
      min 1 ((2 * Real.sqrt 2) ^ (-b)) * (τ ^ 2 * (1 - τ) ^ b) =
          1 * min 1 ((2 * Real.sqrt 2) ^ (-b)) * (τ ^ 2 * (1 - τ) ^ b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hva1 hrpow.1 hmin_nn (by positivity)) hfac_nn
  refine ⟨?_, ?_⟩
  · rw [auxPhiLowerSmall_def, ← integral_sq_mul_one_sub_rpow hb, ← integral_const_mul]
    exact setIntegral_mono_on (hbeta.const_mul _) hint measurableSet_Ioo fun τ hτ ↦ (hpoint τ hτ).1
  · rw [auxPhiUpperSmall_def, ← integral_sq_mul_one_sub_rpow hb, ← integral_const_mul]
    exact setIntegral_mono_on hint (hbeta.const_mul _) measurableSet_Ioo fun τ hτ ↦ (hpoint τ hτ).2

/-- Small-`\theta` two-sided bounds `\Phi_{a, b}(\theta) \sim \theta^{3 + 2 b}` on `[0, 1]` for
`a \ge 0` and `b > -1`. -/
theorem auxPhi_bounds_Icc {a b θ : ℝ} (ha : 0 ≤ a) (hb : -1 < b) (hθ : θ ∈ Set.Icc 0 1) :
    auxPhiLowerSmall a b * θ ^ (3 + 2 * b) ≤ auxPhi a b θ ∧
      auxPhi a b θ ≤ auxPhiUpperSmall a b * θ ^ (3 + 2 * b) := by
  obtain ⟨hlo, hhi⟩ := auxPhiUnit_bounds_Icc ha hb hθ
  have hpow : 0 ≤ θ ^ (3 + 2 * b) := Real.rpow_nonneg hθ.1 _
  have heq : auxPhi a b θ = θ ^ (3 + 2 * b) * auxPhiUnit a b θ := auxPhi_eq_unit_integral a hb hθ.1
  rw [heq]; exact ⟨by nlinarith, by nlinarith⟩

/-- Ordering `auxPhiLowerSmall a b \le auxPhiUpperSmall a b` for `a \ge 0` and `b > -1`. -/
theorem auxPhiLowerSmall_le_auxPhiUpperSmall {a b : ℝ} (ha : 0 ≤ a) (hb : -1 < b) :
    auxPhiLowerSmall a b ≤ auxPhiUpperSmall a b := by
  have h := auxPhi_bounds_Icc ha hb (θ := 1) ⟨zero_le_one, le_rfl⟩
  simpa using h.1.trans h.2

/-- Positivity of `auxPhiUpperSmall a b` for `a \ge 0` and `b > -1`. -/
theorem auxPhiUpperSmall_pos {a b : ℝ} (ha : 0 ≤ a) (hb : -1 < b) : 0 < auxPhiUpperSmall a b :=
  (auxPhiLowerSmall_pos a hb).trans_le (auxPhiLowerSmall_le_auxPhiUpperSmall ha hb)

/-- Large-`\theta` two-sided bounds `\Phi_{a, b}(\theta) \sim \theta^{3 + b + a}` on `[1, \infty)`
for `a \ge 0` and `b > -1`. -/
theorem auxPhi_bounds_Ici {a b θ : ℝ} (ha : 0 ≤ a) (hb : -1 < b) (hθ : θ ∈ Set.Ici 1) :
    auxPhiLowerLarge a b * θ ^ (3 + b + a) ≤ auxPhi a b θ ∧
      auxPhi a b θ ≤ auxPhiUpperLarge a b * θ ^ (3 + b + a) := by
  have hθ1 : 1 ≤ θ := hθ
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ1
  have hint := integrableOn_auxPhiUnitIntegrand a hb θ
  have hpow_split : θ ^ (3 + b + a) = θ ^ (3 + 2 * b) * θ ^ (a - b) := by
    rw [← Real.rpow_add hθ0]; congr 1; ring
  have heq : auxPhi a b θ = θ ^ (3 + 2 * b) * auxPhiUnit a b θ :=
    auxPhi_eq_unit_integral a hb hθ0.le
  rw [heq, hpow_split]
  have hθ_pow_pos : 0 < θ ^ (3 + 2 * b) := Real.rpow_pos_of_pos hθ0 _
  have hratio_bd : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      min (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * θ ^ (-b) ≤
          ((Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) / (1 + τ)) ^ (-b) ∧
        ((Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) / (1 + τ)) ^ (-b) ≤
          max (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * θ ^ (-b) := by
    intro τ hτ
    set q : ℝ := (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) / ((1 + τ) * θ)
    have hq_mem : q ∈ Set.Icc (1 / 2) (2 * Real.sqrt 2) := by
      have hu_lo : θ ≤ Real.sqrt (1 + θ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      have hu_hi : Real.sqrt (1 + θ ^ 2) ≤ Real.sqrt 2 * θ :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt zero_le_two, hθ1]⟩
      have hθτ_sq : θ ^ 2 * τ ^ 2 ≤ θ ^ 2 :=
        (mul_le_mul_of_nonneg_left (by nlinarith [hτ.1, hτ.2] : τ ^ 2 ≤ 1)
          (sq_nonneg θ)).trans_eq (mul_one _)
      have hv_hi : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ≤ Real.sqrt 2 * θ :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt zero_le_two, hθ1]⟩
      have hden_pos : 0 < (1 + τ) * θ := mul_pos (by linarith [hτ.1]) hθ0
      exact ⟨(le_div_iff₀ hden_pos).2
          (by nlinarith [hτ.2, Real.sqrt_nonneg (1 + θ ^ 2 * τ ^ 2)]),
        (div_le_iff₀ hden_pos).2 (by nlinarith [hτ.1, Real.sqrt_nonneg 2])⟩
    have hqr := rpow_mem_Icc_of_mem_Icc (by norm_num : (0 : ℝ) < 1 / 2) hq_mem (-b)
    rw [show (1 / 2 : ℝ) ^ (-b) = 2 ^ b by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]] at hqr
    rw [show (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) / (1 + τ) = q * θ by
      dsimp only [q]; field_simp, Real.mul_rpow (le_trans (by norm_num) hq_mem.1) hθ0.le]
    exact ⟨mul_le_mul_of_nonneg_right hqr.1 (by positivity),
      mul_le_mul_of_nonneg_right hqr.2 (by positivity)⟩
  have hθ_ab : θ ^ a * θ ^ (-b) = θ ^ (a - b) := by rw [← Real.rpow_add hθ0, sub_eq_add_neg]
  have hmin_pos : 0 < min (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) :=
    lt_min (Real.rpow_pos_of_pos zero_lt_two b) (Real.rpow_pos_of_pos (by positivity) (-b))
  refine ⟨?_, ?_⟩
  · have hsub_half : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo (by norm_num) le_rfl
    have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] auxPhiUnitIntegrand a b θ :=
      (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ by
        unfold auxPhiUnitIntegrand
        exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg τ) (by positivity))
          (Real.rpow_nonneg (by nlinarith [hτ.1, hτ.2]) b)) (by positivity)
    set c₀ : ℝ := (1 / 4) * 2 ^ (-a) * min (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * θ ^ (a - b)
    have hlow_int : c₀ * ((1 / 2) ^ (b + 1) / (b + 1)) ≤ auxPhiUnit a b θ := by
      have h1 : c₀ * ((1 / 2) ^ (b + 1) / (b + 1)) =
          ∫ τ in Set.Ioo (1 / 2 : ℝ) 1, c₀ * (1 - τ) ^ b := by
        rw [integral_const_mul, integral_one_sub_rpow_Ioo hb (by norm_num)]; norm_num
      rw [h1]
      refine (setIntegral_mono_on ((integrableOn_sub_rpow hb (by norm_num)).const_mul c₀)
        (hint.mono_set hsub_half) measurableSet_Ioo fun τ hτ ↦ ?_).trans
          (setIntegral_mono_set hint hnonneg_ae (Eventually.of_forall fun _ hx ↦ hsub_half hx))
      have hτ0 : τ ∈ Set.Ioo (0 : ℝ) 1 := hsub_half hτ
      have hv_lo : 2 ^ (-a) * θ ^ a ≤ Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a := by
        have hsq : (θ / 2) ^ 2 ≤ θ ^ 2 * τ ^ 2 := by
          have := mul_le_mul_of_nonneg_left (by nlinarith [hτ.1] : (1 / 4 : ℝ) ≤ τ ^ 2)
            (sq_nonneg θ)
          linarith
        have hle : θ / 2 ≤ Real.sqrt (1 + θ ^ 2 * τ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
        have hdiv : (θ / 2) ^ a = 2 ^ (-a) * θ ^ a := by
          rw [div_eq_mul_inv, Real.mul_rpow hθ0.le (by positivity), Real.inv_rpow zero_le_two,
            Real.rpow_neg zero_le_two, mul_comm]
        exact hdiv ▸ Real.rpow_le_rpow (by positivity) hle ha
      rw [auxPhiUnitIntegrand_rewrite a b θ hτ0]
      have hprod1 : 2 ^ (-a) * min (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * θ ^ (a - b) ≤
          Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
            ((Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) / (1 + τ)) ^ (-b) := by
        rw [← hθ_ab, show 2 ^ (-a) * min (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * (θ ^ a * θ ^ (-b)) =
          (2 ^ (-a) * θ ^ a) * (min (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * θ ^ (-b)) by ring]
        exact mul_le_mul hv_lo (hratio_bd τ hτ0).1 (mul_nonneg hmin_pos.le (by positivity))
          (by positivity)
      have hprod1_nn : 0 ≤ Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
          ((Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) / (1 + τ)) ^ (-b) :=
        (mul_nonneg (mul_nonneg (by positivity) hmin_pos.le) (by positivity)).trans hprod1
      calc
        c₀ * (1 - τ) ^ b =
            (2 ^ (-a) * min (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * θ ^ (a - b)) *
              ((1 / 4) * (1 - τ) ^ b) := by dsimp only [c₀]; ring
        _ ≤ _ := mul_le_mul hprod1
          (mul_le_mul_of_nonneg_right (by nlinarith [hτ.1])
            (Real.rpow_nonneg (sub_pos.2 hτ.2).le b))
          (mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_pos.2 hτ.2).le b)) hprod1_nn
    calc
      auxPhiLowerLarge a b * (θ ^ (3 + 2 * b) * θ ^ (a - b)) =
          θ ^ (3 + 2 * b) * (c₀ * ((1 / 2) ^ (b + 1) / (b + 1))) := by
        rw [auxPhiLowerLarge_def]; dsimp only [c₀]; ring
      _ ≤ θ ^ (3 + 2 * b) * auxPhiUnit a b θ :=
        mul_le_mul_of_nonneg_left hlow_int hθ_pow_pos.le
  · set c₁ : ℝ := Real.sqrt 2 ^ a * max (2 ^ b) ((2 * Real.sqrt 2) ^ (-b)) * θ ^ (a - b)
    have hup_int : auxPhiUnit a b θ ≤ c₁ * (2 / ((b + 1) * (b + 2) * (b + 3))) := by
      rw [← integral_sq_mul_one_sub_rpow hb, ← integral_const_mul]
      refine setIntegral_mono_on hint ((integrableOn_sq_mul_one_sub_rpow hb).const_mul c₁)
        measurableSet_Ioo fun τ hτ ↦ ?_
      rw [auxPhiUnitIntegrand_rewrite a b θ hτ]
      have hv_hi : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a ≤ Real.sqrt 2 ^ a * θ ^ a := by
        have hθτ_sq : θ ^ 2 * τ ^ 2 ≤ θ ^ 2 :=
          (mul_le_mul_of_nonneg_left (by nlinarith [hτ.1, hτ.2] : τ ^ 2 ≤ 1)
            (sq_nonneg θ)).trans_eq (mul_one _)
        have hle : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ≤ Real.sqrt 2 * θ :=
          Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt zero_le_two, hθ1]⟩
        rw [← Real.mul_rpow (by positivity) hθ0.le]
        exact Real.rpow_le_rpow (by positivity) hle ha
      have hprod : Real.sqrt (1 + θ ^ 2 * τ ^ 2) ^ a *
          ((Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + θ ^ 2 * τ ^ 2)) / (1 + τ)) ^ (-b) ≤ c₁ := by
        dsimp only [c₁]; rw [← hθ_ab]
        exact (mul_le_mul hv_hi (hratio_bd τ hτ).2
          ((mul_pos hmin_pos (Real.rpow_pos_of_pos hθ0 _)).le.trans (hratio_bd τ hτ).1)
          (by positivity)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right hprod
        (mul_nonneg (sq_nonneg τ) (Real.rpow_nonneg (sub_pos.2 hτ.2).le b))
    calc
      θ ^ (3 + 2 * b) * auxPhiUnit a b θ ≤
          θ ^ (3 + 2 * b) * (c₁ * (2 / ((b + 1) * (b + 2) * (b + 3)))) :=
        mul_le_mul_of_nonneg_left hup_int hθ_pow_pos.le
      _ = auxPhiUpperLarge a b * (θ ^ (3 + 2 * b) * θ ^ (a - b)) := by
        rw [auxPhiUpperLarge_def]; dsimp only [c₁]; ring

/-- Ordering `auxPhiLowerLarge a b \le auxPhiUpperLarge a b` for `a \ge 0` and `b > -1`. -/
theorem auxPhiLowerLarge_le_auxPhiUpperLarge {a b : ℝ} (ha : 0 ≤ a) (hb : -1 < b) :
    auxPhiLowerLarge a b ≤ auxPhiUpperLarge a b := by
  have h := auxPhi_bounds_Ici ha hb (θ := 1) le_rfl
  simpa using h.1.trans h.2

/-- Positivity of `auxPhiUpperLarge a b` for `a \ge 0` and `b > -1`. -/
theorem auxPhiUpperLarge_pos {a b : ℝ} (ha : 0 ≤ a) (hb : -1 < b) : 0 < auxPhiUpperLarge a b :=
  (auxPhiLowerLarge_pos a hb).trans_le (auxPhiLowerLarge_le_auxPhiUpperLarge ha hb)

/-- Strict positivity `\Phi_{a, b}(\theta) > 0` for `a \ge 0`, `b > -1`, and `\theta > 0`. -/
theorem auxPhi_pos {a b θ : ℝ} (ha : 0 ≤ a) (hb : -1 < b) (hθ : 0 < θ) : 0 < auxPhi a b θ := by
  rcases le_or_gt θ 1 with hle | hgt
  · exact (mul_pos (auxPhiLowerSmall_pos a hb) (Real.rpow_pos_of_pos hθ _)).trans_le
      (auxPhi_bounds_Icc ha hb ⟨hθ.le, hle⟩).1
  · exact (mul_pos (auxPhiLowerLarge_pos a hb) (Real.rpow_pos_of_pos hθ _)).trans_le
      (auxPhi_bounds_Ici ha hb hgt.le).1

/-- Explicit Lipschitz constant `C_\ast > 0` for `\Phi_{a, b}` on `[0, 1]`. -/
noncomputable def auxPhiLipConst (a b : ℝ) : ℝ :=
  (3 + 2 * b) * auxPhiUpperSmall a b +
    (|a| * max 1 (Real.sqrt 5 ^ (a - 1)) * max (2 ^ (-b)) ((2 * Real.sqrt 5) ^ (-b)) +
      max 1 (Real.sqrt 5 ^ a) *
        (2 * |b| * max (2 ^ (-b - 1)) ((2 * Real.sqrt 5) ^ (-b - 1)))) / (min b 0 + 1)

theorem auxPhiLipConst_def (a b : ℝ) :
    auxPhiLipConst a b =
      (3 + 2 * b) * auxPhiUpperSmall a b +
        (|a| * max 1 (Real.sqrt 5 ^ (a - 1)) * max (2 ^ (-b)) ((2 * Real.sqrt 5) ^ (-b)) +
          max 1 (Real.sqrt 5 ^ a) *
            (2 * |b| * max (2 ^ (-b - 1)) ((2 * Real.sqrt 5) ^ (-b - 1)))) / (min b 0 + 1) := (rfl)

private lemma auxPhiLipConst_eq_unitDerivBoundConst (a b : ℝ) :
    auxPhiLipConst a b =
      (3 + 2 * b) * auxPhiUpperSmall a b + unitDerivBoundConst a b 2 / (min b 0 + 1) := by
  rw [auxPhiLipConst_def, unitDerivBoundConst]; norm_num

/-- Strict positivity of `auxPhiLipConst a b` for `a \ge 0` and `b > -1`. -/
theorem auxPhiLipConst_pos {a b : ℝ} (ha : 0 ≤ a) (hb : -1 < b) : 0 < auxPhiLipConst a b := by
  rw [auxPhiLipConst_def]
  have h1 : 0 < (3 + 2 * b) * auxPhiUpperSmall a b :=
    mul_pos (by linarith) (auxPhiUpperSmall_pos ha hb)
  have hden : 0 < min b 0 + 1 := by linarith [lt_min hb (by norm_num : (-1 : ℝ) < 0)]
  have hnum : 0 ≤ |a| * max 1 (Real.sqrt 5 ^ (a - 1)) * max (2 ^ (-b)) ((2 * Real.sqrt 5) ^ (-b)) +
      max 1 (Real.sqrt 5 ^ a) * (2 * |b| * max (2 ^ (-b - 1)) ((2 * Real.sqrt 5) ^ (-b - 1))) :=
    add_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg a) (le_max_of_le_left zero_le_one))
        (le_max_of_le_left (by positivity)))
      (mul_nonneg (le_max_of_le_left zero_le_one)
        (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg b)) (le_max_of_le_left (by positivity))))
  exact add_pos_of_pos_of_nonneg h1 (div_nonneg hnum hden.le)

/-- Uniform Lipschitz estimate for `\Phi_{a, b}` on `[0, 1]` for `a \ge 0` and `b > -1`. -/
theorem abs_auxPhi_sub_le {a b θ θ' : ℝ} (ha : 0 ≤ a) (hb : -1 < b)
    (hθ : θ ∈ Set.Icc 0 1) (hθ' : θ' ∈ Set.Icc 0 1) :
    |auxPhi a b θ - auxPhi a b θ'| ≤ auxPhiLipConst a b * |θ - θ'| := by
  have hderiv_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∃ d : ℝ, HasDerivAt (auxPhi a b) d x ∧ |d| ≤ auxPhiLipConst a b := by
    intro x hx
    obtain ⟨hdu, hbdu⟩ := hasDerivAt_auxPhiUnit a hb x
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ (3 + 2 * b)) ((3 + 2 * b) * x ^ (2 + 2 * b)) x := by
      refine (Real.hasDerivAt_rpow_const (x := x) (p := 3 + 2 * b) (Or.inl hx.1.ne')).congr_deriv ?_
      show (3 + 2 * b) * x ^ (3 + 2 * b - 1) = (3 + 2 * b) * x ^ (2 + 2 * b)
      congr 2; ring
    have hd : HasDerivAt (auxPhi a b)
        ((3 + 2 * b) * x ^ (2 + 2 * b) * auxPhiUnit a b x +
          x ^ (3 + 2 * b) * ∫ τ in Set.Ioo (0 : ℝ) 1, auxPhiUnitIntegrandDeriv a b x τ) x := by
      refine (hp.mul hdu).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx.1] with t ht using auxPhi_eq_unit_integral a hb ht.le
    refine ⟨_, hd, ?_⟩
    have hx_abs : |x| < 2 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hpow1 : x ^ (2 + 2 * b) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
    have hpow2 : x ^ (3 + 2 * b) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
    have hu_bd := auxPhiUnit_bounds_Icc ha hb ⟨hx.1.le, hx.2.le⟩
    have hu_nn : 0 ≤ auxPhiUnit a b x := (auxPhiLowerSmall_pos a hb).le.trans hu_bd.1
    refine (abs_add_le _ _).trans ?_
    rw [auxPhiLipConst_eq_unitDerivBoundConst]
    refine add_le_add ?_ ?_
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx.1.le _)) hu_nn)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by linarith)) hu_bd.2 hu_nn
        (by linarith)).trans_eq (by ring)
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
      exact (mul_le_mul hpow2 (hbdu 2 hx_abs) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  wlog hle : θ ≤ θ' generalizing θ θ'
  · rw [abs_sub_comm, abs_sub_comm θ]; exact this hθ' hθ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (auxPhi a b)
      (fun x ↦ deriv (auxPhi a b) x) hlt ((continuous_auxPhi a hb).continuousOn)
      (fun x hx ↦ by
        obtain ⟨d, hd, -⟩ := hderiv_Ioo x ⟨lt_of_le_of_lt hθ.1 hx.1, lt_of_lt_of_le hx.2 hθ'.2⟩
        exact hd.deriv ▸ hd)
    obtain ⟨d, hd, hdbd⟩ := hderiv_Ioo c ⟨lt_of_le_of_lt hθ.1 hc.1, lt_of_lt_of_le hc.2 hθ'.2⟩
    have hd_eq : deriv (auxPhi a b) c = d := hd.deriv
    rw [hd_eq, eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope
    have hsub_pos : 0 < θ' - θ := sub_pos.2 hlt
    rw [abs_sub_comm, ← hslope, abs_mul, abs_sub_comm θ, abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right hdbd hsub_pos.le

private lemma integrableOn_auxPhi_conj (a : ℝ) {b : ℝ} (hb : -1 < b) {θ : ℝ} (hθ : 0 ≤ θ) :
    IntegrableOn
      (fun ξ : ℝ ↦ ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a *
        (Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2)) ^ b)
      (Set.Ioo (0 : ℝ) θ) := by
  have hmin : -1 < min b 0 := lt_min hb (by norm_num : (-1 : ℝ) < 0)
  set N : ℝ := θ ^ 2 * max 1 (Real.sqrt (1 + θ ^ 2) ^ a) *
    max ((θ / (2 * Real.sqrt (1 + θ ^ 2))) ^ b) ((2 * θ) ^ b) * max 1 (θ ^ b)
  refine ((integrableOn_sub_rpow hmin hθ).const_mul N).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
  have hθ_pos : 0 < θ := hξ.1.trans hξ.2
  have hv_mem : Real.sqrt (1 + ξ ^ 2) ∈ Set.Icc 1 (Real.sqrt (1 + θ ^ 2)) :=
    ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ξ]),
      Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2])⟩
  have hva : Real.sqrt (1 + ξ ^ 2) ^ a ≤ max 1 (Real.sqrt (1 + θ ^ 2) ^ a) := by
    simpa using (rpow_mem_Icc_of_mem_Icc zero_lt_one hv_mem a).2
  set q : ℝ := (Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2)) / (θ - ξ)
  have hsub_pos : 0 < θ - ξ := sub_pos.2 hξ.2
  have hden_pos : 0 < Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2) := by
    have hv1 : 1 ≤ Real.sqrt (1 + ξ ^ 2) := hv_mem.1
    linarith [Real.sqrt_nonneg (1 + θ ^ 2)]
  have hq_eq : q = (θ + ξ) / (Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2)) := by
    dsimp only [q]
    rw [← conj_sqrt_sub_eq, div_eq_div_iff hsub_pos.ne' hden_pos.ne']
    have hne : Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2) ≠ 0 := hden_pos.ne'
    field_simp; ring
  have hq_mem : q ∈ Set.Icc (θ / (2 * Real.sqrt (1 + θ ^ 2))) (2 * θ) := by
    rw [hq_eq]
    have hv1 : 1 ≤ Real.sqrt (1 + ξ ^ 2) := hv_mem.1
    have hv2 : Real.sqrt (1 + ξ ^ 2) ≤ Real.sqrt (1 + θ ^ 2) := hv_mem.2
    refine ⟨(div_le_div_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.2 (by positivity))) hden_pos).2
      (by nlinarith [hξ.1, Real.sqrt_nonneg (1 + θ ^ 2)]), ?_⟩
    have hden_ge : 1 ≤ Real.sqrt (1 + θ ^ 2) + Real.sqrt (1 + ξ ^ 2) := by
      linarith [Real.sqrt_nonneg (1 + θ ^ 2)]
    exact (div_le_iff₀ hden_pos).2 (by nlinarith [hξ.1, hξ.2, hden_ge])
  have hq_lo_pos : 0 < θ / (2 * Real.sqrt (1 + θ ^ 2)) :=
    div_pos hθ_pos (mul_pos zero_lt_two (Real.sqrt_pos.2 (by positivity)))
  have hqb : q ^ b ≤ max ((θ / (2 * Real.sqrt (1 + θ ^ 2))) ^ b) ((2 * θ) ^ b) :=
    (rpow_mem_Icc_of_mem_Icc hq_lo_pos hq_mem b).2
  have hA_eq : Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2) = q * (θ - ξ) := by
    dsimp only [q]; exact (div_mul_cancel₀ _ hsub_pos.ne').symm
  have hsub_bd : (θ - ξ) ^ b ≤ max 1 (θ ^ b) * (θ - ξ) ^ min b 0 := by
    rcases le_or_gt 0 b with hb0 | hb0
    · rw [min_eq_right hb0, Real.rpow_zero, mul_one]
      exact (Real.rpow_le_rpow hsub_pos.le (by linarith [hξ.1]) hb0).trans (le_max_right _ _)
    · rw [min_eq_left hb0.le]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hsub_pos.le b) (le_max_left 1 (θ ^ b))
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ξ) (by positivity))
    (Real.rpow_nonneg (sub_nonneg.2 hv_mem.2) b)), hA_eq,
    Real.mul_rpow (hq_lo_pos.le.trans hq_mem.1) hsub_pos.le]
  have h1 : ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a ≤ θ ^ 2 * max 1 (Real.sqrt (1 + θ ^ 2) ^ a) :=
    mul_le_mul (by nlinarith [hξ.1, hξ.2]) hva (by positivity) (sq_nonneg θ)
  have h2 : q ^ b * (θ - ξ) ^ b ≤
      max ((θ / (2 * Real.sqrt (1 + θ ^ 2))) ^ b) ((2 * θ) ^ b) *
        (max 1 (θ ^ b) * (θ - ξ) ^ min b 0) :=
    mul_le_mul hqb hsub_bd (Real.rpow_nonneg hsub_pos.le b)
      ((Real.rpow_pos_of_pos hq_lo_pos b).le.trans (le_max_left _ _))
  have h2_nn : 0 ≤ q ^ b * (θ - ξ) ^ b :=
    mul_nonneg (Real.rpow_nonneg (hq_lo_pos.le.trans hq_mem.1) b) (Real.rpow_nonneg hsub_pos.le b)
  calc
    ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a * (q ^ b * (θ - ξ) ^ b) ≤
        (θ ^ 2 * max 1 (Real.sqrt (1 + θ ^ 2) ^ a)) *
          (max ((θ / (2 * Real.sqrt (1 + θ ^ 2))) ^ b) ((2 * θ) ^ b) *
            (max 1 (θ ^ b) * (θ - ξ) ^ min b 0)) :=
      mul_le_mul h1 h2 h2_nn (mul_nonneg (sq_nonneg θ) (le_max_of_le_left zero_le_one))
    _ = N * (θ - ξ) ^ min b 0 := by dsimp only [N]; ring

/-- Shift identity `\Phi_{a, b}(\theta) - \sqrt{1 + \theta^2}\,\Phi_{a, b - 1}(\theta)
= -\Phi_{a + 1, b - 1}(\theta)` for `b > 0` and `\theta \ge 0`. -/
theorem auxPhi_sub_sqrt_mul_auxPhi (a : ℝ) {b θ : ℝ} (hb : 0 < b) (hθ : 0 ≤ θ) :
    auxPhi a b θ - Real.sqrt (1 + θ ^ 2) * auxPhi a (b - 1) θ = -auxPhi (a + 1) (b - 1) θ := by
  have hi_b := integrableOn_auxPhi_conj a (by linarith : -1 < b) hθ
  have hi_b1 := (integrableOn_auxPhi_conj a (by linarith : -1 < b - 1) hθ).const_mul
    (Real.sqrt (1 + θ ^ 2))
  rw [auxPhi_eq_conj_integral a b hθ, auxPhi_eq_conj_integral a (b - 1) hθ,
    auxPhi_eq_conj_integral (a + 1) (b - 1) hθ, ← integral_const_mul, ← integral_sub hi_b hi_b1,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
  set A : ℝ := Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2)
  have hA : 0 < A := sub_pos.2 (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hξ.1, hξ.2]))
  have hAb : A ^ b = A ^ (b - 1) * A := by rw [← Real.rpow_add_one hA.ne', sub_add_cancel]
  have hva : Real.sqrt (1 + ξ ^ 2) ^ (a + 1) = Real.sqrt (1 + ξ ^ 2) ^ a * Real.sqrt (1 + ξ ^ 2) :=
    Real.rpow_add_one (Real.sqrt_pos.2 (by positivity)).ne' a
  rw [hAb, hva]; dsimp only [A]; ring

private lemma auxPhi_nonneg_of_gt_neg_one (a : ℝ) {b : ℝ} (_hb : -1 < b) (θ : ℝ) :
    0 ≤ auxPhi a b θ := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [auxPhi_of_nonpos a b hθ]
  · rw [auxPhi_eq_conj_integral a b hθ.le]
    refine setIntegral_nonneg measurableSet_Ioo fun ξ hξ ↦ ?_
    have hpos : 0 ≤ Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2) :=
      sub_nonneg.2 (Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2]))
    positivity

private lemma auxPhi_eq_integral_auxPhi_sub_one (a : ℝ) {b θ : ℝ} (hb : 0 < b) (hθ : 0 ≤ θ) :
    auxPhi a b θ =
      ∫ s in (0 : ℝ)..θ, b * s / Real.sqrt (1 + s ^ 2) * auxPhi a (b - 1) s := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · simp
  · rw [intervalIntegral.integral_of_le hθ_pos.le, integral_Ioc_eq_integral_Ioo]
    set F : ℝ × ℝ → ℝ := fun p ↦
      if 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < θ then
        p.2 ^ 2 * Real.sqrt (1 + p.2 ^ 2) ^ a *
          (b * p.1 / Real.sqrt (1 + p.1 ^ 2) *
            (Real.sqrt (1 + p.1 ^ 2) - Real.sqrt (1 + p.2 ^ 2)) ^ (b - 1))
      else 0
    have hF_meas : Measurable F := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_lt measurable_const measurable_snd).inter
          ((measurableSet_lt measurable_snd measurable_fst).inter
            (measurableSet_lt measurable_fst measurable_const))
      · fun_prop
    have htonelli :
        (∫⁻ s, ∫⁻ ξ, ENNReal.ofReal (F (s, ξ))) = ∫⁻ ξ, ∫⁻ s, ENNReal.ofReal (F (s, ξ)) :=
      lintegral_lintegral_swap (Measurable.ennreal_ofReal hF_meas).aemeasurable
    have hb1 : -1 < b - 1 := by linarith
    have hlhs : (∫⁻ s, ∫⁻ ξ, ENNReal.ofReal (F (s, ξ))) =
        ENNReal.ofReal (∫ s in Set.Ioo (0 : ℝ) θ,
          b * s / Real.sqrt (1 + s ^ 2) * auxPhi a (b - 1) s) := by
      have h_inner : ∀ s : ℝ, (∫⁻ ξ, ENNReal.ofReal (F (s, ξ))) =
          if s ∈ Set.Ioo (0 : ℝ) θ then
            ENNReal.ofReal (b * s / Real.sqrt (1 + s ^ 2) * auxPhi a (b - 1) s)
          else 0 := by
        intro s; by_cases hs : s ∈ Set.Ioo (0 : ℝ) θ
        · simp only [hs, ↓reduceIte]
          have hint_s := (integrableOn_auxPhi_conj a hb1 hs.1.le).const_mul
            (b * s / Real.sqrt (1 + s ^ 2))
          have hnn_s : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) s)] fun ξ ↦
              b * s / Real.sqrt (1 + s ^ 2) * (ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a *
                (Real.sqrt (1 + s ^ 2) - Real.sqrt (1 + ξ ^ 2)) ^ (b - 1)) :=
            (ae_restrict_mem measurableSet_Ioo).mono fun ξ hξ ↦ by
              have hpos : 0 ≤ Real.sqrt (1 + s ^ 2) - Real.sqrt (1 + ξ ^ 2) :=
                sub_nonneg.2 (Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2]))
              have hs0 : 0 ≤ s := hs.1.le
              positivity
          rw [auxPhi_eq_conj_integral a (b - 1) hs.1.le, ← integral_const_mul,
            ofReal_integral_eq_lintegral_ofReal hint_s hnn_s,
            ← lintegral_indicator measurableSet_Ioo]
          congr 1; ext ξ; by_cases hξ : ξ ∈ Set.Ioo (0 : ℝ) s
          · have hcond : 0 < ξ ∧ ξ < s ∧ s < θ := ⟨hξ.1, hξ.2, hs.2⟩
            simp only [Set.indicator_of_mem hξ, F, hcond, and_self, ↓reduceIte]
            congr 1; ring
          · have hcond : ¬(0 < ξ ∧ ξ < s ∧ s < θ) := fun h ↦ hξ ⟨h.1, h.2.1⟩
            simp only [Set.indicator_of_notMem hξ, F, hcond, ↓reduceIte, ENNReal.ofReal_zero]
        · simp only [hs, ↓reduceIte]
          have hzero : ∀ ξ, F (s, ξ) = 0 := fun ξ ↦ by
            have hcond : ¬(0 < ξ ∧ ξ < s ∧ s < θ) := fun h ↦ hs ⟨h.1.trans h.2.1, h.2.2⟩
            simp only [F, hcond, ↓reduceIte]
          simp [hzero]
      simp_rw [h_inner]
      have hcont_outer : Continuous (fun s : ℝ ↦
          b * s / Real.sqrt (1 + s ^ 2) * auxPhi a (b - 1) s) :=
        ((continuous_const.mul continuous_id).div
          (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
          fun s ↦ (Real.sqrt_pos.2 (by positivity : 0 < 1 + s ^ 2)).ne').mul
          (continuous_auxPhi a hb1)
      have hint_outer : IntegrableOn
          (fun s : ℝ ↦ b * s / Real.sqrt (1 + s ^ 2) * auxPhi a (b - 1) s) (Set.Ioo (0 : ℝ) θ) :=
        hcont_outer.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hnn_outer : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) θ)]
          fun s : ℝ ↦ b * s / Real.sqrt (1 + s ^ 2) * auxPhi a (b - 1) s :=
        (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
          mul_nonneg (div_nonneg (mul_nonneg hb.le hs.1.le) (by positivity))
            (auxPhi_nonneg_of_gt_neg_one a hb1 s)
      rw [ofReal_integral_eq_lintegral_ofReal hint_outer hnn_outer,
        ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext s; by_cases hs : s ∈ Set.Ioo (0 : ℝ) θ <;> simp [hs]
    have hrhs : (∫⁻ ξ, ∫⁻ s, ENNReal.ofReal (F (s, ξ))) = ENNReal.ofReal (auxPhi a b θ) := by
      have h_inner : ∀ ξ : ℝ, (∫⁻ s, ENNReal.ofReal (F (s, ξ))) =
          if ξ ∈ Set.Ioo (0 : ℝ) θ then
            ENNReal.ofReal (ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a *
              (Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2)) ^ b)
          else 0 := by
        intro ξ; by_cases hξ : ξ ∈ Set.Ioo (0 : ℝ) θ
        · simp only [hξ, ↓reduceIte]
          set g : ℝ → ℝ := fun s ↦ (Real.sqrt (1 + s ^ 2) - Real.sqrt (1 + ξ ^ 2)) ^ b
          set g' : ℝ → ℝ := fun s ↦
            b * s / Real.sqrt (1 + s ^ 2) *
              (Real.sqrt (1 + s ^ 2) - Real.sqrt (1 + ξ ^ 2)) ^ (b - 1)
          have hg_cont : ContinuousOn g (Set.Icc ξ θ) :=
            ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr hb.le
          have hg_deriv : ∀ s ∈ Set.Ioo ξ θ, HasDerivAt g (g' s) s := fun s hs ↦ by
            have hu : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + ξ ^ 2))
                (s / Real.sqrt (1 + s ^ 2)) s := by
              simpa using (hasDerivAt_sqrt_one_add_mul_sq 1 s).sub_const (Real.sqrt (1 + ξ ^ 2))
            have hpos : 0 < Real.sqrt (1 + s ^ 2) - Real.sqrt (1 + ξ ^ 2) :=
              sub_pos.2 (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hξ.1, hs.1]))
            exact (hu.rpow_const (p := b) (Or.inl hpos.ne')).congr_deriv (by dsimp only [g']; ring)
          have hg'_nn : ∀ s ∈ Set.Ioo ξ θ, 0 ≤ g' s := fun s hs ↦ by
            dsimp only [g']
            have hpos : 0 ≤ Real.sqrt (1 + s ^ 2) - Real.sqrt (1 + ξ ^ 2) :=
              sub_nonneg.2 (Real.sqrt_le_sqrt (by nlinarith [hξ.1, hs.1]))
            have hs0 : 0 ≤ s := (hξ.1.trans hs.1).le
            positivity
          have hg'_int_ioc : IntegrableOn g' (Set.Ioc ξ θ) :=
            intervalIntegral.integrableOn_deriv_of_nonneg hg_cont hg_deriv hg'_nn
          have hg_ftc : ∫ s in Set.Ioo ξ θ, g' s =
              (Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2)) ^ b := by
            rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ.2.le,
              intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.2.le hg_cont hg_deriv
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hξ.2.le).2 hg'_int_ioc)]
            simp [g, Real.zero_rpow hb.ne']
          set cξ : ℝ := ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a
          have hcξ : 0 ≤ cξ := by positivity
          have hint_c : IntegrableOn (fun s ↦ cξ * g' s) (Set.Ioo ξ θ) :=
            ((integrableOn_Ioc_iff_integrableOn_Ioo).1 hg'_int_ioc).const_mul cξ
          have hnn_c : 0 ≤ᵐ[volume.restrict (Set.Ioo ξ θ)] fun s ↦ cξ * g' s :=
            (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ mul_nonneg hcξ (hg'_nn s hs)
          rw [← hg_ftc, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint_c hnn_c,
            ← lintegral_indicator measurableSet_Ioo]
          congr 1; ext s; by_cases hs : s ∈ Set.Ioo ξ θ
          · have hcond : 0 < ξ ∧ ξ < s ∧ s < θ := ⟨hξ.1, hs.1, hs.2⟩
            simp only [Set.indicator_of_mem hs, F, cξ, g', hcond, and_self, ↓reduceIte]
          · have hcond : ¬(0 < ξ ∧ ξ < s ∧ s < θ) := fun h ↦ hs ⟨h.2.1, h.2.2⟩
            simp only [Set.indicator_of_notMem hs, F, hcond, ↓reduceIte, ENNReal.ofReal_zero]
        · simp only [hξ, ↓reduceIte]
          have hzero : ∀ s, F (s, ξ) = 0 := fun s ↦ by
            have hcond : ¬(0 < ξ ∧ ξ < s ∧ s < θ) := fun h ↦ hξ ⟨h.1, h.2.1.trans h.2.2⟩
            simp only [F, hcond, ↓reduceIte]
          simp [hzero]
      simp_rw [h_inner]
      have hint_phi := integrableOn_auxPhi_conj a (by linarith : -1 < b) hθ_pos.le
      have hnn_phi : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) θ)] fun ξ : ℝ ↦
          ξ ^ 2 * Real.sqrt (1 + ξ ^ 2) ^ a *
            (Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2)) ^ b :=
        (ae_restrict_mem measurableSet_Ioo).mono fun ξ hξ ↦ by
          have hpos : 0 ≤ Real.sqrt (1 + θ ^ 2) - Real.sqrt (1 + ξ ^ 2) :=
            sub_nonneg.2 (Real.sqrt_le_sqrt (by nlinarith [hξ.1, hξ.2]))
          positivity
      rw [auxPhi_eq_conj_integral a b hθ_pos.le,
        ofReal_integral_eq_lintegral_ofReal hint_phi hnn_phi,
        ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext ξ; by_cases hξ : ξ ∈ Set.Ioo (0 : ℝ) θ <;> simp [hξ]
    rw [hlhs, hrhs] at htonelli
    have hint_nn : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) θ,
        b * s / Real.sqrt (1 + s ^ 2) * auxPhi a (b - 1) s :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (div_nonneg (mul_nonneg hb.le hs.1.le) (by positivity))
          (auxPhi_nonneg_of_gt_neg_one a hb1 s)
    exact ((ENNReal.ofReal_eq_ofReal_iff hint_nn
      (auxPhi_nonneg_of_gt_neg_one a (by linarith) θ)).1 htonelli).symm

/-- For `b > 0` and `\theta > 0`, `\Phi_{a, b}` has derivative
`\frac{b \theta}{\sqrt{1 + \theta^2}} \Phi_{a, b - 1}(\theta)`. -/
theorem hasDerivAt_auxPhi (a : ℝ) {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ) :
    HasDerivAt (auxPhi a b) (b * θ / Real.sqrt (1 + θ ^ 2) * auxPhi a (b - 1) θ) θ := by
  have hcont : Continuous (fun s : ℝ ↦ b * s / Real.sqrt (1 + s ^ 2) * auxPhi a (b - 1) s) :=
    ((continuous_const.mul continuous_id).div
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
      fun s ↦ (Real.sqrt_pos.2 (by positivity : 0 < 1 + s ^ 2)).ne').mul
      (continuous_auxPhi a (by linarith))
  refine (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 θ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont.continuousAt).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hθ] with u hu using auxPhi_eq_integral_auxPhi_sub_one a hb hu.le

end AuxPhi

end Papers.arxiv_2202_01835
