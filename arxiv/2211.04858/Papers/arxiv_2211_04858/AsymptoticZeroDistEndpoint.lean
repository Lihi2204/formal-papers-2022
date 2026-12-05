module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.AsymptoticZeroDist
public import Papers.arxiv_2211_04858.EmpiricalZeroMeasure
public import Papers.arxiv_2211_04858.TypeIIZeros

import PaperLib.Analysis.Real.CardanoCubic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2211_04858.AsymptoticZeroDistCube
import Papers.arxiv_2211_04858.TypeII

/-!
# Endpoint Asymptotics and Vieta First Moments (Section 3.4.2)

Formalizes the endpoint-asymptotic and Vieta first-moment claims of Section 3.4.2
(*Asymptotic zero distribution and largest zero*, lines 750–752) of Van Assche and Wolfs,
*"Multiple orthogonal polynomials associated with the exponential integral"* (`arXiv:2211.04858`),
proved under standard Lean axioms:

1. **Endpoint asymptotics of `azdDensity` (lines 750–752)**: establishes the left-endpoint power
   asymptotic `u(x) ~ (√3 / (2 π)) q₂^{1/3} x^{-2/3}` as `x → 0⁺` (`0 < q₂`) and the
   right-endpoint square-root bound `u(x) = O((c_{q₁, q₂} - x)^{1/2})` as `x → c⁻` (`0 ≤ q₂`).
2. **Vieta first moment of `P_{n₁, n₂}` and `azdMeasure`**: computes the exact sum of the type II
   zeros `typeIIZero` via Vieta's formula and `coeff_typeIIMonicPoly`, proves the empirical mean
   converges to `1 / (1 + q₂)`, and identifies `∫ x, x ∂azdMeasure q₁ q₂ = 1 / (1 + q₂)`.

## Main declarations

* `tendsto_azdDensity_div_left_endpoint`, `azdDensity_isEquivalent_left_endpoint`,
  `azdDensity_isBigO_right_endpoint`.
* `sum_typeIIZero_eq`, `integral_id_typeIIEmpiricalMeasure`,
  `tendsto_integral_id_typeIIEmpiricalMeasure`, `integral_eq_integral_azdMeasure_of_eqOn`,
  `integral_id_azdMeasure`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4.2, endpoint behavior (lines 750–752): `tendsto_azdDensity_div_left_endpoint`,
    `azdDensity_isEquivalent_left_endpoint`, `azdDensity_isBigO_right_endpoint`.
  - Section 3.4.2, Vieta first moment of `P_{n₁, n₂}` and `azdMeasure`: `sum_typeIIZero_eq`,
    `integral_id_typeIIEmpiricalMeasure`, `tendsto_integral_id_typeIIEmpiricalMeasure`,
    `integral_id_azdMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Asymptotics Filter Finset MeasureTheory Polynomial Set
open scoped BoundedContinuousFunction ENNReal Topology

/-! ### 1. Endpoint Asymptotics of `azdDensity` (Lines 750–752) -/

section EndpointAsymptotics

private lemma continuous_azdQuad (q₁ q₂ : ℝ) : Continuous (azdQuad q₁ q₂) := by
  have h : azdQuad q₁ q₂ = fun x ↦
      -(1 + q₂) ^ 2 * x ^ 2 + (4 * q₁ ^ 3 + 18 * q₁ * q₂) * x + 27 * q₂ ^ 2 :=
    funext (azdQuad_def q₁ q₂)
  rw [h]; fun_prop

private lemma continuous_azdRadicandPlus (q₁ q₂ : ℝ) : Continuous (azdRadicandPlus q₁ q₂) := by
  have h : azdRadicandPlus q₁ q₂ = fun x ↦
      2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ + 3 * √3 * √(azdQuad q₁ q₂ x) :=
    funext (azdRadicandPlus_def q₁ q₂)
  rw [h]
  exact (by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 2 - 9 * q₁ * x - 27 * q₂).add
    (continuous_const.mul (continuous_azdQuad q₁ q₂).sqrt)

private lemma continuous_azdRadicandMinus (q₁ q₂ : ℝ) : Continuous (azdRadicandMinus q₁ q₂) := by
  have h : azdRadicandMinus q₁ q₂ = fun x ↦
      2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ - 3 * √3 * √(azdQuad q₁ q₂ x) :=
    funext (azdRadicandMinus_def q₁ q₂)
  rw [h]
  exact (by fun_prop : Continuous fun x : ℝ ↦ 2 * x ^ 2 - 9 * q₁ * x - 27 * q₂).sub
    (continuous_const.mul (continuous_azdQuad q₁ q₂).sqrt)

/-- **Left-endpoint asymptotic (line 751)**: for `0 < q₂` and `q₁ + q₂ = 1`,
`azdDensity q₁ q₂ x / ((√3 / (2 * π)) * q₂ ^ (1 / 3) * x ^ (-(2 / 3))) → 1` as `x → 0⁺`. -/
theorem tendsto_azdDensity_div_left_endpoint {q₁ q₂ : ℝ} (hq₂ : 0 < q₂) (hq : q₁ + q₂ = 1) :
    Tendsto (fun x : ℝ ↦ azdDensity q₁ q₂ x /
        ((√3 / (2 * Real.pi)) * q₂ ^ ((1 : ℝ) / 3) * x ^ (-((2 : ℝ) / 3))))
      (𝓝[>] 0) (𝓝 1) := by
  have hc_pos : 0 < azdUpperEndpoint q₁ q₂ := azdUpperEndpoint_pos hq₂.le hq
  set C₀ : ℝ := 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * q₂ ^ ((1 : ℝ) / 3)
  have h21_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hq2_pos : 0 < q₂ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hq₂ _
  have hC₀_pos : 0 < C₀ := by positivity
  have h24_eq : (2 : ℝ) ^ ((4 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + (1 : ℝ) / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h3_ne : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hev : (fun x : ℝ ↦ azdDensity q₁ q₂ x /
        ((√3 / (2 * Real.pi)) * q₂ ^ ((1 : ℝ) / 3) * x ^ (-((2 : ℝ) / 3)))) =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ (Real.signedCbrt (azdRadicandPlus q₁ q₂ x) -
        Real.signedCbrt (azdRadicandMinus q₁ q₂ x)) / C₀ := by
    filter_upwards [Ioo_mem_nhdsGT hc_pos] with x hx
    have hx_pos : 0 < x := hx.1
    have hxp_ne : x ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    rw [azdDensity_def, ite_eq_left hx, Real.rpow_neg hx_pos.le, h24_eq]
    dsimp only [C₀]
    field_simp [hpi_ne, h3_ne, h21_pos.ne', hq2_pos.ne', hxp_ne]
    rw [hsq3]
  have hQ0 : azdQuad q₁ q₂ 0 = 27 * q₂ ^ 2 := by rw [azdQuad_def]; ring
  have hsqrt0 : √(azdQuad q₁ q₂ 0) = 3 * √3 * q₂ := by
    rw [hQ0, show 27 * q₂ ^ 2 = (3 * q₂) ^ 2 * 3 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith)]
    ring
  have hp0 : azdRadicandPlus q₁ q₂ 0 = 0 := by
    rw [azdRadicandPlus_def, hsqrt0,
      show 3 * √3 * (3 * √3 * q₂) = 9 * √3 ^ 2 * q₂ by ring, hsq3]
    ring
  have hm0 : azdRadicandMinus q₁ q₂ 0 = -54 * q₂ := by
    rw [azdRadicandMinus_def, hsqrt0,
      show 3 * √3 * (3 * √3 * q₂) = 9 * √3 ^ 2 * q₂ by ring, hsq3]
    ring
  have hcbrt_m0 : Real.signedCbrt (azdRadicandMinus q₁ q₂ 0) = -C₀ := by
    rw [hm0, show (-54 : ℝ) * q₂ = ((-3 : ℝ) ^ 3 * 2) * q₂ by ring, Real.signedCbrt_mul,
      Real.signedCbrt_mul, Real.signedCbrt_cube, Real.signedCbrt_of_nonneg (by norm_num),
      Real.signedCbrt_of_nonneg hq₂.le]
    dsimp only [C₀]; ring
  have hcbrt_p0 : Real.signedCbrt (azdRadicandPlus q₁ q₂ 0) = 0 := by rw [hp0]; simp
  have hcont : Continuous fun x : ℝ ↦
      (Real.signedCbrt (azdRadicandPlus q₁ q₂ x) -
        Real.signedCbrt (azdRadicandMinus q₁ q₂ x)) / C₀ :=
    ((Real.continuous_signedCbrt.comp (continuous_azdRadicandPlus q₁ q₂)).sub
      (Real.continuous_signedCbrt.comp (continuous_azdRadicandMinus q₁ q₂))).div_const C₀
  have ht0 : Tendsto (fun x : ℝ ↦
      (Real.signedCbrt (azdRadicandPlus q₁ q₂ x) -
        Real.signedCbrt (azdRadicandMinus q₁ q₂ x)) / C₀) (𝓝[>] 0) (𝓝 1) := by
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hval : (Real.signedCbrt (azdRadicandPlus q₁ q₂ 0) -
        Real.signedCbrt (azdRadicandMinus q₁ q₂ 0)) / C₀ = 1 := by
      rw [hcbrt_p0, hcbrt_m0, zero_sub, neg_neg, div_self hC₀_pos.ne']
    rwa [hval] at ht
  exact ht0.congr' hev.symm

/-- Asymptotic-equivalence form of the left-endpoint asymptotic (line 751):
`azdDensity q₁ q₂ ~[𝓝[>] 0] (fun x ↦ (√3 / (2 * π)) * q₂ ^ (1 / 3) * x ^ (-(2 / 3)))`. -/
theorem azdDensity_isEquivalent_left_endpoint {q₁ q₂ : ℝ} (hq₂ : 0 < q₂) (hq : q₁ + q₂ = 1) :
    azdDensity q₁ q₂ ~[𝓝[>] 0]
      fun x : ℝ ↦ (√3 / (2 * Real.pi)) * q₂ ^ ((1 : ℝ) / 3) * x ^ (-((2 : ℝ) / 3)) := by
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
    (tendsto_azdDensity_div_left_endpoint hq₂ hq)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have h1 : 0 < √(3 : ℝ) / (2 * Real.pi) :=
    div_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity)
  have h2 : 0 < q₂ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hq₂ _
  have h3 : 0 < x ^ (-((2 : ℝ) / 3)) := Real.rpow_pos_of_pos hx _
  positivity

/-- **Right-endpoint asymptotic (line 752)**: for `0 ≤ q₂` and `q₁ + q₂ = 1`,
`azdDensity q₁ q₂ =O[𝓝[<] (azdUpperEndpoint q₁ q₂)]`
`(fun x ↦ (azdUpperEndpoint q₁ q₂ - x) ^ (1 / 2))`. -/
theorem azdDensity_isBigO_right_endpoint {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1) :
    azdDensity q₁ q₂ =O[𝓝[<] (azdUpperEndpoint q₁ q₂)]
      fun x : ℝ ↦ (azdUpperEndpoint q₁ q₂ - x) ^ ((1 : ℝ) / 2) := by
  set c : ℝ := azdUpperEndpoint q₁ q₂
  have hc_pos : 0 < c := azdUpperEndpoint_pos hq₂ hq
  have hQc : azdQuad q₁ q₂ c = 0 := by rw [azdQuad_eq_factor hq (by linarith) c]; simp [c]
  set mc : ℝ := 2 * c ^ 2 - 9 * q₁ * c - 27 * q₂
  have hmc_ne : mc ≠ 0 := by
    intro hmc0
    have hmul := azdRadicandPlus_mul_minus hq (by rw [hQc])
    have hpc : azdRadicandPlus q₁ q₂ c = mc := by rw [azdRadicandPlus_def, hQc]; simp [mc]
    have hmc' : azdRadicandMinus q₁ q₂ c = mc := by rw [azdRadicandMinus_def, hQc]; simp [mc]
    rw [hpc, hmc', hmc0, mul_zero] at hmul
    have hc3 : c = 3 * q₁ := sub_eq_zero.mp
      (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul.symm).resolve_left (by linarith)))
    have hq₁ : q₁ = 1 - q₂ := by linarith
    have hmc_eq : mc = -9 * (q₂ ^ 2 + q₂ + 1) := by dsimp only [mc]; rw [hc3, hq₁]; ring
    have hpos : 0 < q₂ ^ 2 + q₂ + 1 := by nlinarith [sq_nonneg (q₂ + 1 / 2)]
    linarith [hmc_eq ▸ hmc0]
  let D : ℝ → ℝ := fun x ↦
    Real.signedCbrt (azdRadicandPlus q₁ q₂ x) ^ 2 +
      Real.signedCbrt (azdRadicandMinus q₁ q₂ x) ^ 2 +
      Real.signedCbrt (4 * x) * (x - 3 * q₁)
  have hD_cont : Continuous D := by
    dsimp only [D]
    exact (((Real.continuous_signedCbrt.comp (continuous_azdRadicandPlus q₁ q₂)).pow 2).add
      ((Real.continuous_signedCbrt.comp (continuous_azdRadicandMinus q₁ q₂)).pow 2)).add
      ((Real.continuous_signedCbrt.comp (continuous_const.mul continuous_id)).mul
        (continuous_id.sub continuous_const))
  have hDc_pos : 0 < D c := by
    have hpc : azdRadicandPlus q₁ q₂ c = mc := by rw [azdRadicandPlus_def, hQc]; simp [mc]
    have hmc' : azdRadicandMinus q₁ q₂ c = mc := by rw [azdRadicandMinus_def, hQc]; simp [mc]
    have hprod : Real.signedCbrt (4 * c) * (c - 3 * q₁) = Real.signedCbrt mc ^ 2 := by
      have hmul := azdRadicandPlus_mul_minus hq (by rw [hQc])
      rw [hpc, hmc'] at hmul
      calc Real.signedCbrt (4 * c) * (c - 3 * q₁)
          = Real.signedCbrt (4 * c) * Real.signedCbrt ((c - 3 * q₁) ^ 3) := by
              rw [Real.signedCbrt_cube]
        _ = Real.signedCbrt (4 * c * (c - 3 * q₁) ^ 3) := (Real.signedCbrt_mul _ _).symm
        _ = Real.signedCbrt (mc * mc) := by rw [hmul]
        _ = Real.signedCbrt mc ^ 2 := by rw [Real.signedCbrt_mul, sq]
    have hsc_ne : Real.signedCbrt mc ≠ 0 := fun h ↦ hmc_ne (by
      have h3 := congrArg (· ^ 3) h
      rwa [Real.signedCbrt_pow_three, zero_pow (by norm_num)] at h3)
    have hDc : D c = 3 * Real.signedCbrt mc ^ 2 := by
      dsimp only [D]; rw [hpc, hmc', hprod]; ring
    rw [hDc]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hsc_ne)
  have hden_cont : ContinuousAt (fun x : ℝ ↦ x ^ ((2 : ℝ) / 3) * D x) c :=
    (Real.continuousAt_rpow_const c _ (Or.inl hc_pos.ne')).mul hD_cont.continuousAt
  set m₀ : ℝ := c ^ ((2 : ℝ) / 3) * D c / 2
  have hm₀_pos : 0 < m₀ := div_pos (mul_pos (Real.rpow_pos_of_pos hc_pos _) hDc_pos) (by norm_num)
  have hm₀_lt : m₀ < c ^ ((2 : ℝ) / 3) * D c := by
    dsimp only [m₀] at hm₀_pos ⊢; linarith
  have hden_ev : ∀ᶠ x : ℝ in 𝓝[<] c, m₀ ≤ x ^ ((2 : ℝ) / 3) * D x := by
    have ht := hden_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c))
    exact ht.eventually (le_mem_nhds hm₀_lt)
  set K : ℝ := (3 / ((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.pi)) *
    ((1 + q₂) * √(c - azdLowerRoot q₁ q₂)) / m₀
  have hK_nn : 0 ≤ K := by
    have h21 : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
    positivity
  refine IsBigO.of_bound K ?_
  filter_upwards [Ioo_mem_nhdsLT hc_pos, hden_ev] with x hx hmx
  have hQ_le : azdQuad q₁ q₂ x ≤ (1 + q₂) ^ 2 * (c - azdLowerRoot q₁ q₂) * (c - x) := by
    rw [azdQuad_eq_factor hq (by linarith) x]
    have hlow : azdLowerRoot q₁ q₂ ≤ 0 := azdLowerRoot_le_zero hq₂ hq
    have h1 : 0 ≤ (1 + q₂) ^ 2 := sq_nonneg _
    have h2 : x - azdLowerRoot q₁ q₂ ≤ c - azdLowerRoot q₁ q₂ := by linarith [hx.2]
    have h3 : 0 ≤ c - x := by linarith [hx.2]
    gcongr
  have hsqrt_le : √(azdQuad q₁ q₂ x) ≤ (1 + q₂) * √(c - azdLowerRoot q₁ q₂) *
      (c - x) ^ ((1 : ℝ) / 2) := by
    have hlow : azdLowerRoot q₁ q₂ ≤ 0 := azdLowerRoot_le_zero hq₂ hq
    have hcx_nn : 0 ≤ c - x := by linarith [hx.2]
    have hcl_nn : 0 ≤ c - azdLowerRoot q₁ q₂ := by linarith
    calc √(azdQuad q₁ q₂ x)
        ≤ √((1 + q₂) ^ 2 * (c - azdLowerRoot q₁ q₂) * (c - x)) := Real.sqrt_le_sqrt hQ_le
      _ = √((1 + q₂) ^ 2 * (c - azdLowerRoot q₁ q₂)) * √(c - x) :=
          Real.sqrt_mul (mul_nonneg (sq_nonneg _) hcl_nn) _
      _ = (√((1 + q₂) ^ 2) * √(c - azdLowerRoot q₁ q₂)) * (c - x) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_eq_rpow (c - x)]
      _ = (1 + q₂) * √(c - azdLowerRoot q₁ q₂) * (c - x) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_sq (by linarith)]
  have hdens_nn : 0 ≤ azdDensity q₁ q₂ x := azdDensity_nonneg hq₂ hq x
  have hpow_nn : 0 ≤ (c - x) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by linarith [hx.2]) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdens_nn, abs_of_nonneg hpow_nn,
    azdDensity_eq_rationalized hq₂ hq hx]
  change 3 / ((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.pi) * (√(azdQuad q₁ q₂ x) /
      (x ^ ((2 : ℝ) / 3) * D x)) ≤ K * (c - x) ^ ((1 : ℝ) / 2)
  have h21_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hconst_nn : 0 ≤ 3 / ((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.pi) := by positivity
  calc 3 / ((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.pi) * (√(azdQuad q₁ q₂ x) /
        (x ^ ((2 : ℝ) / 3) * D x))
      ≤ 3 / ((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.pi) *
          (((1 + q₂) * √(c - azdLowerRoot q₁ q₂) * (c - x) ^ ((1 : ℝ) / 2)) / m₀) := by
        gcongr
    _ = K * (c - x) ^ ((1 : ℝ) / 2) := by dsimp only [K]; ring

end EndpointAsymptotics

/-! ### 2. Vieta First Moment of `P_{n₁, n₂}` and `azdMeasure` -/

section VietaFirstMoment

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma ascPochhammer_eval_add_nat (r : ℝ) (a b : ℕ) :
    (ascPochhammer ℝ (a + b)).eval r =
      (ascPochhammer ℝ a).eval r * (ascPochhammer ℝ b).eval (r + (a : ℝ)) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma ascPochhammer_eval_shift_ratio (a : ℝ) (m : ℕ) :
    (ascPochhammer ℝ m).eval a * (a + (m : ℝ)) = a * (ascPochhammer ℝ m).eval (a + 1) := by
  rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp,
    eval_add, eval_X, eval_one]

/-- **Exact Vieta sum of zeros of `P_{n₁, n₂}`**: for `-1 < α`, `-1 < α + ν`, and `1 ≤ n₁ + n₂`,
`∑ j, typeIIZero α ν n₁ n₂ j = N * (N + α) * (N + α + ν) / (n₁ + 2 n₂ + α + ν)`. -/
theorem sum_typeIIZero_eq {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n₁ n₂ : ℕ} (hN : 1 ≤ n₁ + n₂) :
    ∑ j : Fin (n₁ + n₂), typeIIZero α ν n₁ n₂ j =
      ((n₁ + n₂ : ℕ) : ℝ) * (((n₁ + n₂ : ℕ) : ℝ) + α) * (((n₁ + n₂ : ℕ) : ℝ) + α + ν) /
        (((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν) := by
  set N : ℕ := n₁ + n₂
  have hdeg : (typeIIMonicPoly α ν n₁ n₂).natDegree = N := natDegree_typeIIMonicPoly hαν n₁ n₂
  have hnext : (typeIIMonicPoly α ν n₁ n₂).nextCoeff = -(typeIIMonicPoly α ν n₁ n₂).roots.sum :=
    (splits_typeIIMonicPoly hα hαν n₁ n₂).nextCoeff_eq_neg_sum_roots_of_monic
      (typeIIMonicPoly_monic hαν n₁ n₂)
  have htofin : (typeIIMonicPoly α ν n₁ n₂).roots.toFinset =
      Finset.univ.image (typeIIZero α ν n₁ n₂) := by
    ext x
    rw [Multiset.mem_toFinset, mem_roots_typeIIMonicPoly_iff_exists_typeIIZero hα hαν n₁ n₂,
      Finset.mem_image]
    simp
  have hroots_eq : (typeIIMonicPoly α ν n₁ n₂).roots =
      (Finset.univ.image (typeIIZero α ν n₁ n₂)).val := by
    rw [← htofin, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots_typeIIMonicPoly hα hαν n₁ n₂)]
  have hsum_eq : (typeIIMonicPoly α ν n₁ n₂).roots.sum =
      ∑ j : Fin N, typeIIZero α ν n₁ n₂ j := by
    rw [hroots_eq, ← Multiset.map_id (Finset.univ.image (typeIIZero α ν n₁ n₂)).val]
    exact Finset.sum_image (f := id)
      fun a _ b _ hab ↦ (strictMono_typeIIZero hα hαν n₁ n₂).injective hab
  have hcoeff_eq : -(typeIIMonicPoly α ν n₁ n₂).nextCoeff =
      ((N : ℝ) * ((N : ℝ) + α) * ((N : ℝ) + α + ν)) /
        (((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν) := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hdeg, coeff_typeIIMonicPoly,
      ite_eq_left (Nat.sub_le N 1)]
    have hsub1 : N - (N - 1) = 1 := by omega
    have hpow : (-1 : ℝ) ^ (N + (N - 1)) = -1 := by
      have hodd : N + (N - 1) = 2 * (N - 1) + 1 := by omega
      rw [hodd, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have hfacN : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
      have heq : N = (N - 1) + 1 := by omega
      conv_lhs => rw [heq, Nat.factorial_succ, Nat.cast_mul, ← heq]
    have hshift : ((N - 1 : ℕ) : ℝ) + α + ν + 1 = (N : ℝ) + α + ν := by
      rw [Nat.cast_sub hN, Nat.cast_one]; ring
    have hsplit : (ascPochhammer ℝ (n₁ + 2 * n₂)).eval (α + ν + 1) =
        (ascPochhammer ℝ N).eval (α + ν + 1) *
          (ascPochhammer ℝ n₂).eval ((N : ℝ) + α + ν + 1) := by
      rw [show n₁ + 2 * n₂ = N + n₂ by omega, ascPochhammer_eval_add_nat]
      congr 2; ring
    have hratio := ascPochhammer_eval_shift_ratio ((N : ℝ) + α + ν) n₂
    have hsum_cast : (N : ℝ) + α + ν + (n₂ : ℝ) = ((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν := by
      dsimp only [N]; push_cast; ring
    rw [hsum_cast] at hratio
    have h1 : (ascPochhammer ℝ N).eval (α + ν + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith) N).ne'
    have h2 : (ascPochhammer ℝ n₂).eval ((N : ℝ) + α + ν + 1) ≠ 0 :=
      (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N]) n₂).ne'
    have h3 : (((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν) ≠ 0 := by
      have : (1 : ℝ) ≤ ((n₁ + 2 * n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₁ + 2 * n₂)
      linarith
    have hnf : ((N - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - 1).factorial_ne_zero
    have hE_num : (ascPochhammer ℝ n₂).eval (((n₁ + n₂ : ℕ) : ℝ) + α + ν) =
        (((n₁ + n₂ : ℕ) : ℝ) + α + ν) *
          (ascPochhammer ℝ n₂).eval (((n₁ + n₂ : ℕ) : ℝ) + α + ν + 1) /
          (((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν) := by
      rw [eq_div_iff h3]
      simpa [N] using hratio
    dsimp only [N] at hfacN hshift hsplit h1 h2 hnf ⊢
    rw [hsub1, Ring.choose_one_right, hpow, hfacN, hshift, hsplit, hE_num]
    field_simp [h1, h2, h3, hnf]
    ring
  linarith [hnext, hsum_eq, hcoeff_eq]

private lemma integral_finset_sum_dirac_real {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (f : ℝ → ℝ) : ∫ y, f y ∂(∑ j ∈ s, Measure.dirac (x j)) = ∑ j ∈ s, f (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf1 : Integrable f (Measure.dirac (x a)) := integrable_dirac eNorm_lt_top
    have hf2 : Integrable f (∑ j ∈ s, Measure.dirac (x j)) := by
      clear ih ha
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact (integrable_dirac eNorm_lt_top).add_measure iht
    rw [Finset.sum_insert ha, integral_add_measure hf1 hf2, integral_dirac, ih,
      Finset.sum_insert ha]

/-- **First moment of `typeIIEmpiricalMeasure α ν n₁ n₂`**: for `-1 < α`, `-1 < α + ν`, and
`1 ≤ n₁ + n₂`,
`∫ x, x ∂typeIIEmpiricalMeasure α ν n₁ n₂ = (N + α) * (N + α + ν) / (N * (n₁ + 2 n₂ + α + ν))`. -/
theorem integral_id_typeIIEmpiricalMeasure {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n₁ n₂ : ℕ} (hN : 1 ≤ n₁ + n₂) :
    ∫ x : ℝ, x ∂typeIIEmpiricalMeasure α ν n₁ n₂ =
      (((n₁ + n₂ : ℕ) : ℝ) + α) * (((n₁ + n₂ : ℕ) : ℝ) + α + ν) /
        (((n₁ + n₂ : ℕ) : ℝ) * (((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν)) := by
  rw [typeIIEmpiricalMeasure_def, ite_eq_left_iff.mpr (fun h ↦ absurd hN h), integral_smul_measure,
    integral_finset_sum_dirac_real, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  simp_rw [scaledTypeIIZero_def, ← Finset.sum_div]
  rw [sum_typeIIZero_eq hα hαν hN]
  have hNpos : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast hN
  have hDpos : 0 < ((n₁ + 2 * n₂ : ℕ) : ℝ) + α + ν := by
    have : (1 : ℝ) ≤ ((n₁ + 2 * n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₁ + 2 * n₂)
    linarith
  field_simp [hNpos.ne', hDpos.ne']

/-- Convergence of the first moment of `typeIIEmpiricalMeasure` to `1 / (1 + q₂)`. -/
theorem tendsto_integral_id_typeIIEmpiricalMeasure {α ν q₂ : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (hq₂ : 0 ≤ q₂) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₂_lim : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₂)) :
    Tendsto (fun k ↦ ∫ x : ℝ, x ∂typeIIEmpiricalMeasure α ν (nSeq k).1 (nSeq k).2)
      atTop (𝓝 (1 / (1 + q₂))) := by
  have hN_cast : Tendsto (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hαN : Tendsto (fun k ↦ α / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_cast
  have hανN : Tendsto (fun k ↦ (α + ν) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_cast
  have hnum : Tendsto (fun k ↦ (1 + α / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) *
      (1 + (α + ν) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))) atTop (𝓝 ((1 + 0) * (1 + 0))) :=
    (tendsto_const_nhds.add hαN).mul (tendsto_const_nhds.add hανN)
  have hden : Tendsto (fun k ↦ 1 + ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
      (α + ν) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop (𝓝 (1 + q₂ + 0)) :=
    (tendsto_const_nhds.add hq₂_lim).add hανN
  have hquot : Tendsto (fun k ↦
      ((1 + α / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) *
        (1 + (α + ν) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))) /
      (1 + ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
        (α + ν) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)))
      atTop (𝓝 (1 / (1 + q₂))) := by
    have hdiv : Tendsto (fun k ↦
        ((1 + α / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) *
          (1 + (α + ν) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))) /
        (1 + ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) +
          (α + ν) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)))
        atTop (𝓝 (((1 + 0) * (1 + 0)) / (1 + q₂ + 0))) :=
      hnum.div hden (by linarith)
    simpa using hdiv
  refine hquot.congr' ?_
  filter_upwards [hN (eventually_ge_atTop 1)] with k hNk
  have hNk' : 1 ≤ (nSeq k).1 + (nSeq k).2 := Set.mem_Ici.mp hNk
  rw [integral_id_typeIIEmpiricalMeasure hα hαν hNk']
  set N : ℝ := (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast hNk'
  have hsum : ((nSeq k).1 + 2 * (nSeq k).2 : ℕ) = ((nSeq k).1 + (nSeq k).2) + (nSeq k).2 := by
    omega
  have hsumR : (((nSeq k).1 + 2 * (nSeq k).2 : ℕ) : ℝ) = N + ((nSeq k).2 : ℝ) := by
    rw [hsum]; dsimp only [N]; push_cast; ring
  have hDpos : 0 < (((nSeq k).1 + 2 * (nSeq k).2 : ℕ) : ℝ) + α + ν := by
    have : (1 : ℝ) ≤ (((nSeq k).1 + 2 * (nSeq k).2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ (nSeq k).1 + 2 * (nSeq k).2)
    linarith
  have hden2 : 1 + ((nSeq k).2 : ℝ) / N + (α + ν) / N ≠ 0 := by
    have : 1 + ((nSeq k).2 : ℝ) / N + (α + ν) / N =
        ((((nSeq k).1 + 2 * (nSeq k).2 : ℕ) : ℝ) + α + ν) / N := by
      rw [hsumR]; field_simp [hNpos.ne']; ring
    rw [this]; exact div_ne_zero hDpos.ne' hNpos.ne'
  rw [hsumR]
  field_simp [hNpos.ne', hden2]
  ring

/-- Any function `f : ℝ → ℝ` agreeing with `id` on `(0, c_{q₁, q₂})` has the same
integral against `azdMeasure q₁ q₂` as `id`. -/
theorem integral_eq_integral_azdMeasure_of_eqOn {q₁ q₂ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂), f x = x) :
    ∫ x : ℝ, f x ∂azdMeasure q₁ q₂ = ∫ x : ℝ, x ∂azdMeasure q₁ q₂ := by
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : ℝ | ¬f x = x} ⊆ (Set.Ioo 0 (azdUpperEndpoint q₁ q₂))ᶜ :=
    fun x hx hmem ↦ hx (hf x hmem)
  refine measure_mono_null hsub ?_
  rw [azdMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  have h0 : ∫⁻ x in (Set.Ioo 0 (azdUpperEndpoint q₁ q₂))ᶜ,
        ENNReal.ofReal (azdDensity q₁ q₂ x) =
      ∫⁻ _ in (Set.Ioo 0 (azdUpperEndpoint q₁ q₂))ᶜ, (0 : ℝ≥0∞) :=
    setLIntegral_congr_fun measurableSet_Ioo.compl fun x hx ↦ by
      rw [azdDensity_eq_zero_of_notMem hx, ENNReal.ofReal_zero]
  rw [h0]; simp

/-- **First moment of `azdMeasure q₁ q₂`**: for `0 ≤ q₂ ≤ 1 / 2` and `q₁ + q₂ = 1`,
`∫ x, x ∂azdMeasure q₁ q₂ = 1 / (1 + q₂)`. -/
theorem integral_id_azdMeasure {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂le : q₂ ≤ 1 / 2)
    (hq : q₁ + q₂ = 1) :
    ∫ x : ℝ, x ∂azdMeasure q₁ q₂ = 1 / (1 + q₂) := by
  let m : ℕ → ℕ := fun k ↦ ⌊q₂ * ((k + 2 : ℕ) : ℝ)⌋₊
  let nSeq : ℕ → ℕ × ℕ := fun k ↦ ((k + 2) - m k, m k)
  have hm_le : ∀ k : ℕ, m k ≤ (k + 2) / 2 := fun k ↦ by
    have h1 : (m k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) / 2 :=
      (Nat.floor_le (mul_nonneg hq₂ (Nat.cast_nonneg _))).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 2)])
    rw [Nat.cast_add, Nat.cast_ofNat] at h1
    have h2 : 2 * m k ≤ k + 2 := by
      exact_mod_cast (by push_cast; linarith : ((2 * m k : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
    omega
  have hsum : ∀ k : ℕ, (nSeq k).1 + (nSeq k).2 = k + 2 := fun k ↦ by
    have := hm_le k; dsimp only [nSeq]; omega
  have hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop := by
    simp_rw [hsum]; exact Filter.tendsto_add_atTop_nat 2
  have hq₂_lim : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₂) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (Filter.tendsto_add_atTop_nat 2))
    have hinv : Tendsto (fun k : ℕ ↦ q₂ - 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 q₂) := by
      simpa using (tendsto_const_nhds (x := q₂)).sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinv tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [hsum]
      have hkpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hfl := Nat.lt_floor_add_one (q₂ * ((k + 2 : ℕ) : ℝ))
      rw [le_div_iff₀ hkpos, sub_mul, one_div_mul_cancel hkpos.ne']
      exact (by linarith : q₂ * ((k + 2 : ℕ) : ℝ) - 1 < ((nSeq k).2 : ℝ)).le
    · rw [hsum]
      have hkpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hkpos]; exact Nat.floor_le (mul_nonneg hq₂ hkpos.le)
  have hq₁_lim : Tendsto (fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₁) := by
    have hq₁_eq : q₁ = 1 - q₂ := by linarith
    have hsub : ∀ k : ℕ, ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) =
        1 - ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := fun k ↦ by
      have hpos : (0 : ℝ) < (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by rw [hsum]; positivity
      have hn1 : ((nSeq k).1 : ℝ) + ((nSeq k).2 : ℝ) = (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by
        push_cast; rfl
      field_simp [hpos.ne']; linarith
    simp_rw [hsub, hq₁_eq]; exact tendsto_const_nhds.sub hq₂_lim
  have hμ := tendsto_typeIIEmpiricalProbMeasure (α := 0) (ν := 0) (by norm_num) (by norm_num)
    hq₂ hq₂le hq nSeq hN hq₁_lim hq₂_lim
    (Eventually.of_forall fun k ↦ by have := hm_le k; dsimp only [nSeq]; omega)
  let φ : ℝ →ᵇ ℝ :=
    ⟨⟨fun x ↦ max 0 (min x 6), by fun_prop⟩, 6, fun x y ↦ by
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [le_max_left (0 : ℝ) (min x 6),
        max_le (by norm_num : (0 : ℝ) ≤ 6) (min_le_right x 6),
        le_max_left (0 : ℝ) (min y 6),
        max_le (by norm_num : (0 : ℝ) ≤ 6) (min_le_right y 6)]⟩
  have hφ_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) φ
  have hφ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 6, φ x = x := fun x hx ↦ by
    change max 0 (min x 6) = x
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hμ_int_eq : ∀ k : ℕ,
      ∫ x : ℝ, φ x ∂(typeIIEmpiricalProbMeasure 0 0 (nSeq k).1 (nSeq k).2 : Measure ℝ) =
        ∫ x : ℝ, x ∂typeIIEmpiricalMeasure 0 0 (nSeq k).1 (nSeq k).2 := fun k ↦ by
    rw [coe_typeIIEmpiricalProbMeasure]
    refine integral_congr_ae ?_
    have hms : MeasurableSet {x : ℝ | ¬φ x = x} :=
      (isClosed_eq φ.continuous continuous_id).isOpen_compl.measurableSet
    rw [Filter.EventuallyEq, ae_iff, typeIIEmpiricalMeasure_def]
    split_ifs with hk1
    · rw [smul_apply, smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ hms, tsum_fintype]
      have h0 : ∑ j : Fin ((nSeq k).1 + (nSeq k).2),
          Measure.dirac (scaledTypeIIZero 0 0 (nSeq k).1 (nSeq k).2 j) {x | ¬φ x = x} = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Measure.dirac_apply' _ hms]
          have hj := scaledTypeIIZero_mem_Icc_uniform (α := 0) (ν := 0) (by norm_num) (by norm_num)
            (by rw [hsum]; omega) j
          norm_num at hj
          have hjn : scaledTypeIIZero 0 0 (nSeq k).1 (nSeq k).2 j ∉ {x : ℝ | ¬φ x = x} :=
            not_not.mpr (hφ_eq _ hj)
          rw [Set.indicator_of_notMem hjn]
      rw [h0, mul_zero]
    · exact absurd (by rw [hsum]; omega) hk1
  have hazd_int_eq :
      ∫ x : ℝ, φ x ∂(azdProbMeasure hq₂ hq₂le hq : Measure ℝ) =
        ∫ x : ℝ, x ∂azdMeasure q₁ q₂ := by
    rw [coe_azdProbMeasure]
    exact integral_eq_integral_azdMeasure_of_eqOn fun x hx ↦
      hφ_eq x ⟨hx.1.le, hx.2.le.trans ((azdUpperEndpoint_le_four hq₂ hq).trans (by norm_num))⟩
  have h1 := hφ_lim.congr fun k ↦ hμ_int_eq k
  rw [hazd_int_eq] at h1
  exact tendsto_nhds_unique h1
    (tendsto_integral_id_typeIIEmpiricalMeasure (α := 0) (ν := 0) (by norm_num) (by norm_num)
      hq₂ nSeq hN hq₂_lim)

end VietaFirstMoment

end Papers.arxiv_2211_04858

end
