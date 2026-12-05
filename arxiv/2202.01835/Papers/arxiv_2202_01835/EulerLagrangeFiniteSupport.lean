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

public import Papers.arxiv_2202_01835.EulerLagrangeMaximal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite Maximal Support Radius for Polytropic Euler--Lagrange Solutions

This module proves that for `\sigma \in (0, 3/2)` and `0 < \eta \le \mathrm{etaThreshold}(\alpha,
\sigma)`, the maximal positive sub-horizon existence radius `R_\ast` of `maximalDensity` is finite,
following the cubic change-of-variables argument `s = r^3` of Håkan Andréasson and Markus Kunze,
*Static solutions to the spherically symmetric Einstein-Vlasov system: a particle-number-Casimir
approach* (arXiv:2202.01835). All results are proved under standard Lean axioms.

## Main declarations

- **Decay constant**: `constC11`, `constC11_def`, `constC11_pos`.
- **Finiteness and maximal radius**: `bddAbove_isAdmissibleRadius`, `maximalRadius`,
  `maximalRadius_def`, `maximalRadius_pos`, `isAdmissibleRadius_of_mem_Ioo`,
  `not_isAdmissibleRadius_maximalRadius`, `maximalDensity_eq_zero_of_ge`.

## Source correspondence

- Section 4 (--, lines 981--1138): `constC11`,
  `bddAbove_isAdmissibleRadius`, `maximalRadius`, `maximalRadius_pos`,
  `isAdmissibleRadius_of_mem_Ioo`, `not_isAdmissibleRadius_maximalRadius`,
  `maximalDensity_eq_zero_of_ge`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

section FiniteSupportProof

/-- Constant `c_{11}(\sigma) = c_1(\sigma) \frac{3 + 2\sigma}{4 \kappa}` appearing in the
differential-inequality decay estimate for `\alpha + \hat{\zeta}(s)`. -/
noncomputable def constC11 (σ : ℝ) : ℝ :=
  constC1 σ * ((3 + 2 * σ) / (4 * casimirKappa σ))

theorem constC11_def (σ : ℝ) :
    constC11 σ = constC1 σ * ((3 + 2 * σ) / (4 * casimirKappa σ)) := (rfl)

theorem constC11_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC11 σ := by
  rw [constC11_def]
  have hc1 := constC1_pos hσ
  have hk : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have h32 : 0 < 3 + 2 * σ := by linarith
  exact mul_pos hc1 (div_pos h32 (mul_pos (by norm_num) hk))

private lemma cbrt_two_inv_sub_three_inv :
    (1 / 10 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) - (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have h2 : (7937 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have hpow : (7937 / 10000 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  have h3 : (3 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (6937 / 10000 : ℝ) := by
    have hpow : ((3 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) ≤ (6937 / 10000 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  linarith

private lemma two_rpow_two_thirds_sub_one : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - 1 := by
  have h2 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 / 3 : ℝ) := by
    have hpow : (3 / 2 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  linarith

private lemma massFunction_ge_cubic_of_antitone {ρ : ℝ → ℝ} {R r : ℝ}
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hanti : AntitoneOn ρ (Set.Icc 0 R))
    (hr : r ∈ Set.Icc 0 R) :
    (4 * Real.pi / 3) * r ^ 3 * ρ r ≤ massFunction ρ r := by
  have hi1 : IntervalIntegrable (fun τ : ℝ ↦ τ ^ 2 * ρ r) volume 0 r :=
    ((continuous_pow 2).mul continuous_const).intervalIntegrable 0 r
  have hi2 : IntervalIntegrable (fun τ : ℝ ↦ τ ^ 2 * ρ τ) volume 0 r :=
    (((continuousOn_pow 2).mul hρ).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
  have hmono : ∫ τ in (0 : ℝ)..r, τ ^ 2 * ρ r ≤ ∫ τ in (0 : ℝ)..r, τ ^ 2 * ρ τ :=
    intervalIntegral.integral_mono_on hr.1 hi1 hi2 fun τ hτ ↦
      mul_le_mul_of_nonneg_left (hanti ⟨hτ.1, hτ.2.trans hr.2⟩ hr hτ.2) (sq_nonneg τ)
  have heval : ∫ τ in (0 : ℝ)..r, τ ^ 2 * ρ r = (r ^ 3 / 3) * ρ r := by
    rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num
  rw [massFunction_def]
  have hmul := mul_le_mul_of_nonneg_left (heval.symm.trans_le hmono)
    (by positivity : 0 ≤ 4 * Real.pi)
  linarith

private lemma global_zetaHat_deriv_bounds {α σ η : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη_le : η ≤ etaThreshold α σ)
    (hcont : ∀ R > 0, ContinuousOn ρ (Set.Icc 0 R))
    (hbd : ∀ r ≥ 0, 0 < ρ r ∧ ρ r ≤ η)
    (hcomp : ∀ r ≥ 0, compactnessRatio (massFunction ρ) r < 1)
    (hsol : ∀ R > 0, IsFixedPointSol α σ η R ρ)
    {s : ℝ} (hs : 0 < s) :
    ∃ ζhat' : ℝ,
      HasDerivAt (fun τ : ℝ ↦ polytropicZeta α σ (ρ (τ ^ (1 / 3 : ℝ)))) ζhat' s ∧
      ζhat' ≤ (massFunction ρ (s ^ (1 / 3 : ℝ)) / (3 * s ^ (4 / 3 : ℝ))) *
        polytropicZeta α σ (ρ (s ^ (1 / 3 : ℝ))) ∧
      ζhat' ≤ -(1 / (3 * casimirKappa σ)) * (1 / s ^ (1 / 3 : ℝ)) *
        polytropicG α σ (-polytropicZeta α σ (ρ (s ^ (1 / 3 : ℝ)))) := by
  set r : ℝ := s ^ (1 / 3 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hs _
  have hr_mem : r ∈ Set.Ioo 0 (r + 1) := ⟨hr_pos, by linarith⟩
  have hζ_r := hasDerivAt_polytropicZeta_of_isFixedPointSol hα hσ (by linarith : 0 < r + 1)
    (hcont (r + 1) (by linarith)) (fun t ht ↦ (hbd t ht.1).1)
    (fun t ht ↦ hcomp t ht.1) (hsol (r + 1) (by linarith)) hr_mem
  have hd_cbrt : HasDerivAt (fun τ : ℝ ↦ τ ^ (1 / 3 : ℝ)) ((1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))) s :=
    ((hasDerivAt_id' s).rpow_const (p := (1 / 3 : ℝ)) (Or.inl hs.ne')).congr_deriv
      (by rw [show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by ring]; ring)
  have hd_comp : HasDerivAt (fun τ : ℝ ↦ polytropicZeta α σ (ρ (τ ^ (1 / 3 : ℝ))))
      (((massFunction ρ r / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicZeta α σ (ρ r) -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)))) *
        ((1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ)))) s :=
    HasDerivAt.comp (h₂ := fun x ↦ polytropicZeta α σ (ρ x)) (h := fun τ ↦ τ ^ (1 / 3 : ℝ))
      s hζ_r hd_cbrt
  have hr2 : r ^ 2 = s ^ (2 / 3 : ℝ) := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hr3 : r ^ 3 = s := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hs_43 : s ^ (4 / 3 : ℝ) = s * r := by
    dsimp only [r]; rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hs, Real.rpow_one]
  set m : ℝ := massFunction ρ r
  set ζ : ℝ := polytropicZeta α σ (ρ r)
  have hden_pos : 0 < r - 2 * m := by
    have hc := hcomp r hr_pos.le
    rw [compactnessRatio_eq_div, div_lt_one hr_pos] at hc
    exact sub_pos.2 hc
  have hm_nn : 0 ≤ m := by
    dsimp only [m]; rw [massFunction_def]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hr_pos.le fun t ht ↦
        mul_nonneg (sq_nonneg t) (hbd t ht.1).1.le)
  have hden_le : r - 2 * m ≤ r := by linarith
  have hinv_ge : r⁻¹ ≤ (r - 2 * m)⁻¹ := inv_anti₀ hden_pos hden_le
  have hcomp_inv : (1 - compactnessRatio (massFunction ρ) r)⁻¹ = r * (r - 2 * m)⁻¹ := by
    rw [compactnessRatio_eq_div]
    dsimp only [m]
    field_simp [hr_pos.ne', hden_pos.ne']
  have hρr_mem : ρ r ∈ Set.Icc 0 (etaThreshold α σ) :=
    ⟨(hbd r hr_pos.le).1.le, (hbd r hr_pos.le).2.trans hη_le⟩
  have hnegζ_mem := neg_polytropicZeta_mem_Icc hα hσ hρr_mem
  have hζ_neg : ζ < 0 := by
    dsimp only [ζ]
    linarith [hnegζ_mem.1, div_pos hα (Real.sqrt_pos.2 two_pos)]
  have hG_nn : 0 ≤ polytropicG α σ (-ζ) :=
    (isCutoffConvexProfile_polytropicG hα hσ).nonneg_of_pos (neg_pos.2 hζ_neg)
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hterm1 : (m / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ * ζ *
        ((1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))) =
      (m / (3 * s)) * (r - 2 * m)⁻¹ * ζ := by
    rw [hcomp_inv, Real.rpow_neg hs.le, ← hr2]
    field_simp [hr_pos.ne', hden_pos.ne', hs.ne']
    rw [← hr3]; ring
  have hterm2 : (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
        polytropicG α σ (-ζ)) * ((1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))) =
      (1 / (3 * casimirKappa σ)) * (r - 2 * m)⁻¹ * polytropicG α σ (-ζ) := by
    rw [hcomp_inv, Real.rpow_neg hs.le, ← hr2]
    field_simp [hk_pos.ne', hr_pos.ne', hden_pos.ne']
  have hderiv_eq :
      ((m / r ^ 2) * (1 - compactnessRatio (massFunction ρ) r)⁻¹ * ζ -
        (casimirKappa σ)⁻¹ * (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-ζ))) * ((1 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))) =
      (m / (3 * s)) * (r - 2 * m)⁻¹ * ζ -
        (1 / (3 * casimirKappa σ)) * (r - 2 * m)⁻¹ * polytropicG α σ (-ζ) := by
    rw [sub_mul, hterm1, hterm2]
  refine ⟨_, hd_comp.congr_deriv hderiv_eq, ?_, ?_⟩
  · have h1 : (m / (3 * s)) * (r - 2 * m)⁻¹ * ζ ≤ (m / (3 * s ^ (4 / 3 : ℝ))) * ζ := by
      have ha : (m / (3 * s)) * r⁻¹ ≤ (m / (3 * s)) * (r - 2 * m)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_ge (div_nonneg hm_nn (by positivity))
      have hb := mul_le_mul_of_nonpos_right ha hζ_neg.le
      refine hb.trans_eq ?_
      rw [hs_43]; field_simp [hs.ne', hr_pos.ne']
    have h2 : 0 ≤ (1 / (3 * casimirKappa σ)) * (r - 2 * m)⁻¹ * polytropicG α σ (-ζ) :=
      mul_nonneg (mul_nonneg (by positivity) (inv_pos.2 hden_pos).le) hG_nn
    linarith
  · have h1 : (m / (3 * s)) * (r - 2 * m)⁻¹ * ζ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (div_nonneg hm_nn (by positivity)) (inv_pos.2 hden_pos).le) hζ_neg.le
    have h2 : (1 / (3 * casimirKappa σ)) * (1 / r) * polytropicG α σ (-ζ) ≤
        (1 / (3 * casimirKappa σ)) * (r - 2 * m)⁻¹ * polytropicG α σ (-ζ) := by
      rw [show (1 / r : ℝ) = r⁻¹ from one_div r]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_ge (by positivity)) hG_nn
    linarith

private lemma global_decay_step_one {α σ η sStar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη_le : η ≤ etaThreshold α σ) (hsStar : 0 < sStar)
    (hcont : ∀ R > 0, ContinuousOn ρ (Set.Icc 0 R))
    (hbd : ∀ r ≥ 0, 0 < ρ r ∧ ρ r ≤ η)
    (hcomp : ∀ r ≥ 0, compactnessRatio (massFunction ρ) r < 1)
    (hsol : ∀ R > 0, IsFixedPointSol α σ η R ρ) :
    α + polytropicZeta α σ (ρ ((2 * sStar) ^ (1 / 3 : ℝ))) ≤
      (α + polytropicZeta α σ (ρ (sStar ^ (1 / 3 : ℝ)))) *
        (1 + (constC11 σ / 2) * α ^ (-3 / 2 : ℝ) *
          (α + polytropicZeta α σ (ρ (sStar ^ (1 / 3 : ℝ)))) ^ (3 / 2 + σ) *
          sStar ^ (2 / 3 : ℝ)) ^ (-(2 / (3 + 2 * σ))) := by
  let ζhat : ℝ → ℝ := fun τ ↦ polytropicZeta α σ (ρ (τ ^ (1 / 3 : ℝ)))
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hpos_αζ : ∀ τ > 0, 0 < α + ζhat τ := fun τ hτ ↦ by
    have hr_pos : 0 < τ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hτ _
    have hρ_mem : ρ (τ ^ (1 / 3 : ℝ)) ∈ Set.Icc 0 (etaThreshold α σ) :=
      ⟨(hbd _ hr_pos.le).1.le, (hbd _ hr_pos.le).2.trans hη_le⟩
    have hlo := (polytropicZeta_bounds hα hσ hρ_mem).1
    have hpos : 0 < constC5 σ * α ^ (3 / (3 + 2 * σ)) *
        ρ (τ ^ (1 / 3 : ℝ)) ^ (2 / (3 + 2 * σ)) :=
      mul_pos (mul_pos (constC5_pos hσ) (Real.rpow_pos_of_pos hα _))
        (Real.rpow_pos_of_pos (hbd _ hr_pos.le).1 _)
    exact lt_of_lt_of_le hpos hlo
  let Φ : ℝ → ℝ := fun τ ↦
    (α + ζhat τ) ^ (-(3 / 2 + σ)) - constC11 σ * α ^ (-3 / 2 : ℝ) * τ ^ (2 / 3 : ℝ)
  have hΦ_deriv : ∀ τ > 0, ∃ Φ' ≥ 0, HasDerivAt Φ Φ' τ := fun τ hτ ↦ by
    obtain ⟨ζhat', hd_ζ, _, hcons2⟩ :=
      global_zetaHat_deriv_bounds hα hσ hη_le hcont hbd hcomp hsol hτ
    have hαζ_pos : 0 < α + ζhat τ := hpos_αζ τ hτ
    have hd_pow : HasDerivAt (fun t ↦ (α + ζhat t) ^ (-(3 / 2 + σ)))
        ((-(3 / 2 + σ)) * (α + ζhat τ) ^ (-(3 / 2 + σ) - 1) * ζhat') τ :=
      ((hd_ζ.const_add α).rpow_const (p := -(3 / 2 + σ)) (Or.inl hαζ_pos.ne')).congr_deriv
        (by ring)
    have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 / 3 : ℝ))
        ((2 / 3 : ℝ) * τ ^ (-(1 / 3 : ℝ))) τ :=
      ((hasDerivAt_id' τ).rpow_const (p := (2 / 3 : ℝ)) (Or.inl hτ.ne')).congr_deriv
        (by rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by ring]; ring)
    have hd_Φ := hd_pow.sub (hd_rpow.const_mul (constC11 σ * α ^ (-3 / 2 : ℝ)))
    refine ⟨_, ?_, hd_Φ⟩
    have hρ_mem : ρ (τ ^ (1 / 3 : ℝ)) ∈ Set.Icc 0 (etaThreshold α σ) :=
      ⟨(hbd _ (Real.rpow_pos_of_pos hτ _).le).1.le,
        (hbd _ (Real.rpow_pos_of_pos hτ _).le).2.trans hη_le⟩
    have hG_lo := (polytropicG_bounds_c1_c2 hα hσ (neg_polytropicZeta_mem_Icc hα hσ hρ_mem)).1
    rw [sub_neg_eq_add] at hG_lo
    rw [show -(3 / 2 + σ) - 1 = -(5 / 2 + σ) by ring]
    have hfac_nn : 0 ≤ (3 / 2 + σ) * (α + ζhat τ) ^ (-(5 / 2 + σ)) := by positivity
    have h1 : (3 / 2 + σ) * (α + ζhat τ) ^ (-(5 / 2 + σ)) *
          ((1 / (3 * casimirKappa σ)) * (1 / τ ^ (1 / 3 : ℝ)) * polytropicG α σ (-ζhat τ)) ≤
        -(3 / 2 + σ) * (α + ζhat τ) ^ (-(5 / 2 + σ)) * ζhat' := by
      have hneg := mul_le_mul_of_nonneg_left (neg_le_neg hcons2) hfac_nn
      linarith
    have h2 : constC1 σ * α ^ (-3 / 2 : ℝ) * ((3 + 2 * σ) / (6 * casimirKappa σ)) *
          τ ^ (-(1 / 3 : ℝ)) ≤
        (3 / 2 + σ) * (α + ζhat τ) ^ (-(5 / 2 + σ)) *
          ((1 / (3 * casimirKappa σ)) * (1 / τ ^ (1 / 3 : ℝ)) * polytropicG α σ (-ζhat τ)) := by
      have hmul := mul_le_mul_of_nonneg_left hG_lo
        (by positivity : 0 ≤ (3 / 2 + σ) * (α + ζhat τ) ^ (-(5 / 2 + σ)) *
          ((1 / (3 * casimirKappa σ)) * (1 / τ ^ (1 / 3 : ℝ))))
      have hcancel : (α + ζhat τ) ^ (-(5 / 2 + σ)) * (α + ζhat τ) ^ (5 / 2 + σ) = 1 := by
        rw [← Real.rpow_add hαζ_pos, neg_add_cancel, Real.rpow_zero]
      rw [Real.rpow_neg hτ.le, ← one_div]
      calc
        constC1 σ * α ^ (-3 / 2 : ℝ) * ((3 + 2 * σ) / (6 * casimirKappa σ)) *
            (1 / τ ^ (1 / 3 : ℝ)) =
            (3 / 2 + σ) * ((α + ζhat τ) ^ (-(5 / 2 + σ)) * (α + ζhat τ) ^ (5 / 2 + σ)) *
              ((1 / (3 * casimirKappa σ)) * (1 / τ ^ (1 / 3 : ℝ))) *
              (constC1 σ * α ^ (-3 / 2 : ℝ)) := by
            rw [hcancel, mul_one]; field_simp [hk_pos.ne']; ring
        _ = (3 / 2 + σ) * (α + ζhat τ) ^ (-(5 / 2 + σ)) *
              ((1 / (3 * casimirKappa σ)) * (1 / τ ^ (1 / 3 : ℝ))) *
              (constC1 σ * α ^ (-3 / 2 : ℝ) * (α + ζhat τ) ^ (5 / 2 + σ)) := by ring
        _ ≤ (3 / 2 + σ) * (α + ζhat τ) ^ (-(5 / 2 + σ)) *
              ((1 / (3 * casimirKappa σ)) * (1 / τ ^ (1 / 3 : ℝ))) *
              polytropicG α σ (-ζhat τ) := hmul
        _ = (3 / 2 + σ) * (α + ζhat τ) ^ (-(5 / 2 + σ)) *
              ((1 / (3 * casimirKappa σ)) * (1 / τ ^ (1 / 3 : ℝ)) *
                polytropicG α σ (-ζhat τ)) := by ring
    have hcoeff : constC11 σ * α ^ (-3 / 2 : ℝ) * ((2 / 3 : ℝ) * τ ^ (-(1 / 3 : ℝ))) =
        constC1 σ * α ^ (-3 / 2 : ℝ) * ((3 + 2 * σ) / (6 * casimirKappa σ)) *
          τ ^ (-(1 / 3 : ℝ)) := by
      rw [constC11_def]; field_simp [hk_pos.ne']; ring
    linarith
  have hΦ_mono : Φ sStar ≤ Φ (2 * sStar) := by
    have hlt : sStar < 2 * sStar := by linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Φ (fun t ↦ deriv Φ t) hlt
      (fun t ht ↦ by
        obtain ⟨_, _, hd⟩ := hΦ_deriv t (lt_of_lt_of_le hsStar ht.1)
        exact hd.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        obtain ⟨_, _, hd⟩ := hΦ_deriv t (hsStar.trans ht.1)
        rw [hd.deriv]; exact hd)
    obtain ⟨Φ', hΦ'_nn, hd⟩ := hΦ_deriv c (hsStar.trans hc.1)
    rw [hd.deriv] at hslope
    have hdiv_nn : 0 ≤ (Φ (2 * sStar) - Φ sStar) / (2 * sStar - sStar) := by linarith
    have hsub_nn : 0 ≤ Φ (2 * sStar) - Φ sStar :=
      (div_nonneg_iff.1 hdiv_nn).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    linarith
  have hdiff_2 : (1 / 2 : ℝ) * sStar ^ (2 / 3 : ℝ) ≤
      (2 * sStar) ^ (2 / 3 : ℝ) - sStar ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow zero_le_two hsStar.le]
    nlinarith [two_rpow_two_thirds_sub_one, Real.rpow_pos_of_pos hsStar (2 / 3 : ℝ)]
  have hαζs := hpos_αζ sStar hsStar
  have hαζ2 := hpos_αζ (2 * sStar) (by linarith)
  set B : ℝ := 1 + (constC11 σ / 2) * α ^ (-3 / 2 : ℝ) *
    (α + ζhat sStar) ^ (3 / 2 + σ) * sStar ^ (2 / 3 : ℝ)
  have hc11_pos := constC11_pos hσ
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hcons3_base :
      (α + ζhat sStar) ^ (-(3 / 2 + σ)) * B ≤ (α + ζhat (2 * sStar)) ^ (-(3 / 2 + σ)) := by
    have hcancel : (α + ζhat sStar) ^ (-(3 / 2 + σ)) * (α + ζhat sStar) ^ (3 / 2 + σ) = 1 := by
      rw [← Real.rpow_add hαζs, neg_add_cancel, Real.rpow_zero]
    have hmul_c : (constC11 σ / 2) * α ^ (-3 / 2 : ℝ) * sStar ^ (2 / 3 : ℝ) ≤
        constC11 σ * α ^ (-3 / 2 : ℝ) * ((2 * sStar) ^ (2 / 3 : ℝ) - sStar ^ (2 / 3 : ℝ)) := by
      have hc11_nn : 0 ≤ constC11 σ * α ^ (-3 / 2 : ℝ) :=
        mul_nonneg hc11_pos.le (by positivity)
      linarith [mul_le_mul_of_nonneg_left hdiff_2 hc11_nn]
    have hstep : (α + ζhat sStar) ^ (-(3 / 2 + σ)) +
          constC11 σ * α ^ (-3 / 2 : ℝ) * ((2 * sStar) ^ (2 / 3 : ℝ) - sStar ^ (2 / 3 : ℝ)) ≤
        (α + ζhat (2 * sStar)) ^ (-(3 / 2 + σ)) := by
      dsimp only [Φ] at hΦ_mono; linarith
    calc
      (α + ζhat sStar) ^ (-(3 / 2 + σ)) * B =
          (α + ζhat sStar) ^ (-(3 / 2 + σ)) +
            ((α + ζhat sStar) ^ (-(3 / 2 + σ)) * (α + ζhat sStar) ^ (3 / 2 + σ)) *
              ((constC11 σ / 2) * α ^ (-3 / 2 : ℝ) * sStar ^ (2 / 3 : ℝ)) := by
          dsimp only [B]; ring
      _ = (α + ζhat sStar) ^ (-(3 / 2 + σ)) +
            (constC11 σ / 2) * α ^ (-3 / 2 : ℝ) * sStar ^ (2 / 3 : ℝ) := by rw [hcancel, one_mul]
      _ ≤ (α + ζhat (2 * sStar)) ^ (-(3 / 2 + σ)) := by linarith
  have hneg_pow : ((α + ζhat (2 * sStar)) ^ (-(3 / 2 + σ))) ^ (-(2 / (3 + 2 * σ))) ≤
      ((α + ζhat sStar) ^ (-(3 / 2 + σ)) * B) ^ (-(2 / (3 + 2 * σ))) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos hαζs _) hB_pos) hcons3_base
      (neg_nonpos.2 (by positivity))
  have hlhs : ((α + ζhat (2 * sStar)) ^ (-(3 / 2 + σ))) ^ (-(2 / (3 + 2 * σ))) =
      α + ζhat (2 * sStar) := by
    rw [← Real.rpow_mul hαζ2.le,
      show -(3 / 2 + σ) * -(2 / (3 + 2 * σ)) = 1 by field_simp, Real.rpow_one]
  have hrhs : ((α + ζhat sStar) ^ (-(3 / 2 + σ)) * B) ^ (-(2 / (3 + 2 * σ))) =
      (α + ζhat sStar) * B ^ (-(2 / (3 + 2 * σ))) := by
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hαζs _).le hB_pos.le, ← Real.rpow_mul hαζs.le,
      show -(3 / 2 + σ) * -(2 / (3 + 2 * σ)) = 1 by field_simp, Real.rpow_one]
  rw [hlhs, hrhs] at hneg_pow
  exact hneg_pow

private lemma global_decay_step_two {α σ η sStar : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη_le : η ≤ etaThreshold α σ) (hsStar : 0 < sStar)
    (hcont : ∀ R > 0, ContinuousOn ρ (Set.Icc 0 R))
    (hbd : ∀ r ≥ 0, 0 < ρ r ∧ ρ r ≤ η)
    (hcomp : ∀ r ≥ 0, compactnessRatio (massFunction ρ) r < 1)
    (hsol : ∀ R > 0, IsFixedPointSol α σ η R ρ) :
    polytropicZeta α σ (ρ ((3 * sStar) ^ (1 / 3 : ℝ))) -
        polytropicZeta α σ (ρ ((2 * sStar) ^ (1 / 3 : ℝ))) ≤
      -(α / 20) * (massFunction ρ ((2 * sStar) ^ (1 / 3 : ℝ)) / sStar ^ (1 / 3 : ℝ)) := by
  let ζhat : ℝ → ℝ := fun τ ↦ polytropicZeta α σ (ρ (τ ^ (1 / 3 : ℝ)))
  let mhat : ℝ → ℝ := fun τ ↦ massFunction ρ (τ ^ (1 / 3 : ℝ))
  let Ψ : ℝ → ℝ := fun τ ↦ ζhat τ - (α / 2) * mhat (2 * sStar) * τ ^ (-(1 / 3 : ℝ))
  have hm_mono : ∀ τ ≥ 2 * sStar, mhat (2 * sStar) ≤ mhat τ := fun τ hτ ↦ by
    dsimp only [mhat]
    have hr1_pos : 0 < (2 * sStar) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hr1_le : (2 * sStar) ^ (1 / 3 : ℝ) ≤ τ ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hτ (by positivity)
    set r1 : ℝ := (2 * sStar) ^ (1 / 3 : ℝ)
    set r2 : ℝ := τ ^ (1 / 3 : ℝ)
    have hr2_pos : 0 < r2 := hr1_pos.trans_le hr1_le
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 * ρ u) volume 0 r1 :=
      (((continuousOn_pow 2).mul (hcont r2 hr2_pos)).mono
        (Icc_subset_Icc le_rfl hr1_le)).intervalIntegrable_of_Icc hr1_pos.le
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 * ρ u) volume r1 r2 :=
      (((continuousOn_pow 2).mul (hcont r2 hr2_pos)).mono
        (Icc_subset_Icc hr1_pos.le le_rfl)).intervalIntegrable_of_Icc hr1_le
    rw [massFunction_def, massFunction_def,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hnn : 0 ≤ ∫ u in r1..r2, u ^ 2 * ρ u :=
      intervalIntegral.integral_nonneg hr1_le fun u hu ↦
        mul_nonneg (sq_nonneg u) (hbd u (hr1_pos.le.trans hu.1)).1.le
    nlinarith [Real.pi_pos]
  have hΨ_deriv : ∀ τ ∈ Set.Icc (2 * sStar) (3 * sStar), ∃ Ψ' ≤ 0, HasDerivAt Ψ Ψ' τ := by
    intro τ hτ
    have hτ_pos : 0 < τ := lt_of_lt_of_le (by linarith) hτ.1
    obtain ⟨ζhat', hd_ζ, hcons1, _⟩ :=
      global_zetaHat_deriv_bounds hα hσ hη_le hcont hbd hcomp hsol hτ_pos
    have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ)))
        ((-(1 / 3 : ℝ)) * τ ^ (-(4 / 3 : ℝ))) τ :=
      ((hasDerivAt_id' τ).rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hτ_pos.ne')).congr_deriv
        (by rw [show -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) by ring]; ring)
    have hd_Ψ := hd_ζ.sub (hd_rpow.const_mul ((α / 2) * mhat (2 * sStar)))
    refine ⟨_, ?_, hd_Ψ⟩
    have hρ_mem : ρ (τ ^ (1 / 3 : ℝ)) ∈ Set.Icc 0 (etaThreshold α σ) :=
      ⟨(hbd _ (Real.rpow_pos_of_pos hτ_pos _).le).1.le,
        (hbd _ (Real.rpow_pos_of_pos hτ_pos _).le).2.trans hη_le⟩
    have hnegζ_ge := (neg_polytropicZeta_mem_Icc hα hσ hρ_mem).1
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hζ_le : ζhat τ ≤ -(α / 2) := by
      have h1 : α / 2 ≤ α / Real.sqrt 2 :=
        div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.2 two_pos) hsqrt2_le
      dsimp only [ζhat]; linarith
    have hm_nn : 0 ≤ mhat τ := by
      dsimp only [mhat]; rw [massFunction_def]
      exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (Real.rpow_pos_of_pos hτ_pos _).le fun u hu ↦
          mul_nonneg (sq_nonneg u) (hbd u hu.1).1.le)
    have hstep1 : (mhat τ / (3 * τ ^ (4 / 3 : ℝ))) * ζhat τ ≤
        -(α / 6) * (mhat τ / τ ^ (4 / 3 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hζ_le
        (div_nonneg hm_nn (by positivity : 0 ≤ 3 * τ ^ (4 / 3 : ℝ)))
      have heq1 : (mhat τ / (3 * τ ^ (4 / 3 : ℝ))) * -(α / 2) =
          -(α / 6) * (mhat τ / τ ^ (4 / 3 : ℝ)) := by ring
      linarith
    have hstep2 : -(α / 6) * (mhat τ / τ ^ (4 / 3 : ℝ)) ≤
        -(α / 6) * (mhat (2 * sStar) / τ ^ (4 / 3 : ℝ)) := by
      have hm_le := div_le_div_of_nonneg_right (hm_mono τ hτ.1)
        (Real.rpow_pos_of_pos hτ_pos (4 / 3 : ℝ)).le
      nlinarith
    have hrew : (α / 2) * mhat (2 * sStar) * (-(1 / 3 : ℝ) * τ ^ (-(4 / 3 : ℝ))) =
        -(α / 6) * (mhat (2 * sStar) / τ ^ (4 / 3 : ℝ)) := by
      rw [Real.rpow_neg hτ_pos.le, div_eq_mul_inv]; ring
    linarith
  have hΨ_anti : Ψ (3 * sStar) ≤ Ψ (2 * sStar) := by
    have hlt : 2 * sStar < 3 * sStar := by linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Ψ (fun t ↦ deriv Ψ t) hlt
      (fun t ht ↦ by
        obtain ⟨_, _, hd⟩ := hΨ_deriv t ht
        exact hd.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        obtain ⟨_, _, hd⟩ := hΨ_deriv t ⟨ht.1.le, ht.2.le⟩
        rw [hd.deriv]; exact hd)
    obtain ⟨Ψ', hΨ'_np, hd⟩ := hΨ_deriv c ⟨hc.1.le, hc.2.le⟩
    rw [hd.deriv] at hslope
    have hdiv_np : (Ψ (3 * sStar) - Ψ (2 * sStar)) / (3 * sStar - 2 * sStar) ≤ 0 := by linarith
    have hsub_np : Ψ (3 * sStar) - Ψ (2 * sStar) ≤ 0 :=
      (div_nonpos_iff.1 hdiv_np).elim (fun h ↦ by linarith) (fun h ↦ h.1)
    linarith
  have hm2_nn : 0 ≤ mhat (2 * sStar) := by
    dsimp only [mhat]; rw [massFunction_def]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (Real.rpow_pos_of_pos (by linarith) _).le fun u hu ↦
        mul_nonneg (sq_nonneg u) (hbd u hu.1).1.le)
  have hdiff : (2 * sStar) ^ (-(1 / 3 : ℝ)) - (3 * sStar) ^ (-(1 / 3 : ℝ)) =
      ((2 : ℝ) ^ (-(1 / 3 : ℝ)) - (3 : ℝ) ^ (-(1 / 3 : ℝ))) / sStar ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow zero_le_two hsStar.le, Real.mul_rpow (by norm_num) hsStar.le,
      Real.rpow_neg hsStar.le, div_eq_mul_inv]; ring
  have hq_nn : 0 ≤ (α / 2) * (mhat (2 * sStar) / sStar ^ (1 / 3 : ℝ)) :=
    mul_nonneg (by linarith) (div_nonneg hm2_nn (Real.rpow_pos_of_pos hsStar _).le)
  have hmul : (α / 20) * (mhat (2 * sStar) / sStar ^ (1 / 3 : ℝ)) ≤
      (α / 2) * mhat (2 * sStar) *
        ((2 * sStar) ^ (-(1 / 3 : ℝ)) - (3 * sStar) ^ (-(1 / 3 : ℝ))) := by
    calc
      (α / 20) * (mhat (2 * sStar) / sStar ^ (1 / 3 : ℝ)) =
          (1 / 10 : ℝ) * ((α / 2) * (mhat (2 * sStar) / sStar ^ (1 / 3 : ℝ))) := by ring
      _ ≤ ((2 : ℝ) ^ (-(1 / 3 : ℝ)) - (3 : ℝ) ^ (-(1 / 3 : ℝ))) *
            ((α / 2) * (mhat (2 * sStar) / sStar ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right cbrt_two_inv_sub_three_inv hq_nn
      _ = (α / 2) * mhat (2 * sStar) *
            (((2 : ℝ) ^ (-(1 / 3 : ℝ)) - (3 : ℝ) ^ (-(1 / 3 : ℝ))) / sStar ^ (1 / 3 : ℝ)) := by
          ring
      _ = (α / 2) * mhat (2 * sStar) *
            ((2 * sStar) ^ (-(1 / 3 : ℝ)) - (3 * sStar) ^ (-(1 / 3 : ℝ))) := by rw [← hdiff]
  dsimp only [Ψ] at hΨ_anti
  linarith

/-- For `\sigma \in (0, 3/2)` and `0 < \eta \le \mathrm{etaThreshold}(\alpha, \sigma)`, the set of
admissible radii is bounded above, ruling out `R_\ast = \infty`. -/
theorem bddAbove_isAdmissibleRadius {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    BddAbove {R : ℝ | IsAdmissibleRadius α σ η R} := by
  by_contra hnot
  have h_all : ∀ R > 0, IsAdmissibleRadius α σ η R := fun R hR ↦ by
    rw [not_bddAbove_iff] at hnot
    obtain ⟨R', hR'_adm, hlt⟩ := hnot R
    exact isAdmissibleRadius_mono hR hlt.le hR'_adm
  let ρ : ℝ → ℝ := maximalDensity α σ η
  have hcont : ∀ R > 0, ContinuousOn ρ (Set.Icc 0 R) := fun R hR ↦
    maximalDensity_continuousOn hα hσ hη hη_le (h_all R hR)
  have hsol : ∀ R > 0, IsFixedPointSol α σ η R ρ := fun R hR ↦
    maximalDensity_isFixedPointSol hα hσ hη hη_le (h_all R hR)
  have hbd : ∀ r ≥ 0, 0 < ρ r ∧ ρ r ≤ η := fun r hr ↦
    maximalDensity_bounds hα hσ hη hη_le (h_all (r + 1) (by linarith)) ⟨hr, by linarith⟩
  have hcomp : ∀ r ≥ 0, compactnessRatio (massFunction ρ) r < 1 := fun r hr ↦
    maximalDensity_compactnessRatio_lt hα hσ hη hη_le (h_all (r + 1) (by linarith))
      ⟨hr, by linarith⟩
  have hanti : ∀ R > 0, AntitoneOn ρ (Set.Icc 0 R) := fun R hR ↦
    (maximalDensity_strictAntiOn hα hσ hη hη_le (h_all R hR)).antitoneOn
  let ζhat : ℝ → ℝ := fun τ ↦ polytropicZeta α σ (ρ (τ ^ (1 / 3 : ℝ)))
  let mhat : ℝ → ℝ := fun τ ↦ massFunction ρ (τ ^ (1 / 3 : ℝ))
  have hm_mono : MonotoneOn mhat (Set.Ici 0) := by
    intro s₁ (hs₁ : 0 ≤ s₁) s₂ (hs₂ : 0 ≤ s₂) hle
    dsimp only [mhat]
    have hr1_le : s₁ ^ (1 / 3 : ℝ) ≤ s₂ ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hs₁ hle (by positivity)
    have hr1_nn : 0 ≤ s₁ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hs₁ _
    set r1 : ℝ := s₁ ^ (1 / 3 : ℝ)
    set r2 : ℝ := s₂ ^ (1 / 3 : ℝ)
    have hr2_nn : 0 ≤ r2 := Real.rpow_nonneg hs₂ _
    have hR_pos : 0 < r2 + 1 := by linarith
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 * ρ u) volume 0 r1 :=
      (((continuousOn_pow 2).mul (hcont (r2 + 1) hR_pos)).mono
        (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hr1_nn
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 * ρ u) volume r1 r2 :=
      (((continuousOn_pow 2).mul (hcont (r2 + 1) hR_pos)).mono
        (Icc_subset_Icc hr1_nn (by linarith))).intervalIntegrable_of_Icc hr1_le
    rw [massFunction_def, massFunction_def,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hnn : 0 ≤ ∫ u in r1..r2, u ^ 2 * ρ u :=
      intervalIntegral.integral_nonneg hr1_le fun u hu ↦
        mul_nonneg (sq_nonneg u) (hbd u (hr1_nn.trans hu.1)).1.le
    nlinarith [Real.pi_pos]
  have hm_pos : ∀ s > 0, 0 < mhat s := fun s hs ↦ by
    have hr_pos : 0 < s ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hs _
    have hle := massFunction_ge_cubic_of_antitone (hcont (s ^ (1 / 3 : ℝ)) hr_pos)
      (hanti (s ^ (1 / 3 : ℝ)) hr_pos) ⟨hr_pos.le, le_rfl⟩
    have hpos : 0 < (4 * Real.pi / 3) * (s ^ (1 / 3 : ℝ)) ^ 3 * ρ (s ^ (1 / 3 : ℝ)) :=
      mul_pos (mul_pos (by positivity) (pow_pos hr_pos 3)) (hbd _ hr_pos.le).1
    exact lt_of_lt_of_le hpos hle
  have hc5_pos := constC5_pos hσ
  have hc6_pos := constC6_pos hσ
  have hjuhol : ∀ s > 0,
      s ^ ((3 + 2 * σ) / 6) * (α + ζhat s) ^ ((3 + 2 * σ) / 2) ≤
        (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) *
          s ^ (-((3 - 2 * σ) / 6)) * mhat s := fun s hs ↦ by
    set r : ℝ := s ^ (1 / 3 : ℝ)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hs _
    have hρ_mem : ρ r ∈ Set.Icc 0 (etaThreshold α σ) :=
      ⟨(hbd r hr_pos.le).1.le, (hbd r hr_pos.le).2.trans hη_le⟩
    have hζ_hi := (polytropicZeta_bounds hα hσ hρ_mem).2
    have hαζ_nn : 0 ≤ α + ζhat s := by
      have hlo := (polytropicZeta_bounds hα hσ hρ_mem).1
      have hnn : 0 ≤ constC5 σ * α ^ (3 / (3 + 2 * σ)) * ρ r ^ (2 / (3 + 2 * σ)) :=
        mul_nonneg (mul_nonneg hc5_pos.le (by positivity))
          (Real.rpow_nonneg (hbd r hr_pos.le).1.le _)
      exact hnn.trans hlo
    have hpow := Real.rpow_le_rpow hαζ_nn hζ_hi (by positivity : 0 ≤ (3 + 2 * σ) / 2)
    rw [Real.mul_rpow (mul_nonneg hc6_pos.le (by positivity))
        (Real.rpow_nonneg (hbd r hr_pos.le).1.le _),
      Real.mul_rpow hc6_pos.le (by positivity), ← Real.rpow_mul hα.le,
      ← Real.rpow_mul (hbd r hr_pos.le).1.le,
      show 3 / (3 + 2 * σ) * ((3 + 2 * σ) / 2) = 3 / 2 by field_simp,
      show 2 / (3 + 2 * σ) * ((3 + 2 * σ) / 2) = 1 by field_simp, Real.rpow_one] at hpow
    have hsty : ρ r ≤ (3 / (4 * Real.pi)) * (mhat s / s) := by
      have hcubic := massFunction_ge_cubic_of_antitone (hcont r hr_pos) (hanti r hr_pos)
        ⟨hr_pos.le, le_rfl⟩
      have hr3 : r ^ 3 = s := by
        dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
      rw [hr3] at hcubic
      rw [show (3 / (4 * Real.pi)) * (mhat s / s) = mhat s / ((4 * Real.pi / 3) * s) by
        field_simp [Real.pi_ne_zero, hs.ne']]
      exact (le_div_iff₀' (by positivity)).2 (by linarith)
    have hs_exp : s ^ ((3 + 2 * σ) / 6) * s⁻¹ = s ^ (-((3 - 2 * σ) / 6)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs]; congr 1; ring
    calc
      s ^ ((3 + 2 * σ) / 6) * (α + ζhat s) ^ ((3 + 2 * σ) / 2) ≤
          s ^ ((3 + 2 * σ) / 6) *
            (constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) * ρ r) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hs _).le
      _ ≤ s ^ ((3 + 2 * σ) / 6) *
            (constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) *
              ((3 / (4 * Real.pi)) * (mhat s / s))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsty (by positivity))
          (Real.rpow_pos_of_pos hs _).le
      _ = (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) *
            (s ^ ((3 + 2 * σ) / 6) * s⁻¹) * mhat s := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [hs_exp]
  have hexists_sStar : ∃ sStar > 0,
      sStar ^ ((3 + 2 * σ) / 6) * (α + ζhat sStar) ^ ((3 + 2 * σ) / 2) <
        (α / 20) ^ ((3 + 2 * σ) / 2) * mhat (2 * sStar) ^ ((3 + 2 * σ) / 2) := by
    have h32_pos : 0 < 3 - 2 * σ := by linarith
    have hexp_pos : 0 < (3 - 2 * σ) / 6 := by linarith
    by_cases hcase : ∀ s ≥ 0, mhat s ≤ 1
    · set Mhat : ℝ := sSup (mhat '' Set.Ici 0)
      have hne : (mhat '' Set.Ici 0).Nonempty := ⟨mhat 1, 1, zero_le_one, rfl⟩
      have hbdd : BddAbove (mhat '' Set.Ici 0) := ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact hcase s hs⟩
      have hM_pos : 0 < Mhat :=
        lt_of_lt_of_le (hm_pos 1 one_pos) (le_csSup hbdd ⟨1, zero_le_one, rfl⟩)
      obtain ⟨_, ⟨s₀, hs₀_nn, rfl⟩, hs₀_gt⟩ := exists_lt_of_lt_csSup hne (half_lt_self hM_pos)
      set K : ℝ := (3 * (20 : ℝ) ^ ((3 + 2 * σ) / 2) / (4 * Real.pi)) *
        constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (-σ) * (2 / Mhat) ^ ((3 + 2 * σ) / 2)
      have hK_pos : 0 < K := by positivity
      set sStar : ℝ := max (max s₀ 1) ((K + 1) ^ (6 / (3 - 2 * σ)))
      have hsStar_pos : 0 < sStar :=
        lt_of_lt_of_le zero_lt_one ((le_max_right s₀ 1).trans (le_max_left _ _))
      have hsStar_ge_s0 : s₀ ≤ sStar := (le_max_left s₀ 1).trans (le_max_left _ _)
      have hsStar_pow : K < sStar ^ ((3 - 2 * σ) / 6) := by
        have h1 : (K + 1) ^ (6 / (3 - 2 * σ)) ≤ sStar := le_max_right _ _
        have h2 := Real.rpow_le_rpow (by positivity) h1 hexp_pos.le
        rw [← Real.rpow_mul (by positivity),
          show (6 / (3 - 2 * σ)) * ((3 - 2 * σ) / 6) = 1 by field_simp [h32_pos.ne'],
          Real.rpow_one] at h2
        linarith
      refine ⟨sStar, hsStar_pos, ?_⟩
      have hm_le1 : mhat sStar ≤ 1 := hcase sStar hsStar_pos.le
      have hm2_ge : Mhat / 2 ≤ mhat (2 * sStar) :=
        hs₀_gt.le.trans (hm_mono hs₀_nn (show (0 : ℝ) ≤ 2 * sStar by linarith) (by linarith))
      have hinv_s : sStar ^ (-((3 - 2 * σ) / 6)) < K⁻¹ := by
        rw [Real.rpow_neg hsStar_pos.le]
        exact inv_strictAnti₀ hK_pos hsStar_pow
      have hpre : (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) * K⁻¹ =
          (α / 20) ^ ((3 + 2 * σ) / 2) * (Mhat / 2) ^ ((3 + 2 * σ) / 2) := by
        dsimp only [K]
        rw [Real.div_rpow hα.le (by norm_num), Real.div_rpow hM_pos.le zero_le_two,
          Real.div_rpow zero_le_two hM_pos.le,
          show α ^ ((3 + 2 * σ) / 2) = α ^ (3 / 2 : ℝ) * α ^ σ by
            rw [← Real.rpow_add hα]; congr 1; ring,
          Real.rpow_neg hα.le]
        have hne1 : (20 : ℝ) ^ ((3 + 2 * σ) / 2) ≠ 0 := by positivity
        have hne2 : constC6 σ ^ ((3 + 2 * σ) / 2) ≠ 0 := by positivity
        have hne3 : α ^ σ ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
        have hne4 : Mhat ^ ((3 + 2 * σ) / 2) ≠ 0 := by positivity
        have hne5 : (2 : ℝ) ^ ((3 + 2 * σ) / 2) ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero, hne1, hne2, hne3, hne4, hne5]
      calc
        sStar ^ ((3 + 2 * σ) / 6) * (α + ζhat sStar) ^ ((3 + 2 * σ) / 2) ≤
            (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) *
              sStar ^ (-((3 - 2 * σ) / 6)) * mhat sStar := hjuhol sStar hsStar_pos
        _ ≤ (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) *
              sStar ^ (-((3 - 2 * σ) / 6)) := by
            nlinarith [show 0 ≤ (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) *
              α ^ (3 / 2 : ℝ) * sStar ^ (-((3 - 2 * σ) / 6)) by positivity]
        _ < (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) * K⁻¹ :=
            mul_lt_mul_of_pos_left hinv_s (by positivity)
        _ = (α / 20) ^ ((3 + 2 * σ) / 2) * (Mhat / 2) ^ ((3 + 2 * σ) / 2) := hpre
        _ ≤ (α / 20) ^ ((3 + 2 * σ) / 2) * mhat (2 * sStar) ^ ((3 + 2 * σ) / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (half_pos hM_pos).le hm2_ge (by positivity)) (by positivity)
    · push Not at hcase
      obtain ⟨s₀, hs₀_nn, hm_gt1⟩ := hcase
      set K : ℝ := (3 * (20 : ℝ) ^ ((3 + 2 * σ) / 2) / (4 * Real.pi)) *
        constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (-σ)
      have hK_pos : 0 < K := by positivity
      set sStar : ℝ := max (max s₀ 1) ((K + 1) ^ (6 / (3 - 2 * σ)))
      have hsStar_pos : 0 < sStar :=
        lt_of_lt_of_le zero_lt_one ((le_max_right s₀ 1).trans (le_max_left _ _))
      have hsStar_ge_s0 : s₀ ≤ sStar := (le_max_left s₀ 1).trans (le_max_left _ _)
      have hsStar_pow : K < sStar ^ ((3 - 2 * σ) / 6) := by
        have h1 : (K + 1) ^ (6 / (3 - 2 * σ)) ≤ sStar := le_max_right _ _
        have h2 := Real.rpow_le_rpow (by positivity) h1 hexp_pos.le
        rw [← Real.rpow_mul (by positivity),
          show (6 / (3 - 2 * σ)) * ((3 - 2 * σ) / 6) = 1 by field_simp [h32_pos.ne'],
          Real.rpow_one] at h2
        linarith
      refine ⟨sStar, hsStar_pos, ?_⟩
      have hm_le2 : mhat sStar ≤ mhat (2 * sStar) :=
        hm_mono (show (0 : ℝ) ≤ sStar by linarith) (show (0 : ℝ) ≤ 2 * sStar by linarith)
          (by linarith)
      have hm2_gt1 : 1 < mhat (2 * sStar) :=
        lt_of_lt_of_le hm_gt1
          (hm_mono hs₀_nn (show (0 : ℝ) ≤ 2 * sStar by linarith) (by linarith))
      have hm2_pow : mhat (2 * sStar) ≤ mhat (2 * sStar) ^ ((3 + 2 * σ) / 2) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hm2_gt1.le (by linarith : (1 : ℝ) ≤ (3 + 2 * σ) / 2)
      have hinv_s : sStar ^ (-((3 - 2 * σ) / 6)) < K⁻¹ := by
        rw [Real.rpow_neg hsStar_pos.le]
        exact inv_strictAnti₀ hK_pos hsStar_pow
      have hpre : (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) * K⁻¹ =
          (α / 20) ^ ((3 + 2 * σ) / 2) := by
        dsimp only [K]
        rw [Real.div_rpow hα.le (by norm_num),
          show α ^ ((3 + 2 * σ) / 2) = α ^ (3 / 2 : ℝ) * α ^ σ by
            rw [← Real.rpow_add hα]; congr 1; ring,
          Real.rpow_neg hα.le]
        have hne1 : (20 : ℝ) ^ ((3 + 2 * σ) / 2) ≠ 0 := by positivity
        have hne2 : constC6 σ ^ ((3 + 2 * σ) / 2) ≠ 0 := by positivity
        have hne3 : α ^ σ ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
        field_simp [Real.pi_ne_zero, hne1, hne2, hne3]
      calc
        sStar ^ ((3 + 2 * σ) / 6) * (α + ζhat sStar) ^ ((3 + 2 * σ) / 2) ≤
            (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) *
              sStar ^ (-((3 - 2 * σ) / 6)) * mhat sStar := hjuhol sStar hsStar_pos
        _ ≤ (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) *
              sStar ^ (-((3 - 2 * σ) / 6)) * mhat (2 * sStar) :=
            mul_le_mul_of_nonneg_left hm_le2 (by positivity)
        _ < (3 / (4 * Real.pi)) * constC6 σ ^ ((3 + 2 * σ) / 2) * α ^ (3 / 2 : ℝ) *
              K⁻¹ * mhat (2 * sStar) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hinv_s (by positivity))
              (zero_lt_one.trans hm2_gt1)
        _ = (α / 20) ^ ((3 + 2 * σ) / 2) * mhat (2 * sStar) := by rw [hpre]
        _ ≤ (α / 20) ^ ((3 + 2 * σ) / 2) * mhat (2 * sStar) ^ ((3 + 2 * σ) / 2) :=
            mul_le_mul_of_nonneg_left hm2_pow (by positivity)
  obtain ⟨sStar, hsStar_pos, hstrict⟩ := hexists_sStar
  have hstep1 := global_decay_step_one hα hσ hη_le hsStar_pos hcont hbd hcomp hsol
  have hstep2 := global_decay_step_two hα hσ hη_le hsStar_pos hcont hbd hcomp hsol
  have hρ3_mem : ρ ((3 * sStar) ^ (1 / 3 : ℝ)) ∈ Set.Icc 0 (etaThreshold α σ) :=
    ⟨(hbd _ (Real.rpow_pos_of_pos (by linarith) _).le).1.le,
      (hbd _ (Real.rpow_pos_of_pos (by linarith) _).le).2.trans hη_le⟩
  have hαζ3_pos : 0 < α + ζhat (3 * sStar) :=
    lt_of_lt_of_le
      (mul_pos (mul_pos hc5_pos (Real.rpow_pos_of_pos hα _))
        (Real.rpow_pos_of_pos (hbd _ (Real.rpow_pos_of_pos (by linarith) _).le).1 _))
      (polytropicZeta_bounds hα hσ hρ3_mem).1
  have hρs_mem : ρ (sStar ^ (1 / 3 : ℝ)) ∈ Set.Icc 0 (etaThreshold α σ) :=
    ⟨(hbd _ (Real.rpow_pos_of_pos hsStar_pos _).le).1.le,
      (hbd _ (Real.rpow_pos_of_pos hsStar_pos _).le).2.trans hη_le⟩
  have hαζs_pos : 0 < α + ζhat sStar :=
    lt_of_lt_of_le
      (mul_pos (mul_pos hc5_pos (Real.rpow_pos_of_pos hα _))
        (Real.rpow_pos_of_pos (hbd _ (Real.rpow_pos_of_pos hsStar_pos _).le).1 _))
      (polytropicZeta_bounds hα hσ hρs_mem).1
  set B : ℝ := 1 + (constC11 σ / 2) * α ^ (-3 / 2 : ℝ) *
    (α + ζhat sStar) ^ (3 / 2 + σ) * sStar ^ (2 / 3 : ℝ)
  have hB_ge1 : 1 ≤ B := by
    dsimp only [B]
    have hc11_pos := constC11_pos hσ
    linarith [show 0 ≤ (constC11 σ / 2) * α ^ (-3 / 2 : ℝ) *
      (α + ζhat sStar) ^ (3 / 2 + σ) * sStar ^ (2 / 3 : ℝ) by positivity]
  have hB_pow_le : B ^ (-(2 / (3 + 2 * σ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hB_ge1 (neg_nonpos.2 (by positivity))
  have hlhs_nn : 0 ≤ sStar ^ ((3 + 2 * σ) / 6) * (α + ζhat sStar) ^ ((3 + 2 * σ) / 2) :=
    mul_nonneg (Real.rpow_pos_of_pos hsStar_pos _).le (Real.rpow_pos_of_pos hαζs_pos _).le
  have hpow_lt := Real.rpow_lt_rpow hlhs_nn hstrict (by positivity : 0 < 2 / (3 + 2 * σ))
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hsStar_pos _).le (Real.rpow_pos_of_pos hαζs_pos _).le,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg (hm_pos _ (by linarith)).le _),
    ← Real.rpow_mul hsStar_pos.le, ← Real.rpow_mul hαζs_pos.le,
    ← Real.rpow_mul (by positivity : 0 ≤ α / 20), ← Real.rpow_mul (hm_pos _ (by linarith)).le,
    show (3 + 2 * σ) / 6 * (2 / (3 + 2 * σ)) = 1 / 3 by field_simp; ring,
    show (3 + 2 * σ) / 2 * (2 / (3 + 2 * σ)) = 1 by field_simp,
    Real.rpow_one, Real.rpow_one, Real.rpow_one] at hpow_lt
  have hdiv_lt : α + ζhat sStar < (α / 20) * (mhat (2 * sStar) / sStar ^ (1 / 3 : ℝ)) := by
    rw [mul_div_assoc', lt_div_iff₀ (Real.rpow_pos_of_pos hsStar_pos _)]
    linarith
  have hterm_le : (α + ζhat sStar) * B ^ (-(2 / (3 + 2 * σ))) ≤ α + ζhat sStar :=
    mul_le_of_le_one_right hαζs_pos.le hB_pow_le
  have hgostr : α + ζhat (3 * sStar) ≤
      (α + ζhat sStar) * B ^ (-(2 / (3 + 2 * σ))) -
        (α / 20) * (mhat (2 * sStar) / sStar ^ (1 / 3 : ℝ)) := by
    dsimp only [ζhat, mhat, B] at hstep1 hstep2 ⊢
    linarith
  linarith

/-- The maximal positive sub-horizon existence radius
`R_\ast = \sup \{R > 0 : R \text{ admissible}\}`. -/
noncomputable def maximalRadius (α σ η : ℝ) : ℝ :=
  sSup {R : ℝ | IsAdmissibleRadius α σ η R}

theorem maximalRadius_def (α σ η : ℝ) :
    maximalRadius α σ η = sSup {R : ℝ | IsAdmissibleRadius α σ η R} := (rfl)

/-- Positivity `0 < R_\ast` of the maximal existence radius. -/
theorem maximalRadius_pos {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    0 < maximalRadius α σ η := by
  obtain ⟨R₀, hR₀⟩ := exists_isAdmissibleRadius hα hσ hη hη_le
  exact lt_of_lt_of_le ((isAdmissibleRadius_iff α σ η R₀).1 hR₀).1
    (le_csSup (bddAbove_isAdmissibleRadius hα hσ hσ_lt hη hη_le) hR₀)

/-- Every radius `R \in (0, R_\ast)` is admissible. -/
theorem isAdmissibleRadius_of_mem_Ioo {α σ η R : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hR : R ∈ Set.Ioo 0 (maximalRadius α σ η)) :
    IsAdmissibleRadius α σ η R := by
  obtain ⟨R₀, hR₀⟩ := exists_isAdmissibleRadius hα hσ hη hη_le
  obtain ⟨R', hR'_adm, hlt⟩ := exists_lt_of_lt_csSup ⟨R₀, hR₀⟩ hR.2
  exact isAdmissibleRadius_mono hR.1 hlt.le hR'_adm

/-- The maximal radius `R_\ast` itself is not admissible (because any admissible radius extends
strictly to the right). -/
theorem not_isAdmissibleRadius_maximalRadius {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hσ_lt : σ < 3 / 2) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) :
    ¬ IsAdmissibleRadius α σ η (maximalRadius α σ η) := by
  intro hadm
  obtain ⟨R', hgt, hR'_adm⟩ := exists_gt_isAdmissibleRadius hα hσ hη hη_le hadm
  have hle : R' ≤ maximalRadius α σ η :=
    le_csSup (bddAbove_isAdmissibleRadius hα hσ hσ_lt hη hη_le) hR'_adm
  linarith

/-- Outside the open support `[0, R_\ast)`, the canonical maximal density `maximalDensity` vanishes
identically. -/
theorem maximalDensity_eq_zero_of_ge {α σ η r : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hσ_lt : σ < 3 / 2)
    (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hr : maximalRadius α σ η ≤ r) :
    maximalDensity α σ η r = 0 := by
  refine maximalDensity_of_not_exists fun h ↦ ?_
  obtain ⟨_, R, hR_adm, hr_le⟩ := h
  have hR_le : R ≤ maximalRadius α σ η :=
    le_csSup (bddAbove_isAdmissibleRadius hα hσ hσ_lt hη hη_le) hR_adm
  have hEq : R = maximalRadius α σ η := le_antisymm hR_le (hr.trans hr_le)
  exact not_isAdmissibleRadius_maximalRadius hα hσ hσ_lt hη hη_le (hEq ▸ hR_adm)

end FiniteSupportProof

end Papers.arxiv_2202_01835
