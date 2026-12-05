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

public import Papers.arxiv_2202_01835.KernelAsymptotics
public import Papers.arxiv_2202_01835.SphericalPhaseSpace

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reduced Radial Lagrangian and Euler--Lagrange Reformulation

This module formalizes the reduced radial Lagrangian `L(r, q, p)`, its partial derivatives, the
Euler--Lagrange residual `l(r)` and its reformulation in terms of `\zeta(r)`, and the
strict-decrease corollary with vacuum boundary sharpness from Håkan Andréasson and Markus Kunze,
*Static solutions to the spherically symmetric Einstein-Vlasov system: a particle-number-Casimir
approach* (arXiv:2202.01835). All results are proved under standard Lean axioms.

## Main declarations

- **Reduced Lagrangian and partial derivatives**: `reducedLagrangian`,
  `coe_reducedLagrangian_eq`, `hasDerivAt_reducedLagrangian_q`,
  `hasDerivAt_reducedLagrangian_p`, `hasDerivWithinAt_reducedLagrangian_p_Ici`.
- **Euler--Lagrange momentum, residual, and monotonicity**: `eulerLagrangeMomentum`,
  `eulerLagrangeResidual`, `hasDerivAt_eulerLagrangeMomentum`, `eulerLagrangeResidual_eq`,
  `deriv_polytropicZeta_neg_of_eulerLagrangeResidual_eq_zero`,
  `strictAntiOn_of_eulerLagrangeResidual_eq_zero`, `eulerLagrangeResidual_zero_eq_zero`.

## Source correspondence

- Section 3 (--, lines 370--401): `reducedLagrangian`,
  `coe_reducedLagrangian_eq`, `hasDerivAt_reducedLagrangian_q`,
  `hasDerivAt_reducedLagrangian_p`, `hasDerivWithinAt_reducedLagrangian_p_Ici`.
- Section 3 (, , lines 404--470):
  `eulerLagrangeMomentum`, `eulerLagrangeResidual`, `hasDerivAt_eulerLagrangeMomentum`,
  `eulerLagrangeResidual_eq`, `deriv_polytropicZeta_neg_of_eulerLagrangeResidual_eq_zero`,
  `strictAntiOn_of_eulerLagrangeResidual_eq_zero`, `eulerLagrangeResidual_zero_eq_zero`.

## Formalization Notes

None. Note that the strict-decrease corollary requires the non-vacuum hypothesis (`\rho > 0` or
`m > 0`), as illustrated by `eulerLagrangeResidual_zero_eq_zero`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

section ReducedLagrangian

/-- The reduced radial Lagrangian
`L(r, q, p) = r^{5/2} (r - 2 q)^{-1/2} \mathcal{G}(\kappa p / r^2)`. -/
noncomputable def reducedLagrangian (α σ r q p : ℝ) : ℝ :=
  r ^ (5 / 2 : ℝ) / Real.sqrt (r - 2 * q) *
    polytropicCalG α σ (casimirKappa σ * p / r ^ 2)

theorem reducedLagrangian_def (α σ r q p : ℝ) :
    reducedLagrangian α σ r q p =
      r ^ (5 / 2 : ℝ) / Real.sqrt (r - 2 * q) *
        polytropicCalG α σ (casimirKappa σ * p / r ^ 2) := (rfl)

/-- Coercion of `reducedLagrangian` to `EReal` in terms of the Legendre--Fenchel conjugate
`\hat{G}(-\kappa p / r^2)` for `p \ge 0`. -/
theorem coe_reducedLagrangian_eq {α σ r q p : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hp : 0 ≤ p) :
    (reducedLagrangian α σ r q p : EReal) =
      ((r ^ (5 / 2 : ℝ) / Real.sqrt (r - 2 * q) : ℝ) : EReal) *
        polytropicGConj α σ (-(casimirKappa σ * p / r ^ 2)) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hs : 0 ≤ casimirKappa σ * p / r ^ 2 :=
    div_nonneg (mul_nonneg (casimirKappa_pos (by linarith)).le hp) (sq_nonneg r)
  rw [reducedLagrangian_def, EReal.coe_mul, polytropicCalG_def, polytropicGConj_def,
    coe_cutoffCalG_of_nonneg hG hs]

/-- Partial derivative `\partial L / \partial q = r^{5/2} (r - 2 q)^{-3/2}
\mathcal{G}(\kappa p / r^2)` for `2 q < r`. -/
theorem hasDerivAt_reducedLagrangian_q {α σ r q p : ℝ} (hq : 2 * q < r) :
    HasDerivAt (fun q' ↦ reducedLagrangian α σ r q' p)
      (r ^ (5 / 2 : ℝ) / (r - 2 * q) ^ (3 / 2 : ℝ) *
        polytropicCalG α σ (casimirKappa σ * p / r ^ 2)) q := by
  have hpos : 0 < r - 2 * q := sub_pos.2 hq
  have hlin : HasDerivAt (fun q' ↦ r - 2 * q') (-2) q := by
    simpa using (hasDerivAt_const q r).fun_sub ((hasDerivAt_id' q).const_mul 2)
  have hpow : HasDerivAt (fun q' ↦ (r - 2 * q') ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * (r - 2 * q) ^ (-(1 / 2 : ℝ) - 1) * (-2)) q :=
    (hlin.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).congr_deriv (by ring)
  have hinv_eq : (fun q' ↦ (Real.sqrt (r - 2 * q'))⁻¹) =ᶠ[𝓝 q]
      (fun q' ↦ (r - 2 * q') ^ (-(1 / 2 : ℝ))) := by
    have hopen : IsOpen {q' : ℝ | 0 < r - 2 * q'} :=
      isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul continuous_id))
    filter_upwards [hopen.mem_nhds hpos] with q' (hq' : 0 < r - 2 * q')
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq'.le]
  have hsqrt_inv : HasDerivAt (fun q' ↦ (Real.sqrt (r - 2 * q'))⁻¹)
      (((r - 2 * q) ^ (3 / 2 : ℝ))⁻¹) q := by
    refine (hpow.congr_of_eventuallyEq hinv_eq).congr_deriv ?_
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring, Real.rpow_neg hpos.le]; ring
  have hfull := (hsqrt_inv.const_mul (r ^ (5 / 2 : ℝ))).mul_const
    (polytropicCalG α σ (casimirKappa σ * p / r ^ 2))
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun q' ↦ ?_)).congr_deriv ?_
  · rw [reducedLagrangian_def]; exact (div_eq_mul_inv (r ^ (5 / 2 : ℝ)) _).symm ▸ rfl
  · exact congrArg (· * _) (div_eq_mul_inv (r ^ (5 / 2 : ℝ)) _).symm

private lemma lagrangian_prefactor_mul_kappa_div_sq {σ r q : ℝ} (hr : 0 < r) (hq : 2 * q < r) :
    r ^ (5 / 2 : ℝ) / Real.sqrt (r - 2 * q) * (casimirKappa σ / r ^ 2) =
      casimirKappa σ / Real.sqrt (1 - 2 * q / r) := by
  have hsub : 0 < r - 2 * q := sub_pos.2 hq
  have hc : 0 < 1 - 2 * q / r := by
    rw [show 1 - 2 * q / r = (r - 2 * q) / r by field_simp [hr.ne']]
    exact div_pos hsub hr
  have hsqrt_eq : Real.sqrt (r - 2 * q) = Real.sqrt r * Real.sqrt (1 - 2 * q / r) := by
    rw [← Real.sqrt_mul hr.le]
    congr 1; field_simp [hr.ne']
  have hr52 : r ^ (5 / 2 : ℝ) = Real.sqrt r * r ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    congr 1; norm_num
  rw [hr52, hsqrt_eq]
  have h1 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have h2 : Real.sqrt (1 - 2 * q / r) ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have h3 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  field_simp

/-- Partial derivative `\partial L / \partial p = -(\kappa / \sqrt{1 - 2 q / r})
(G')^{-1}(-\kappa p / r^2)` for `r > 0`, `2 q < r`, and `p > 0`. -/
theorem hasDerivAt_reducedLagrangian_p {α σ r q p : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (hq : 2 * q < r) (hp : 0 < p) :
    HasDerivAt (fun p' ↦ reducedLagrangian α σ r q p')
      (-(casimirKappa σ / Real.sqrt (1 - 2 * q / r)) *
        polytropicGDerivInv α σ (-(casimirKappa σ * p / r ^ 2))) p := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hs_pos : 0 < casimirKappa σ * p / r ^ 2 :=
    div_pos (mul_pos (casimirKappa_pos (by linarith)) hp) (sq_pos_of_pos hr)
  have hlin : HasDerivAt (fun p' ↦ casimirKappa σ * p' / r ^ 2) (casimirKappa σ / r ^ 2) p := by
    simpa [mul_div_assoc] using ((hasDerivAt_id' p).const_mul (casimirKappa σ)).div_const (r ^ 2)
  have hcalG : HasDerivAt (polytropicCalG α σ)
      (-polytropicGDerivInv α σ (-(casimirKappa σ * p / r ^ 2))) (casimirKappa σ * p / r ^ 2) := by
    rw [polytropicCalG_def, polytropicGDerivInv_def]
    exact hasDerivAt_cutoffCalG hG hs_pos
  have hcomp := (hcalG.comp p hlin).const_mul (r ^ (5 / 2 : ℝ) / Real.sqrt (r - 2 * q))
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun p' ↦ ?_)).congr_deriv ?_
  · rw [reducedLagrangian_def]; rfl
  · rw [← lagrangian_prefactor_mul_kappa_div_sq hr hq]; ring

/-- One-sided partial derivative `\partial L / \partial p` on `[0, \infty)` for `r > 0`,
`2 q < r`, and `p \ge 0`. -/
theorem hasDerivWithinAt_reducedLagrangian_p_Ici {α σ r q p : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hr : 0 < r) (hq : 2 * q < r) (hp : 0 ≤ p) :
    HasDerivWithinAt (fun p' ↦ reducedLagrangian α σ r q p')
      (-(casimirKappa σ / Real.sqrt (1 - 2 * q / r)) *
        polytropicGDerivInv α σ (-(casimirKappa σ * p / r ^ 2))) (Set.Ici 0) p := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hs_nn : 0 ≤ casimirKappa σ * p / r ^ 2 :=
    div_nonneg (mul_nonneg hk_pos.le hp) (sq_nonneg r)
  have hlin : HasDerivWithinAt (fun p' ↦ casimirKappa σ * p' / r ^ 2)
      (casimirKappa σ / r ^ 2) (Set.Ici 0) p := by
    simpa [mul_div_assoc] using
      (((hasDerivAt_id' p).const_mul (casimirKappa σ)).div_const (r ^ 2)).hasDerivWithinAt
  have hcalG : HasDerivWithinAt (polytropicCalG α σ)
      (-polytropicGDerivInv α σ (-(casimirKappa σ * p / r ^ 2)))
      (Set.Ici 0) (casimirKappa σ * p / r ^ 2) := by
    rw [polytropicCalG_def, polytropicGDerivInv_def]
    exact hasDerivWithinAt_cutoffCalG_Ici hG hs_nn
  have hmaps : Set.MapsTo (fun p' ↦ casimirKappa σ * p' / r ^ 2) (Set.Ici 0) (Set.Ici 0) :=
    fun p' (hp' : 0 ≤ p') ↦ div_nonneg (mul_nonneg hk_pos.le hp') (sq_nonneg r)
  have hcomp := (hcalG.comp p hlin hmaps).const_mul (r ^ (5 / 2 : ℝ) / Real.sqrt (r - 2 * q))
  refine (hcomp.congr (fun p' _ ↦ by rw [reducedLagrangian_def]; rfl)
    (by rw [reducedLagrangian_def]; rfl)).congr_deriv ?_
  rw [← lagrangian_prefactor_mul_kappa_div_sq hr hq]; ring

end ReducedLagrangian

section EulerLagrangeResidual

/-- The bracketed Euler--Lagrange canonical momentum
`(1 - 2 m(r)/r)^{-1/2} (G')^{-1}(-\kappa m'(r) / r^2)`. -/
noncomputable def eulerLagrangeMomentum (α σ : ℝ) (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  (Real.sqrt (1 - compactnessRatio m r))⁻¹ *
    polytropicGDerivInv α σ (-(casimirKappa σ * (deriv m r / r ^ 2)))

theorem eulerLagrangeMomentum_def (α σ : ℝ) (m : ℝ → ℝ) (r : ℝ) :
    eulerLagrangeMomentum α σ m r =
      (Real.sqrt (1 - compactnessRatio m r))⁻¹ *
        polytropicGDerivInv α σ (-(casimirKappa σ * (deriv m r / r ^ 2))) := (rfl)

/-- The Euler--Lagrange residual `l(r)`; vanishing `l(r) = 0` is equivalent to the radial
Euler--Lagrange equation for `m = massFunction \rho`. -/
noncomputable def eulerLagrangeResidual (α σ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  casimirKappa σ * deriv (eulerLagrangeMomentum α σ (massFunction ρ)) r +
    r ^ (5 / 2 : ℝ) / (r - 2 * massFunction ρ r) ^ (3 / 2 : ℝ) *
      polytropicCalG α σ (casimirKappa σ * (deriv (massFunction ρ) r / r ^ 2))

theorem eulerLagrangeResidual_def (α σ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    eulerLagrangeResidual α σ ρ r =
      casimirKappa σ * deriv (eulerLagrangeMomentum α σ (massFunction ρ)) r +
        r ^ (5 / 2 : ℝ) / (r - 2 * massFunction ρ r) ^ (3 / 2 : ℝ) *
          polytropicCalG α σ (casimirKappa σ * (deriv (massFunction ρ) r / r ^ 2)) := (rfl)

private lemma massFunction_congr_clamp {ρ : ℝ → ℝ} {R r : ℝ} (hr : r ∈ Set.Icc 0 R) :
    massFunction (fun s ↦ ρ (min s R)) r = massFunction ρ r := by
  rw [massFunction_def, massFunction_def]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hr.1] at hs
  rw [min_eq_left (hs.2.trans hr.2)]

private lemma continuousOn_clamp_Ici {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) :
    ContinuousOn (fun s ↦ ρ (min s R)) (Set.Ici 0) :=
  hρ.comp (continuous_id.min continuous_const).continuousOn fun s (hs : 0 ≤ s) ↦
    ⟨le_min hs hR, min_le_right s R⟩

private lemma hasDerivAt_massFunction_of_continuousOn_Icc {ρ : ℝ → ℝ} {R r : ℝ}
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hr : r ∈ Set.Ioo 0 R) :
    HasDerivAt (massFunction ρ) (4 * Real.pi * r ^ 2 * ρ r) r := by
  have hR : 0 ≤ R := (hr.1.trans hr.2).le
  have hd := hasDerivAt_massFunction (continuousOn_clamp_Ici hR hρ) hr.1
  rw [min_eq_left hr.2.le] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs using
    (massFunction_congr_clamp hs).symm

private lemma hasDerivAt_compactnessRatio_of_continuousOn_Icc {ρ : ℝ → ℝ} {R r : ℝ}
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hr : r ∈ Set.Ioo 0 R) :
    HasDerivAt (compactnessRatio (massFunction ρ))
      (8 * Real.pi * r * ρ r - 2 * (massFunction ρ r / r ^ 2)) r := by
  have hR : 0 ≤ R := (hr.1.trans hr.2).le
  have hd := (hasDerivWithinAt_compactnessRatio_Ici (continuousOn_clamp_Ici hR hρ)
    hr.1.le).hasDerivAt (Ici_mem_nhds hr.1)
  simp only [hr.1.ne', ↓reduceIte, min_eq_left hr.2.le,
    massFunction_congr_clamp ⟨hr.1.le, hr.2.le⟩] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
  rw [compactnessRatio_def, compactnessRatio_def, massFunction_congr_clamp hs]

private lemma massFunction_nonneg_of_nonneg {ρ : ℝ → ℝ} {R r : ℝ}
    (hρ_nn : ∀ s ∈ Set.Icc 0 R, 0 ≤ ρ s) (hr : r ∈ Set.Icc 0 R) :
    0 ≤ massFunction ρ r := by
  rw [massFunction_def]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr.1 fun s hs ↦ ?_)
  exact mul_nonneg (sq_nonneg s) (hρ_nn s ⟨hs.1, hs.2.trans hr.2⟩)

private lemma polytropicZeta_eq_neg_polytropicGDerivInv {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : 0 ≤ x) :
    polytropicZeta α σ x = -polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * x)) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hs : 0 ≤ 4 * Real.pi * casimirKappa σ * x :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (casimirKappa_pos (by linarith)).le) hx
  rw [polytropicZeta_def, polytropicCalG_def, polytropicGDerivInv_def,
    derivWithin_cutoffCalG_Ici hG hs]

/-- Derivative of `eulerLagrangeMomentum` along a nonnegative continuous density `\rho` on
`[0, R]` whose transformed profile `s \mapsto \zeta(\rho(s))` is differentiable at `r \in (0, R)`.
-/
theorem hasDerivAt_eulerLagrangeMomentum {α σ R r ζ' : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_nn : ∀ s ∈ Set.Icc 0 R, 0 ≤ ρ s) (hr : r ∈ Set.Ioo 0 R)
    (hcomp : compactnessRatio (massFunction ρ) r < 1)
    (hζ : HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s)) ζ' r) :
    HasDerivAt (eulerLagrangeMomentum α σ (massFunction ρ))
      ((Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ *
        (-ζ' + (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          (massFunction ρ r / r ^ 2 - 4 * Real.pi * r * ρ r) *
          polytropicZeta α σ (ρ r))) r := by
  have hc_pos : 0 < 1 - compactnessRatio (massFunction ρ) r := sub_pos.2 hcomp
  have hd_comp : HasDerivAt (fun s ↦ 1 - compactnessRatio (massFunction ρ) s)
      (2 * (massFunction ρ r / r ^ 2) - 8 * Real.pi * r * ρ r) r :=
    ((hasDerivAt_const r (1 : ℝ)).fun_sub
      (hasDerivAt_compactnessRatio_of_continuousOn_Icc hρ hr)).congr_deriv (by ring)
  have hd_pow : HasDerivAt (fun s ↦ (1 - compactnessRatio (massFunction ρ) s) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * (1 - compactnessRatio (massFunction ρ) r) ^ (-(1 / 2 : ℝ) - 1) *
        (2 * (massFunction ρ r / r ^ 2) - 8 * Real.pi * r * ρ r)) r :=
    (hd_comp.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hc_pos.ne')).congr_deriv (by ring)
  have hsqrt_ev : (fun s ↦ (Real.sqrt (1 - compactnessRatio (massFunction ρ) s))⁻¹) =ᶠ[𝓝 r]
      (fun s ↦ (1 - compactnessRatio (massFunction ρ) s) ^ (-(1 / 2 : ℝ))) := by
    have hcont : ContinuousAt (fun s ↦ 1 - compactnessRatio (massFunction ρ) s) r :=
      hd_comp.continuousAt
    filter_upwards [hcont.eventually (Ioi_mem_nhds hc_pos)] with s (hs : 0 < _)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le]
  have hd_sqrt_inv : HasDerivAt (fun s ↦ (Real.sqrt (1 - compactnessRatio (massFunction ρ) s))⁻¹)
      ((Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ *
        (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
        (4 * Real.pi * r * ρ r - massFunction ρ r / r ^ 2)) r := by
    refine (hd_pow.congr_of_eventuallyEq hsqrt_ev).congr_deriv ?_
    have hexp : (1 - compactnessRatio (massFunction ρ) r) ^ (-(1 / 2 : ℝ) - 1) =
        (Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ *
          (1 - compactnessRatio (massFunction ρ) r)⁻¹ := by
      rw [show -(1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) + (-1 : ℝ) by ring, Real.rpow_add hc_pos,
        Real.rpow_neg hc_pos.le, ← Real.sqrt_eq_rpow, Real.rpow_neg_one]
    rw [hexp]; ring
  have hprod := hd_sqrt_inv.fun_mul hζ.fun_neg
  have hev : eulerLagrangeMomentum α σ (massFunction ρ) =ᶠ[𝓝 r]
      fun s ↦ (Real.sqrt (1 - compactnessRatio (massFunction ρ) s))⁻¹ *
        (-polytropicZeta α σ (ρ s)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    have hdm : deriv (massFunction ρ) s = 4 * Real.pi * s ^ 2 * ρ s :=
      (hasDerivAt_massFunction_of_continuousOn_Icc hρ hs).deriv
    have harg : casimirKappa σ * (deriv (massFunction ρ) s / s ^ 2) =
        4 * Real.pi * casimirKappa σ * ρ s := by
      rw [hdm]; field_simp [hs.1.ne']
    rw [eulerLagrangeMomentum_def, harg,
      polytropicZeta_eq_neg_polytropicGDerivInv hα hσ (hρ_nn s ⟨hs.1.le, hs.2.le⟩), neg_neg]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Exact Euler--Lagrange residual identity in terms of `\zeta(r)`:
`l(r) = (1 - 2 m(r)/r)^{-1/2} (-\kappa \zeta'(r) + \kappa (m(r)/r^2)(1 - 2 m(r)/r)^{-1} \zeta(r)
- r (1 - 2 m(r)/r)^{-1} G(-\zeta(r)))`. -/
theorem eulerLagrangeResidual_eq {α σ R r ζ' : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_nn : ∀ s ∈ Set.Icc 0 R, 0 ≤ ρ s) (hr : r ∈ Set.Ioo 0 R)
    (hcomp : compactnessRatio (massFunction ρ) r < 1)
    (hζ : HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s)) ζ' r) :
    eulerLagrangeResidual α σ ρ r =
      (Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ *
        (-casimirKappa σ * ζ' +
          casimirKappa σ * (massFunction ρ r / r ^ 2) *
            (1 - compactnessRatio (massFunction ρ) r)⁻¹ * polytropicZeta α σ (ρ r) -
          r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
            polytropicG α σ (-polytropicZeta α σ (ρ r))) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hd_mom := (hasDerivAt_eulerLagrangeMomentum hα hσ hρ hρ_nn hr hcomp hζ).deriv
  have hdm : deriv (massFunction ρ) r = 4 * Real.pi * r ^ 2 * ρ r :=
    (hasDerivAt_massFunction_of_continuousOn_Icc hρ hr).deriv
  have harg : casimirKappa σ * (deriv (massFunction ρ) r / r ^ 2) =
      4 * Real.pi * casimirKappa σ * ρ r := by
    rw [hdm]; field_simp [hr.1.ne']
  have hc_pos : 0 < 1 - compactnessRatio (massFunction ρ) r := sub_pos.2 hcomp
  have hfac : r ^ (5 / 2 : ℝ) / (r - 2 * massFunction ρ r) ^ (3 / 2 : ℝ) =
      (Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ *
        (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹) := by
    have hsub : r - 2 * massFunction ρ r = r * (1 - compactnessRatio (massFunction ρ) r) := by
      rw [compactnessRatio_eq_div]; field_simp [hr.1.ne']
    have hr52 : r ^ (5 / 2 : ℝ) = r * r ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hr.1, Real.rpow_one]
    have hc32 : (1 - compactnessRatio (massFunction ρ) r) ^ (3 / 2 : ℝ) =
        Real.sqrt (1 - compactnessRatio (massFunction ρ) r) *
          (1 - compactnessRatio (massFunction ρ) r) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hc_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hsub, Real.mul_rpow hr.1.le hc_pos.le, hr52, hc32]
    have h1 : r ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr.1 _).ne'
    have h2 : Real.sqrt (1 - compactnessRatio (massFunction ρ) r) ≠ 0 :=
      (Real.sqrt_pos.2 hc_pos).ne'
    have h3 : 1 - compactnessRatio (massFunction ρ) r ≠ 0 := hc_pos.ne'
    field_simp
  have hs_nn : 0 ≤ 4 * Real.pi * casimirKappa σ * ρ r :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (casimirKappa_pos (by linarith)).le) (hρ_nn r ⟨hr.1.le, hr.2.le⟩)
  have hrecip : polytropicCalG α σ (4 * Real.pi * casimirKappa σ * ρ r) -
      (4 * Real.pi * casimirKappa σ * ρ r) * polytropicZeta α σ (ρ r) =
      -polytropicG α σ (-polytropicZeta α σ (ρ r)) := by
    rw [polytropicZeta_def, polytropicCalG_def]
    exact cutoffCalG_sub_mul_derivWithin hG hs_nn
  rw [eulerLagrangeResidual_def, hd_mom, harg, hfac]
  calc
    casimirKappa σ * ((Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ *
          (-ζ' + (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
            (massFunction ρ r / r ^ 2 - 4 * Real.pi * r * ρ r) * polytropicZeta α σ (ρ r))) +
        (Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ *
          (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹) *
          polytropicCalG α σ (4 * Real.pi * casimirKappa σ * ρ r)
      = (Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ *
          (-casimirKappa σ * ζ' +
            casimirKappa σ * (massFunction ρ r / r ^ 2) *
              (1 - compactnessRatio (massFunction ρ) r)⁻¹ * polytropicZeta α σ (ρ r) +
            r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
              (polytropicCalG α σ (4 * Real.pi * casimirKappa σ * ρ r) -
                (4 * Real.pi * casimirKappa σ * ρ r) * polytropicZeta α σ (ρ r))) := by ring
    _ = _ := by rw [hrecip]; ring

/-- Negative derivative `\zeta'(r) < 0` whenever the Euler--Lagrange residual vanishes at `r` and
either `\rho(r) > 0` or `m(r) > 0`. -/
theorem deriv_polytropicZeta_neg_of_eulerLagrangeResidual_eq_zero {α σ R r ζ' : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_nn : ∀ s ∈ Set.Icc 0 R, 0 ≤ ρ s) (hr : r ∈ Set.Ioo 0 R)
    (hcomp : compactnessRatio (massFunction ρ) r < 1)
    (hζ : HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s)) ζ' r)
    (hl : eulerLagrangeResidual α σ ρ r = 0)
    (hpos : 0 < ρ r ∨ 0 < massFunction ρ r) :
    ζ' < 0 := by
  have hG : IsCutoffConvexProfile α (polytropicG α σ) := isCutoffConvexProfile_polytropicG hα hσ
  have heq := eulerLagrangeResidual_eq hα hσ hρ hρ_nn hr hcomp hζ
  rw [hl] at heq
  have hc_pos : 0 < 1 - compactnessRatio (massFunction ρ) r := sub_pos.2 hcomp
  have hsqrt_ne : (Real.sqrt (1 - compactnessRatio (massFunction ρ) r))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 hc_pos).ne'
  have hinner : -casimirKappa σ * ζ' +
      casimirKappa σ * (massFunction ρ r / r ^ 2) *
        (1 - compactnessRatio (massFunction ρ) r)⁻¹ * polytropicZeta α σ (ρ r) -
      r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
        polytropicG α σ (-polytropicZeta α σ (ρ r)) = 0 :=
    (mul_eq_zero.1 heq.symm).resolve_left hsqrt_ne
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hm_nn : 0 ≤ massFunction ρ r := massFunction_nonneg_of_nonneg hρ_nn ⟨hr.1.le, hr.2.le⟩
  have hρr_nn : 0 ≤ ρ r := hρ_nn r ⟨hr.1.le, hr.2.le⟩
  have hζ_neg : polytropicZeta α σ (ρ r) < 0 := by
    rw [polytropicZeta_eq_neg_polytropicGDerivInv hα hσ hρr_nn, polytropicGDerivInv_def]
    have hs_nn : 0 ≤ 4 * Real.pi * casimirKappa σ * ρ r := by positivity
    have hmem := cutoffDerivInv_mem_Ioc hG (neg_nonpos.2 hs_nn)
    linarith [hmem.1]
  have hG_nn : 0 ≤ polytropicG α σ (-polytropicZeta α σ (ρ r)) :=
    hG.nonneg_of_pos (neg_pos.2 hζ_neg)
  have hterm1_nonpos : casimirKappa σ * (massFunction ρ r / r ^ 2) *
      (1 - compactnessRatio (massFunction ρ) r)⁻¹ * polytropicZeta α σ (ρ r) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hk_pos.le (div_nonneg hm_nn (sq_nonneg r))) (inv_pos.2 hc_pos).le)
      hζ_neg.le
  have hterm2_nn : 0 ≤ r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
      polytropicG α σ (-polytropicZeta α σ (ρ r)) :=
    mul_nonneg (mul_nonneg hr.1.le (inv_pos.2 hc_pos).le) hG_nn
  have hκζ'_neg : casimirKappa σ * ζ' < 0 := by
    rcases hpos with hρ_pos | hm_pos
    · have hs_pos : 0 < 4 * Real.pi * casimirKappa σ * ρ r :=
        mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hk_pos) hρ_pos
      have hmem : -polytropicZeta α σ (ρ r) ∈ Set.Ioo 0 α := by
        rw [polytropicZeta_eq_neg_polytropicGDerivInv hα hσ hρ_pos.le, neg_neg,
          polytropicGDerivInv_def]
        exact cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs_pos)
      have hG_pos : 0 < polytropicG α σ (-polytropicZeta α σ (ρ r)) :=
        polytropicG_pos hα (by linarith) hmem
      have hterm2_pos : 0 < r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r)) :=
        mul_pos (mul_pos hr.1 (inv_pos.2 hc_pos)) hG_pos
      linarith
    · have hterm1_neg : casimirKappa σ * (massFunction ρ r / r ^ 2) *
          (1 - compactnessRatio (massFunction ρ) r)⁻¹ * polytropicZeta α σ (ρ r) < 0 :=
        mul_neg_of_pos_of_neg
          (mul_pos (mul_pos hk_pos (div_pos hm_pos (sq_pos_of_pos hr.1))) (inv_pos.2 hc_pos)) hζ_neg
      linarith
  nlinarith

/-- Strict decrease of a positive solution `\rho` on any subinterval `I \subseteq (0, R)` where
the Euler--Lagrange residual `l(r)` vanishes. -/
theorem strictAntiOn_of_eulerLagrangeResidual_eq_zero {α σ R : ℝ} {ρ : ℝ → ℝ} {I : Set ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_nn : ∀ s ∈ Set.Icc 0 R, 0 ≤ ρ s)
    (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioo 0 R)
    (hρ_pos : ∀ r ∈ I, 0 < ρ r)
    (hcomp : ∀ r ∈ I, compactnessRatio (massFunction ρ) r < 1)
    (hdiff : DifferentiableOn ℝ (fun s ↦ polytropicZeta α σ (ρ s)) (interior I))
    (hl : ∀ r ∈ interior I, eulerLagrangeResidual α σ ρ r = 0) :
    StrictAntiOn ρ I := by
  have hG : IsCutoffConvexProfile α (polytropicG α σ) := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < 4 * Real.pi * casimirKappa σ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by linarith))
  have hζ_cont : ContinuousOn (fun s ↦ polytropicZeta α σ (ρ s)) I := by
    have hcont_inv : ContinuousOn
        (fun s ↦ -polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ s))) I := by
      rw [polytropicGDerivInv_def]
      refine ((continuousOn_cutoffDerivInv hG).comp
        ((continuousOn_const.mul (hρ.mono (hI_sub.trans Ioo_subset_Icc_self))).neg)
        fun s hs ↦ neg_nonpos.2 (mul_nonneg hk_pos.le (hρ_pos s hs).le)).neg
    exact hcont_inv.congr fun s hs ↦
      polytropicZeta_eq_neg_polytropicGDerivInv hα hσ (hρ_pos s hs).le
  have hζ_anti : StrictAntiOn (fun s ↦ polytropicZeta α σ (ρ s)) I := by
    refine strictAntiOn_of_deriv_neg hI_conv hζ_cont fun r hr ↦ ?_
    have hrI : r ∈ I := interior_subset hr
    have hhas : HasDerivAt (fun s ↦ polytropicZeta α σ (ρ s))
        (deriv (fun s ↦ polytropicZeta α σ (ρ s)) r) r :=
      (hdiff.differentiableAt (isOpen_interior.mem_nhds hr)).hasDerivAt
    exact deriv_polytropicZeta_neg_of_eulerLagrangeResidual_eq_zero hα hσ hρ hρ_nn
      (hI_sub hrI) (hcomp r hrI) hhas (hl r hr) (Or.inl (hρ_pos r hrI))
  intro r₁ hr₁ r₂ hr₂ hlt
  have hζ_lt : polytropicZeta α σ (ρ r₂) < polytropicZeta α σ (ρ r₁) := hζ_anti hr₁ hr₂ hlt
  by_contra! hle
  have hmono : polytropicZeta α σ (ρ r₁) ≤ polytropicZeta α σ (ρ r₂) := by
    rw [polytropicZeta_def, polytropicZeta_def, polytropicCalG_def]
    exact (strictMonoOn_derivWithin_cutoffCalG hG).monotoneOn
      (mul_nonneg hk_pos.le (hρ_pos r₁ hr₁).le) (mul_nonneg hk_pos.le (hρ_pos r₂ hr₂).le)
      (mul_le_mul_of_nonneg_left hle hk_pos.le)
  linarith

/-- Vacuum sharpness sanity check: for the constant vacuum profile `\rho \equiv 0`, the
Euler--Lagrange residual vanishes identically for every `r`, confirming that strict decrease
for solutions of `l(r) = 0` requires a non-vacuum hypothesis. -/
theorem eulerLagrangeResidual_zero_eq_zero {α σ r : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    eulerLagrangeResidual α σ 0 r = 0 := by
  have hG : IsCutoffConvexProfile α (polytropicG α σ) := isCutoffConvexProfile_polytropicG hα hσ
  have hm0 : massFunction 0 = fun _ ↦ 0 := funext massFunction_zero_fun
  have hmom_const : eulerLagrangeMomentum α σ (massFunction 0) = fun _ ↦ α := by
    ext s
    rw [eulerLagrangeMomentum_def, hm0, show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl,
      compactnessRatio_zero_fun, sub_zero, Real.sqrt_one, inv_one, one_mul,
      show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl, deriv_const', zero_div, mul_zero, neg_zero,
      polytropicGDerivInv_def, cutoffDerivInv_of_nonneg (G := polytropicG α σ) le_rfl]
  rw [eulerLagrangeResidual_def, hmom_const, deriv_const, mul_zero, zero_add, hm0, deriv_const',
    zero_div, mul_zero, mul_zero, polytropicCalG_def, cutoffCalG_zero hG,
    mul_zero]

end EulerLagrangeResidual

end Papers.arxiv_2202_01835
