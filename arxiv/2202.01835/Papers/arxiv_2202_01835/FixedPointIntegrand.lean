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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Fixed-Point Integrand Regularity, Growth, and Lipschitz Estimates

This module formalizes the fixed-point integrand `I_\rho(r)` for the Volterra integral formulation
of the radial Euler--Lagrange equation, establishing its continuity, positivity, `C^1` regularity
and strict decrease of solutions, explicit growth bounds (`c_9`), and local and uniform Lipschitz
estimates (`c_{10}`, `\hat{C}`, `\bar{C}`) from Håkan Andréasson and Markus Kunze, *Static
solutions to the spherically symmetric Einstein-Vlasov system: a particle-number-Casimir approach*
(arXiv:2202.01835). All results are proved under standard Lean axioms.

## Main declarations

- **Fixed-point integrand and equation**: `fixedPointIntegrand`, `IsFixedPointSol`,
  `continuousOn_fixedPointIntegrand_of_nonneg`, `continuousOn_fixedPointIntegrand`,
  `fixedPointIntegrand_nonneg`, `fixedPointIntegrand_pos`.
- **Differentiability and monotonicity of solutions**: `hasDerivWithinAt_of_isFixedPointSol`,
  `contDiffOn_of_isFixedPointSol`, `derivWithin_neg_of_isFixedPointSol`,
  `strictAntiOn_of_isFixedPointSol`.
- **Growth and Lipschitz estimates**: `constC9`, `fixedPointIntegrand_le_of_delta`,
  `fixedPointIntegrand_le_c9`, `constC10`, `constCHat`,
  `abs_fixedPointIntegrand_sub_le_of_delta`, `abs_fixedPointIntegrand_sub_le`,
  `constCBar`, `abs_fixedPointIntegrand_sub_le_cBar`.

## Source correspondence

- Section 4 (--, , lines 594--840):
  `fixedPointIntegrand`, `IsFixedPointSol`, `continuousOn_fixedPointIntegrand`,
  `fixedPointIntegrand_pos`, `hasDerivWithinAt_of_isFixedPointSol`,
  `contDiffOn_of_isFixedPointSol`, `derivWithin_neg_of_isFixedPointSol`,
  `strictAntiOn_of_isFixedPointSol`, `constC9`, `fixedPointIntegrand_le_c9`, `constC10`,
  `constCHat`, `abs_fixedPointIntegrand_sub_le_of_delta`, `abs_fixedPointIntegrand_sub_le`,
  `constCBar`, `abs_fixedPointIntegrand_sub_le_cBar`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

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


section FixedPointIntegrand

/-- The Volterra fixed-point integrand `I_\rho(r)`, with `m(r)/r^2` and `2 m(r)/r` explicitly
guarded to vanish at `r = 0`. -/
noncomputable def fixedPointIntegrand (α σ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)) *
    (casimirKappa σ * (if r = 0 then 0 else massFunction ρ r / r ^ 2) *
      (1 - compactnessRatio (massFunction ρ) r)⁻¹ * (-polytropicZeta α σ (ρ r)) +
    r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
      polytropicG α σ (-polytropicZeta α σ (ρ r)))

theorem fixedPointIntegrand_def (α σ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    fixedPointIntegrand α σ ρ r =
      deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)) *
        (casimirKappa σ * (if r = 0 then 0 else massFunction ρ r / r ^ 2) *
          (1 - compactnessRatio (massFunction ρ) r)⁻¹ * (-polytropicZeta α σ (ρ r)) +
        r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
          polytropicG α σ (-polytropicZeta α σ (ρ r))) := (rfl)

@[simp, grind =] theorem fixedPointIntegrand_zero (α σ : ℝ) (ρ : ℝ → ℝ) :
    fixedPointIntegrand α σ ρ 0 = 0 := by
  simp [fixedPointIntegrand_def]

/-- Predicate asserting that `\rho` solves the Volterra fixed-point equation on `[0, R]` with
central density `\eta`. -/
def IsFixedPointSol (α σ η R : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ r ∈ Set.Icc 0 R,
    ρ r = η - (1 / (4 * Real.pi * casimirKappa σ ^ 2)) *
      ∫ s in (0 : ℝ)..r, fixedPointIntegrand α σ ρ s

theorem isFixedPointSol_def (α σ η R : ℝ) (ρ : ℝ → ℝ) :
    IsFixedPointSol α σ η R ρ ↔
      ∀ r ∈ Set.Icc 0 R,
        ρ r = η - (1 / (4 * Real.pi * casimirKappa σ ^ 2)) *
          ∫ s in (0 : ℝ)..r, fixedPointIntegrand α σ ρ s := Iff.rfl

@[simp] theorem isFixedPointSol_iff (α σ η R : ℝ) (ρ : ℝ → ℝ) :
    IsFixedPointSol α σ η R ρ ↔
      ∀ r ∈ Set.Icc 0 R,
        ρ r = η - (1 / (4 * Real.pi * casimirKappa σ ^ 2)) *
          ∫ s in (0 : ℝ)..r, fixedPointIntegrand α σ ρ s := Iff.rfl

private lemma continuousOn_massFunction_div_sq_Icc {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) :
    ContinuousOn (fun s ↦ if s = 0 then 0 else massFunction ρ s / s ^ 2) (Set.Icc 0 R) := by
  have hcl := continuousOn_clamp_Ici hR.le hρ
  have hcont_ext : ContinuousOn
      (fun s ↦ if s = 0 then 0 else massFunction (fun t ↦ ρ (min t R)) s / s ^ 2)
      (Set.Icc 0 R) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · have hlim := (tendsto_massFunction_div_sq_nhdsGE_zero hcl).mono_left
        (nhdsWithin_mono 0 (Icc_subset_Ici_self : Set.Icc (0 : ℝ) R ⊆ Set.Ici 0))
      simpa only [ContinuousWithinAt, ↓reduceIte] using hlim
    · have hcont_at : ContinuousAt (fun s ↦ massFunction (fun t ↦ ρ (min t R)) s / s ^ 2) r :=
        ((hasDerivAt_massFunction hcl hr_pos).continuousAt).div
          (continuous_pow 2).continuousAt (pow_ne_zero 2 hr_pos.ne')
      refine (hcont_at.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hr_pos] with s (hs : 0 < s)
      simp only [hs.ne', ↓reduceIte]
  refine hcont_ext.congr fun s hs ↦ ?_
  dsimp only; split_ifs with h0
  · rfl
  · rw [massFunction_congr_clamp hs]

private lemma continuousOn_compactnessRatio_Icc {ρ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) :
    ContinuousOn (compactnessRatio (massFunction ρ)) (Set.Icc 0 R) := by
  have hcont := (contDiffOn_compactnessRatio (continuousOn_clamp_Ici hR.le hρ)).continuousOn.mono
    (Icc_subset_Ici_self : Set.Icc (0 : ℝ) R ⊆ Set.Ici 0)
  refine hcont.congr fun s hs ↦ ?_
  rw [compactnessRatio_def, compactnessRatio_def, massFunction_congr_clamp hs]

private lemma neg_polytropicZeta_mem_Ioc {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hx : 0 ≤ x) :
    -polytropicZeta α σ x ∈ Set.Ioc 0 α := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hs_nn : 0 ≤ 4 * Real.pi * casimirKappa σ * x := by positivity
  rw [polytropicZeta_eq_neg_polytropicGDerivInv hα hσ hx, neg_neg, polytropicGDerivInv_def]
  exact cutoffDerivInv_mem_Ioc hG (neg_nonpos.2 hs_nn)

private lemma neg_polytropicZeta_mem_Ioo {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hx : 0 < x) :
    -polytropicZeta α σ x ∈ Set.Ioo 0 α := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hs_pos : 0 < 4 * Real.pi * casimirKappa σ * x := by positivity
  rw [polytropicZeta_eq_neg_polytropicGDerivInv hα hσ hx.le, neg_neg, polytropicGDerivInv_def]
  exact cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs_pos)

/-- Continuity of `fixedPointIntegrand \alpha \sigma \rho` on `[0, R]` for any nonnegative
continuous `\rho` on `[0, R]` with `2 m(r)/r < 1`. -/
theorem continuousOn_fixedPointIntegrand_of_nonneg {α σ R : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < R) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_nn : ∀ r ∈ Set.Icc 0 R, 0 ≤ ρ r)
    (hcomp : ∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) r < 1) :
    ContinuousOn (fixedPointIntegrand α σ ρ) (Set.Icc 0 R) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < 4 * Real.pi * casimirKappa σ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by linarith))
  have hnegζ_cont : ContinuousOn (fun r ↦ -polytropicZeta α σ (ρ r)) (Set.Icc 0 R) := by
    have hcont_inv : ContinuousOn
        (fun r ↦ polytropicGDerivInv α σ (-(4 * Real.pi * casimirKappa σ * ρ r)))
        (Set.Icc 0 R) := by
      rw [polytropicGDerivInv_def]
      exact (continuousOn_cutoffDerivInv hG).comp
        ((continuousOn_const.mul hρ).neg) fun r hr ↦
          neg_nonpos.2 (mul_nonneg hk_pos.le (hρ_nn r hr))
    exact hcont_inv.congr fun r hr ↦ by
      rw [polytropicZeta_eq_neg_polytropicGDerivInv hα hσ (hρ_nn r hr), neg_neg]
  have hmaps_pos : Set.MapsTo (fun r ↦ -polytropicZeta α σ (ρ r)) (Set.Icc 0 R) (Set.Ioi 0) :=
    fun r hr ↦ (neg_polytropicZeta_mem_Ioc hα hσ (hρ_nn r hr)).1
  have hG'' : ContinuousOn (fun r ↦ deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)))
      (Set.Icc 0 R) :=
    (continuousOn_deriv2_polytropicG_Ioi hα hσ).comp hnegζ_cont hmaps_pos
  have hG : ContinuousOn (fun r ↦ polytropicG α σ (-polytropicZeta α σ (ρ r))) (Set.Icc 0 R) :=
    (continuousOn_polytropicG_Ioi hα (by linarith)).comp hnegζ_cont hmaps_pos
  have hinv : ContinuousOn (fun r ↦ (1 - compactnessRatio (massFunction ρ) r)⁻¹) (Set.Icc 0 R) :=
    (continuousOn_const.sub (continuousOn_compactnessRatio_Icc hR hρ)).inv₀
      fun r hr ↦ (sub_pos.2 (hcomp r hr)).ne'
  have hdiv := continuousOn_massFunction_div_sq_Icc hR hρ
  refine (hG''.mul (((((continuousOn_const (c := casimirKappa σ)).mul hdiv).mul hinv).mul
    hnegζ_cont).add ((continuousOn_id.mul hinv).mul hG))).congr fun r _ ↦ ?_
  rw [fixedPointIntegrand_def]; rfl

/-- Continuity of `fixedPointIntegrand \alpha \sigma \rho` on `[0, R]` for positive `\rho`. -/
theorem continuousOn_fixedPointIntegrand {α σ R : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < R) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_pos : ∀ r ∈ Set.Icc 0 R, 0 < ρ r)
    (hcomp : ∀ r ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) r < 1) :
    ContinuousOn (fixedPointIntegrand α σ ρ) (Set.Icc 0 R) :=
  continuousOn_fixedPointIntegrand_of_nonneg hα hσ hR hρ (fun r hr ↦ (hρ_pos r hr).le) hcomp

/-- Nonnegativity of `fixedPointIntegrand \alpha \sigma \rho r` whenever `r \ge 0`, `\rho(r) \ge 0`,
`m(r) \ge 0`, and `2 m(r)/r < 1`. -/
theorem fixedPointIntegrand_nonneg {α σ r : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hr : 0 ≤ r) (hρ : 0 ≤ ρ r) (hm : 0 ≤ massFunction ρ r)
    (hcomp : compactnessRatio (massFunction ρ) r < 1) :
    0 ≤ fixedPointIntegrand α σ ρ r := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hmem := neg_polytropicZeta_mem_Ioc hα hσ hρ
  have hG''_nn : 0 ≤ deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)) := by
    rcases eq_or_lt_of_le hmem.2 with heq | hlt
    · rw [heq]
      have hα_mem : α ∈ Set.Icc (α / Real.sqrt 2) α := by
        refine ⟨div_le_self hα.le ?_, le_rfl⟩
        rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
      have hlo := (deriv2_polytropicG_bounds_near hα hσ hα_mem).1
      rw [sub_self, Real.zero_rpow (by positivity : (1 / 2 + σ : ℝ) ≠ 0), mul_zero, mul_zero] at hlo
      exact hlo
    · exact (hG.deriv2_pos_of_mem_Ioo ⟨hmem.1, hlt⟩).le
  have hG_nn : 0 ≤ polytropicG α σ (-polytropicZeta α σ (ρ r)) := hG.nonneg_of_pos hmem.1
  have hk_nn : 0 ≤ casimirKappa σ := (casimirKappa_pos (by linarith)).le
  have hinv_nn : 0 ≤ (1 - compactnessRatio (massFunction ρ) r)⁻¹ := (inv_pos.2 (sub_pos.2 hcomp)).le
  have hdiv_nn : 0 ≤ if r = 0 then 0 else massFunction ρ r / r ^ 2 := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg hm (sq_nonneg r)
  rw [fixedPointIntegrand_def]
  exact mul_nonneg hG''_nn (add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hk_nn hdiv_nn) hinv_nn) hmem.1.le)
    (mul_nonneg (mul_nonneg hr hinv_nn) hG_nn))

/-- Strict positivity `I_\rho(r) > 0` for `r \in (0, R]` along positive sub-horizon densities. -/
theorem fixedPointIntegrand_pos {α σ R r : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hρ_pos : ∀ s ∈ Set.Icc 0 R, 0 < ρ s)
    (hcomp : compactnessRatio (massFunction ρ) r < 1) (hr : r ∈ Set.Ioc 0 R) :
    0 < fixedPointIntegrand α σ ρ r := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hr_mem : r ∈ Set.Icc 0 R := ⟨hr.1.le, hr.2⟩
  have hmem := neg_polytropicZeta_mem_Ioo hα hσ (hρ_pos r hr_mem)
  have hG''_pos : 0 < deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)) :=
    hG.deriv2_pos_of_mem_Ioo hmem
  have hG_pos : 0 < polytropicG α σ (-polytropicZeta α σ (ρ r)) :=
    polytropicG_pos hα (by linarith) hmem
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hm_nn : 0 ≤ massFunction ρ r :=
    massFunction_nonneg_of_nonneg (fun s hs ↦ (hρ_pos s hs).le) hr_mem
  have hinv_pos : 0 < (1 - compactnessRatio (massFunction ρ) r)⁻¹ := inv_pos.2 (sub_pos.2 hcomp)
  rw [fixedPointIntegrand_def]
  refine mul_pos hG''_pos (add_pos_of_nonneg_of_pos ?_ (mul_pos (mul_pos hr.1 hinv_pos) hG_pos))
  simp only [hr.1.ne', ↓reduceIte]
  exact mul_nonneg (mul_nonneg (mul_nonneg hk_pos.le (div_nonneg hm_nn (sq_nonneg r))) hinv_pos.le)
    hmem.1.le

private lemma contDiffOn_and_hasDerivWithinAt_Icc {F g : ℝ → ℝ} {R : ℝ} (c : ℝ) (hR : 0 ≤ R)
    (hg : ContinuousOn g (Set.Icc 0 R))
    (hF : ∀ r ∈ Set.Icc 0 R, F r = c + ∫ s in (0 : ℝ)..r, g s) :
    ContDiffOn ℝ 1 F (Set.Icc 0 R) ∧
      ∀ r ∈ Set.Icc 0 R, HasDerivWithinAt F (g r) (Set.Icc 0 R) r := by
  let G : ℝ → ℝ := fun s ↦ g (max 0 (min s R))
  have hG : Continuous G := hg.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const)) fun s ↦
      ⟨le_max_left 0 _, max_le hR (min_le_right s R)⟩
  have hd : ∀ r : ℝ, HasDerivAt (fun x ↦ c + ∫ s in (0 : ℝ)..x, G s) (G r) r := fun r ↦ by
    simpa only [zero_add] using
      (intervalIntegral.integral_hasStrictDerivAt_right (hG.intervalIntegrable 0 r)
        (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt).hasDerivAt.const_add c
  have heq : ∀ r ∈ Set.Icc 0 R, F r = c + ∫ s in (0 : ℝ)..r, G s := fun r hr ↦ by
    rw [hF r hr]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr.1] at hs
    dsimp only [G]; rw [min_eq_left (hs.2.trans hr.2), max_eq_right hs.1]
  have hc1 : ContDiff ℝ 1 (fun x ↦ c + ∫ s in (0 : ℝ)..x, G s) :=
    contDiff_one_iff_deriv.2 ⟨fun r ↦ (hd r).differentiableAt,
      by rwa [funext fun r ↦ (hd r).deriv]⟩
  refine ⟨hc1.contDiffOn.congr heq, fun r hr ↦ ?_⟩
  have hdr := (hd r).hasDerivWithinAt (s := Set.Icc 0 R)
  dsimp only [G] at hdr; rw [min_eq_left hr.2, max_eq_right hr.1] at hdr
  exact hdr.congr heq (heq r hr)

/-- Within-set derivative `\rho'(r) = -(4 \pi \kappa^2)^{-1} I_\rho(r)` on `[0, R]` for any
continuous positive solution of the Volterra fixed-point equation. -/
theorem hasDerivWithinAt_of_isFixedPointSol {α σ η R r : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < R) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_pos : ∀ s ∈ Set.Icc 0 R, 0 < ρ s)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s < 1)
    (hsol : IsFixedPointSol α σ η R ρ) (hr : r ∈ Set.Icc 0 R) :
    HasDerivWithinAt ρ
      (-(1 / (4 * Real.pi * casimirKappa σ ^ 2)) * fixedPointIntegrand α σ ρ r)
      (Set.Icc 0 R) r := by
  have hg : ContinuousOn
      (fun s ↦ -(1 / (4 * Real.pi * casimirKappa σ ^ 2)) * fixedPointIntegrand α σ ρ s)
      (Set.Icc 0 R) :=
    continuousOn_const.mul (continuousOn_fixedPointIntegrand hα hσ hR hρ hρ_pos hcomp)
  refine (contDiffOn_and_hasDerivWithinAt_Icc η hR.le hg fun x hx ↦ ?_).2 r hr
  rw [hsol x hx, intervalIntegral.integral_const_mul]; ring

/-- `C^1([0, R])` regularity of a continuous positive fixed-point solution. -/
theorem contDiffOn_of_isFixedPointSol {α σ η R : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < R) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_pos : ∀ s ∈ Set.Icc 0 R, 0 < ρ s)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s < 1)
    (hsol : IsFixedPointSol α σ η R ρ) :
    ContDiffOn ℝ 1 ρ (Set.Icc 0 R) := by
  have hg : ContinuousOn
      (fun s ↦ -(1 / (4 * Real.pi * casimirKappa σ ^ 2)) * fixedPointIntegrand α σ ρ s)
      (Set.Icc 0 R) :=
    continuousOn_const.mul (continuousOn_fixedPointIntegrand hα hσ hR hρ hρ_pos hcomp)
  refine (contDiffOn_and_hasDerivWithinAt_Icc η hR.le hg fun x hx ↦ ?_).1
  rw [hsol x hx, intervalIntegral.integral_const_mul]; ring

/-- Strictly negative derivative `\rho'(r) < 0` on `(0, R]` for a continuous positive fixed-point
solution. -/
theorem derivWithin_neg_of_isFixedPointSol {α σ η R r : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < R) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_pos : ∀ s ∈ Set.Icc 0 R, 0 < ρ s)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s < 1)
    (hsol : IsFixedPointSol α σ η R ρ) (hr : r ∈ Set.Ioc 0 R) :
    derivWithin ρ (Set.Icc 0 R) r < 0 := by
  have hr_mem : r ∈ Set.Icc 0 R := ⟨hr.1.le, hr.2⟩
  rw [(hasDerivWithinAt_of_isFixedPointSol hα hσ hR hρ hρ_pos hcomp hsol hr_mem).derivWithin
    (uniqueDiffOn_Icc hR r hr_mem)]
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hI_pos := fixedPointIntegrand_pos hα hσ hρ_pos (hcomp r hr_mem) hr
  have hc_pos : 0 < 1 / (4 * Real.pi * casimirKappa σ ^ 2) := by positivity
  nlinarith

/-- Strict decrease of any continuous positive fixed-point solution on `[0, R]`. -/
theorem strictAntiOn_of_isFixedPointSol {α σ η R : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hR : 0 < R) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_pos : ∀ s ∈ Set.Icc 0 R, 0 < ρ s)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s < 1)
    (hsol : IsFixedPointSol α σ η R ρ) :
    StrictAntiOn ρ (Set.Icc 0 R) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 R) hρ fun r hr ↦ ?_
  rw [interior_Icc] at hr
  have hd := (hasDerivWithinAt_of_isFixedPointSol hα hσ hR hρ hρ_pos hcomp hsol
    ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  rw [hd.deriv]
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hI_pos := fixedPointIntegrand_pos hα hσ hρ_pos (hcomp r ⟨hr.1.le, hr.2.le⟩) ⟨hr.1, hr.2.le⟩
  have hc_pos : 0 < 1 / (4 * Real.pi * casimirKappa σ ^ 2) := by positivity
  nlinarith

/-- Growth constant `c_9(\sigma) = \max\{(8\pi/3)\kappa c_8, 2 c_8^2\}` for `I_\rho`. -/
noncomputable def constC9 (σ : ℝ) : ℝ :=
  max ((8 * Real.pi / 3) * casimirKappa σ * constC8 σ) (2 * constC8 σ ^ 2)

theorem constC9_def (σ : ℝ) :
    constC9 σ = max ((8 * Real.pi / 3) * casimirKappa σ * constC8 σ) (2 * constC8 σ ^ 2) := (rfl)

theorem constC9_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC9 σ := by
  rw [constC9_def]
  have hc8 := constC8_pos hσ
  exact lt_of_lt_of_le (by positivity : 0 < 2 * constC8 σ ^ 2) (le_max_right _ _)

private lemma massFunction_le_cubic {ρ : ℝ → ℝ} {η R r : ℝ}
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hρ_le : ∀ s ∈ Set.Icc 0 R, ρ s ≤ η)
    (hr : r ∈ Set.Icc 0 R) :
    massFunction ρ r ≤ (4 * Real.pi / 3) * η * r ^ 3 := by
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ s) volume 0 r :=
    (((continuousOn_pow 2).mul hρ).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * η) volume 0 r :=
    ((continuous_pow 2).mul continuous_const).intervalIntegrable 0 r
  have hint_le : ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s ≤ ∫ s in (0 : ℝ)..r, s ^ 2 * η :=
    intervalIntegral.integral_mono_on hr.1 hi1 hi2 fun s hs ↦
      mul_le_mul_of_nonneg_left (hρ_le s ⟨hs.1, hs.2.trans hr.2⟩) (sq_nonneg s)
  have heval : ∫ s in (0 : ℝ)..r, s ^ 2 * η = η * (r ^ 3 / 3) := by
    rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num; ring
  rw [massFunction_def]
  have hmul := mul_le_mul_of_nonneg_left (hint_le.trans_eq heval) (by positivity : 0 ≤ 4 * Real.pi)
  linarith

private lemma massFunction_div_sq_le {ρ : ℝ → ℝ} {η R r : ℝ}
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hρ_le : ∀ s ∈ Set.Icc 0 R, ρ s ≤ η)
    (hr : r ∈ Set.Icc 0 R) :
    (if r = 0 then 0 else massFunction ρ r / r ^ 2) ≤ (4 * Real.pi / 3) * η * r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp
  · simp only [hr_pos.ne', ↓reduceIte]
    rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
    have hm := massFunction_le_cubic hρ hρ_le hr
    nlinarith [show r ^ 3 = r * r ^ 2 by ring]

/-- General `\delta`-parameterized growth bound on `fixedPointIntegrand \alpha \sigma \rho r`
when `2 m(r)/r \le 1 - \delta` (`0 < \delta`). -/
theorem fixedPointIntegrand_le_of_delta {α σ η R δ r : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hδ : 0 < δ) (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_bd : ∀ s ∈ Set.Icc 0 R, 0 ≤ ρ s ∧ ρ s ≤ η)
    (hcomp : compactnessRatio (massFunction ρ) r ≤ 1 - δ) (hr : r ∈ Set.Icc 0 R) :
    fixedPointIntegrand α σ ρ r ≤
      (2 * δ)⁻¹ * constC9 σ *
        (α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ)) + η ^ 2) * R := by
  have hR_nn : 0 ≤ R := hr.1.trans hr.2
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hc8_pos : 0 < constC8 σ := constC8_pos hσ
  have hinv_le : (1 - compactnessRatio (massFunction ρ) r)⁻¹ ≤ δ⁻¹ :=
    inv_anti₀ hδ (by linarith)
  have hinv_nn : 0 ≤ (1 - compactnessRatio (massFunction ρ) r)⁻¹ :=
    (inv_pos.2 (by linarith : 0 < 1 - compactnessRatio (massFunction ρ) r)).le
  have hρr_mem : ρ r ∈ Set.Icc 0 (etaThreshold α σ) := ⟨(hρ_bd r hr).1, (hρ_bd r hr).2.trans hη_le⟩
  have hnegζ_mem := neg_polytropicZeta_mem_Icc hα hσ hρr_mem
  have hnegζ_pos : 0 ≤ -polytropicZeta α σ (ρ r) :=
    (div_pos hα (Real.sqrt_pos.2 zero_lt_two)).le.trans hnegζ_mem.1
  have hG''_bd := deriv2_polytropicG_neg_polytropicZeta_bounds hα hσ hρr_mem
  have hG''_nn : 0 ≤ deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)) :=
    (mul_nonneg (mul_nonneg (constC7_pos hσ).le (by positivity))
      (Real.rpow_nonneg (hρ_bd r hr).1 _)).trans hG''_bd.1
  have hG''_le : deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)) ≤
      constC8 σ * α ^ (-(3 / (3 + 2 * σ))) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) :=
    hG''_bd.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hρ_bd r hr).1 (hρ_bd r hr).2 (by positivity)) (by positivity))
  have hG_bd := polytropicG_neg_polytropicZeta_bounds hα hσ hρr_mem
  have hG_nn : 0 ≤ polytropicG α σ (-polytropicZeta α σ (ρ r)) :=
    (mul_nonneg (mul_nonneg (constC7_pos hσ).le (by positivity))
      (Real.rpow_nonneg (hρ_bd r hr).1 _)).trans hG_bd.1
  have hG_le : polytropicG α σ (-polytropicZeta α σ (ρ r)) ≤
      constC8 σ * α ^ (3 / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)) :=
    hG_bd.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hρ_bd r hr).1 (hρ_bd r hr).2 (by positivity)) (by positivity))
  have hdiv_le : (if r = 0 then 0 else massFunction ρ r / r ^ 2) ≤ (4 * Real.pi / 3) * η * R :=
    (massFunction_div_sq_le hρ (fun s hs ↦ (hρ_bd s hs).2) hr).trans
      (mul_le_mul_of_nonneg_left hr.2 (by positivity))
  have hm_nn : 0 ≤ massFunction ρ r :=
    massFunction_nonneg_of_nonneg (fun s hs ↦ (hρ_bd s hs).1) hr
  have hdiv_nn : 0 ≤ if r = 0 then 0 else massFunction ρ r / r ^ 2 := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg hm_nn (sq_nonneg r)
  have hα_exp1 : α ^ (-(3 / (3 + 2 * σ))) * α = α ^ (2 * σ / (3 + 2 * σ)) := by
    rw [← Real.rpow_add_one hα.ne']; congr 1; field_simp; ring
  have hη_exp1 : η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η = η ^ (4 * (1 + σ) / (3 + 2 * σ)) := by
    rw [← Real.rpow_add_one hη.ne']; congr 1; field_simp; ring
  have hα_exp2 : α ^ (-(3 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ)) = 1 := by
    rw [← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero]
  have hη_exp2 : η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)) = η ^ 2 := by
    rw [← Real.rpow_add hη, show (1 + 2 * σ) / (3 + 2 * σ) + (5 + 2 * σ) / (3 + 2 * σ) =
      ((2 : ℕ) : ℝ) by push_cast; field_simp; ring, Real.rpow_natCast]
  have hterm1 : deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)) *
      (casimirKappa σ * (if r = 0 then 0 else massFunction ρ r / r ^ 2) *
        (1 - compactnessRatio (massFunction ρ) r)⁻¹ * (-polytropicZeta α σ (ρ r))) ≤
      (2 * δ)⁻¹ * constC9 σ *
        (α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) * R := by
    have hbracket : casimirKappa σ * (if r = 0 then 0 else massFunction ρ r / r ^ 2) *
        (1 - compactnessRatio (massFunction ρ) r)⁻¹ * (-polytropicZeta α σ (ρ r)) ≤
        casimirKappa σ * ((4 * Real.pi / 3) * η * R) * δ⁻¹ * α :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le hk_pos.le) hinv_le hinv_nn
        (by positivity)) hnegζ_mem.2 hnegζ_pos (by positivity)
    have hmul := mul_le_mul hG''_le hbracket
      (mul_nonneg (mul_nonneg (mul_nonneg hk_pos.le hdiv_nn) hinv_nn) hnegζ_pos) (by positivity)
    have hc9 : (8 * Real.pi / 3) * casimirKappa σ * constC8 σ ≤ constC9 σ := le_max_left _ _
    calc
      _ ≤ (constC8 σ * α ^ (-(3 / (3 + 2 * σ))) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) *
            (casimirKappa σ * ((4 * Real.pi / 3) * η * R) * δ⁻¹ * α) := hmul
      _ = (2 * δ)⁻¹ * ((8 * Real.pi / 3) * casimirKappa σ * constC8 σ) *
            ((α ^ (-(3 / (3 + 2 * σ))) * α) * (η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η)) * R := by
          field_simp [hδ.ne']; ring
      _ = (2 * δ)⁻¹ * ((8 * Real.pi / 3) * casimirKappa σ * constC8 σ) *
            (α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) * R := by
          rw [hα_exp1, hη_exp1]
      _ ≤ (2 * δ)⁻¹ * constC9 σ *
            (α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) * R := by
          have hfac : 0 ≤ (2 * δ)⁻¹ *
              (α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) * R := by positivity
          nlinarith
  have hterm2 : deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r)) *
      (r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
        polytropicG α σ (-polytropicZeta α σ (ρ r))) ≤
      (2 * δ)⁻¹ * constC9 σ * η ^ 2 * R := by
    have hbracket : r * (1 - compactnessRatio (massFunction ρ) r)⁻¹ *
        polytropicG α σ (-polytropicZeta α σ (ρ r)) ≤
        R * δ⁻¹ * (constC8 σ * α ^ (3 / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) :=
      mul_le_mul (mul_le_mul hr.2 hinv_le hinv_nn hR_nn) hG_le hG_nn (by positivity)
    have hmul := mul_le_mul hG''_le hbracket
      (mul_nonneg (mul_nonneg hr.1 hinv_nn) hG_nn) (by positivity)
    have hc9 : 2 * constC8 σ ^ 2 ≤ constC9 σ := le_max_right _ _
    calc
      _ ≤ (constC8 σ * α ^ (-(3 / (3 + 2 * σ))) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) *
            (R * δ⁻¹ * (constC8 σ * α ^ (3 / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)))) :=
          hmul
      _ = (2 * δ)⁻¹ * (2 * constC8 σ ^ 2) *
            ((α ^ (-(3 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ))) *
              (η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)))) * R := by
          field_simp [hδ.ne']
      _ = (2 * δ)⁻¹ * (2 * constC8 σ ^ 2) * η ^ 2 * R := by rw [hα_exp2, hη_exp2, one_mul]
      _ ≤ (2 * δ)⁻¹ * constC9 σ * η ^ 2 * R := by
          have hfac : 0 ≤ (2 * δ)⁻¹ * η ^ 2 * R := by positivity
          nlinarith
  rw [fixedPointIntegrand_def, mul_add]
  linarith

/-- Growth bound `I_\rho(r) \le c_9 (\alpha^{2\sigma/(3+2\sigma)} \eta^{4(1+\sigma)/(3+2\sigma)}
+ \eta^2) R` under `2 m(r)/r \le 1/2`. -/
theorem fixedPointIntegrand_le_c9 {α σ η R r : ℝ} {ρ : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hρ : ContinuousOn ρ (Set.Icc 0 R))
    (hρ_bd : ∀ s ∈ Set.Icc 0 R, 0 < ρ s ∧ ρ s ≤ η)
    (hcomp : compactnessRatio (massFunction ρ) r ≤ 1 / 2) (hr : r ∈ Set.Icc 0 R) :
    fixedPointIntegrand α σ ρ r ≤
      constC9 σ * (α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ)) + η ^ 2) * R := by
  have h := fixedPointIntegrand_le_of_delta (δ := 1 / 2) hα hσ hη hη_le (by norm_num) hρ
    (fun s hs ↦ ⟨(hρ_bd s hs).1.le, (hρ_bd s hs).2⟩) (by linarith) hr
  simpa using h

private lemma abs_polytropicZeta_sub_le {α σ δ η x y : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hδ : 0 < δ) (hη_le : η ≤ etaThreshold α σ) (hx : x ∈ Set.Icc δ η) (hy : y ∈ Set.Icc δ η) :
    |polytropicZeta α σ y - polytropicZeta α σ x| ≤
      constC4 σ * (4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ)) *
        α ^ (3 / (3 + 2 * σ)) * δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * |y - x| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (polytropicZeta α σ y), abs_sub_comm y]
    exact this hy hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  set c : ℝ := 4 * Real.pi * casimirKappa σ
  have hc_pos : 0 < c := by positivity
  have hη_bound : c * η ≤ 2 * constC3Star σ * α ^ σ := by
    have h1 : η ≤ constC3Star σ / (2 * Real.pi * casimirKappa σ) * α ^ σ := by
      rw [etaThreshold_def] at hη_le
      exact hη_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hα.le σ))
    have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
    refine h2.trans_eq ?_
    dsimp only [c]; field_simp [Real.pi_pos.ne', hk_pos.ne']; ring
  have hdiff_calG : ContDiffOn ℝ 1 (deriv (polytropicCalG α σ)) (Set.Ioi 0) := by
    rw [polytropicCalG_def]
    have h2 : ContDiffOn ℝ (1 + 1 : ℕ∞ω) (cutoffCalG α (polytropicG α σ)) (Set.Ioi 0) :=
      contDiffOn_cutoffCalG_Ioi hG
    exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).1 h2).2.2
  have hcx_pos : 0 < c * x := mul_pos hc_pos (lt_of_lt_of_le hδ hx.1)
  have hcy_pos : 0 < c * y := mul_pos hc_pos (lt_of_lt_of_le hδ hy.1)
  have hsub_ioi : Set.Icc (c * x) (c * y) ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le hcx_pos ht.1
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (deriv (polytropicCalG α σ))
    (deriv (deriv (polytropicCalG α σ))) (mul_lt_mul_of_pos_left hlt hc_pos)
    (hdiff_calG.continuousOn.mono hsub_ioi) fun t ht ↦
      ((hdiff_calG.differentiableOn (by simp)).differentiableAt
        (Ioi_mem_nhds (lt_trans hcx_pos ht.1))).hasDerivAt
  have ht_pos : 0 < t := lt_trans hcx_pos ht.1
  have ht_le : t ≤ 2 * constC3Star σ * α ^ σ :=
    ht.2.le.trans ((mul_le_mul_of_nonneg_left hy.2 hc_pos.le).trans hη_bound)
  have ht_ge : c * δ ≤ t := (mul_le_mul_of_nonneg_left hx.1 hc_pos.le).trans ht.1.le
  have hd2 := deriv2_polytropicCalG_bounds_c3_c4 hα hσ ⟨ht_pos, ht_le⟩
  have hc3_pos : 0 < constC3 σ := constC3_pos hσ
  have hc4_pos : 0 < constC4 σ := constC4_pos hσ
  have hd2_pos : 0 < deriv (deriv (polytropicCalG α σ)) t :=
    lt_of_lt_of_le (by positivity) hd2.1
  have hpow_le : t ^ (-((1 + 2 * σ) / (3 + 2 * σ))) ≤
      (c * δ) ^ (-((1 + 2 * σ) / (3 + 2 * σ))) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc_pos hδ) ht_ge (by
      exact neg_nonpos.2 (div_nonneg (by linarith) (by linarith)))
  have hz_x : polytropicZeta α σ x = deriv (polytropicCalG α σ) (c * x) := by
    rw [polytropicZeta_def]; exact derivWithin_of_mem_nhds (Ici_mem_nhds hcx_pos)
  have hz_y : polytropicZeta α σ y = deriv (polytropicCalG α σ) (c * y) := by
    rw [polytropicZeta_def]; exact derivWithin_of_mem_nhds (Ici_mem_nhds hcy_pos)
  have hdiff_eq : polytropicZeta α σ y - polytropicZeta α σ x =
      deriv (deriv (polytropicCalG α σ)) t * (c * (y - x)) := by
    rw [hz_x, hz_y]
    have hne : c * y - c * x ≠ 0 := sub_ne_zero.2 (mul_lt_mul_of_pos_left hlt hc_pos).ne'
    have h1 := (eq_div_iff hne).1 hslope
    linarith
  have hc_exp : c ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * c = c ^ (2 / (3 + 2 * σ)) := by
    rw [← Real.rpow_add_one hc_pos.ne']; congr 1; field_simp; ring
  rw [hdiff_eq, abs_mul, abs_of_pos hd2_pos, abs_mul, abs_of_pos hc_pos, abs_of_pos (sub_pos.2 hlt)]
  calc
    deriv (deriv (polytropicCalG α σ)) t * (c * (y - x)) ≤
        (constC4 σ * α ^ (3 / (3 + 2 * σ)) * (c * δ) ^ (-((1 + 2 * σ) / (3 + 2 * σ)))) *
          (c * (y - x)) := by
      refine mul_le_mul_of_nonneg_right
        (hd2.2.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
        (mul_nonneg hc_pos.le (sub_pos.2 hlt).le)
    _ = constC4 σ * (c ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * c) *
          α ^ (3 / (3 + 2 * σ)) * δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * (y - x) := by
        rw [Real.mul_rpow hc_pos.le hδ.le]; ring
    _ = _ := by rw [hc_exp]

private lemma abs_polytropicG_sub_le {α σ x y : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : x ∈ Set.Icc (α / Real.sqrt 2) α) (hy : y ∈ Set.Icc (α / Real.sqrt 2) α) :
    |polytropicG α σ y - polytropicG α σ x| ≤ constC2 σ * α ^ σ * |y - x| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (polytropicG α σ y), abs_sub_comm y]
    exact this hy hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)) hx.1
  have hsub : Set.Icc x y ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le hx_pos ht.1
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (polytropicG α σ)
    (deriv (polytropicG α σ)) hlt ((continuousOn_polytropicG_Ioi hα (by linarith)).mono hsub)
    fun t ht ↦ ((hasDerivAt_polytropicG hα hσ (lt_trans hx_pos ht.1)).differentiableAt).hasDerivAt
  have ht_mem : t ∈ Set.Icc (α / Real.sqrt 2) α := ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
  have hc2_pos : 0 < constC2 σ := constC2_pos hσ
  have hbd := (abs_deriv_polytropicG_bounds_c1_c2 hα hσ ht_mem).2
  have hsub_le : (α - t) ^ (3 / 2 + σ) ≤ α ^ (3 / 2 + σ) :=
    Real.rpow_le_rpow (sub_nonneg.2 ht_mem.2) (by linarith [lt_trans hx_pos ht.1]) (by linarith)
  have hα_exp : α ^ (-3 / 2 : ℝ) * α ^ (3 / 2 + σ) = α ^ σ := by
    rw [← Real.rpow_add hα]; congr 1; ring
  have hdiff_eq : polytropicG α σ y - polytropicG α σ x =
      deriv (polytropicG α σ) t * (y - x) := by
    have h1 := (eq_div_iff (sub_ne_zero.2 hlt.ne')).1 hslope; linarith
  rw [hdiff_eq, abs_mul, abs_of_pos (sub_pos.2 hlt)]
  refine mul_le_mul_of_nonneg_right ?_ (sub_pos.2 hlt).le
  calc
    |deriv (polytropicG α σ) t| ≤ constC2 σ * α ^ (-3 / 2 : ℝ) * (α - t) ^ (3 / 2 + σ) := hbd
    _ ≤ constC2 σ * α ^ (-3 / 2 : ℝ) * α ^ (3 / 2 + σ) :=
        mul_le_mul_of_nonneg_left hsub_le (by positivity)
    _ = constC2 σ * (α ^ (-3 / 2 : ℝ) * α ^ (3 / 2 + σ)) := by ring
    _ = constC2 σ * α ^ σ := by rw [hα_exp]

private lemma abs_massFunction_sub_le {ρ ρ' : ℝ → ℝ} {R r : ℝ}
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hρ' : ContinuousOn ρ' (Set.Icc 0 R))
    (hr : r ∈ Set.Icc 0 R) :
    |massFunction ρ' r - massFunction ρ r| ≤
      4 * Real.pi * r ^ 2 * ∫ s in (0 : ℝ)..r, |ρ' s - ρ s| := by
  have hi1 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ' s) volume 0 r :=
    (((continuousOn_pow 2).mul hρ').mono
      (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
  have hi2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2 * ρ s) volume 0 r :=
    (((continuousOn_pow 2).mul hρ).mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
  have hi_abs : IntervalIntegrable (fun s : ℝ ↦ |s ^ 2 * (ρ' s - ρ s)|) volume 0 r :=
    ((((continuousOn_pow 2).mul (hρ'.sub hρ)).abs).mono
      (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
  have hi_rhs : IntervalIntegrable (fun s : ℝ ↦ r ^ 2 * |ρ' s - ρ s|) volume 0 r :=
    ((continuousOn_const.mul ((hρ'.sub hρ).abs)).mono
      (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
  have hsub : massFunction ρ' r - massFunction ρ r =
      4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * (ρ' s - ρ s) := by
    rw [massFunction_def, massFunction_def, ← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have h1 : |∫ s in (0 : ℝ)..r, s ^ 2 * (ρ' s - ρ s)| ≤
      ∫ s in (0 : ℝ)..r, |s ^ 2 * (ρ' s - ρ s)| :=
    intervalIntegral.abs_integral_le_integral_abs hr.1
  have h2 : ∫ s in (0 : ℝ)..r, |s ^ 2 * (ρ' s - ρ s)| ≤ ∫ s in (0 : ℝ)..r, r ^ 2 * |ρ' s - ρ s| :=
    intervalIntegral.integral_mono_on hr.1 hi_abs hi_rhs fun s hs ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul] at h2
  calc
    4 * Real.pi * |∫ s in (0 : ℝ)..r, s ^ 2 * (ρ' s - ρ s)| ≤
        4 * Real.pi * (r ^ 2 * ∫ s in (0 : ℝ)..r, |ρ' s - ρ s|) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = 4 * Real.pi * r ^ 2 * ∫ s in (0 : ℝ)..r, |ρ' s - ρ s| := by ring

private lemma abs_integrand_sub_le_six_terms {g g' m m' a a' ζ ζ' G G' r κ : ℝ}
    (hr : 0 < r) (ha : 0 < a) (ha' : 0 < a') (ha_eq : a = 1 - 2 * m / r)
    (ha'_eq : a' = 1 - 2 * m' / r) (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hm' : 0 ≤ m')
    (hζ : 0 ≤ -ζ) (hG : 0 ≤ G) :
    |g' * (κ * (m' / r ^ 2) * a'⁻¹ * (-ζ') + r * a'⁻¹ * G') -
        g * (κ * (m / r ^ 2) * a⁻¹ * (-ζ) + r * a⁻¹ * G)| ≤
      |g' - g| * |κ * (m' / r ^ 2) * a'⁻¹ * (-ζ') + r * a'⁻¹ * G'| +
      κ * g * (m' / r ^ 2) * a'⁻¹ * |ζ' - ζ| +
      2 * κ * g * (m' / r ^ 3) * (-ζ) * (|m' - m| / (a' * a)) +
      κ * g * (-ζ) * a⁻¹ * (|m' - m| / r ^ 2) +
      g * r * a'⁻¹ * |G' - G| +
      2 * g * G * (|m' - m| / (a' * a)) := by
  have hid : g' * (κ * (m' / r ^ 2) * a'⁻¹ * (-ζ') + r * a'⁻¹ * G') -
        g * (κ * (m / r ^ 2) * a⁻¹ * (-ζ) + r * a⁻¹ * G) =
      (g' - g) * (κ * (m' / r ^ 2) * a'⁻¹ * (-ζ') + r * a'⁻¹ * G') +
      κ * g * (m' / r ^ 2) * a'⁻¹ * (ζ - ζ') +
      2 * κ * g * (m' / r ^ 3) * (-ζ) * ((m' - m) / (a' * a)) +
      κ * g * (-ζ) * a⁻¹ * ((m' - m) / r ^ 2) +
      g * r * a'⁻¹ * (G' - G) +
      2 * g * G * ((m' - m) / (a' * a)) := by
    have hdiff_inv : a'⁻¹ - a⁻¹ = 2 * (m' - m) / (r * (a' * a)) := by
      have haa' : a - a' = 2 * (m' - m) / r := by rw [ha_eq, ha'_eq]; ring
      field_simp [ha.ne', ha'.ne', hr.ne']
      have h1 : a - a' = 2 * (m' - m) / r := haa'
      have h2 := congrArg (· * r) h1
      have h3 : 2 * (m' - m) / r * r = 2 * (m' - m) := div_mul_cancel₀ _ hr.ne'
      linarith
    have h1 : g' * (κ * (m' / r ^ 2) * a'⁻¹ * (-ζ') + r * a'⁻¹ * G') -
          g * (κ * (m / r ^ 2) * a⁻¹ * (-ζ) + r * a⁻¹ * G) =
        (g' - g) * (κ * (m' / r ^ 2) * a'⁻¹ * (-ζ') + r * a'⁻¹ * G') +
        κ * g * (m' / r ^ 2) * a'⁻¹ * (ζ - ζ') +
        κ * g * (m' / r ^ 2) * (-ζ) * (a'⁻¹ - a⁻¹) +
        κ * g * (-ζ) * a⁻¹ * ((m' - m) / r ^ 2) +
        g * r * a'⁻¹ * (G' - G) +
        g * r * G * (a'⁻¹ - a⁻¹) := by ring
    rw [h1, hdiff_inv]
    field_simp [hr.ne', ha.ne', ha'.ne']
  rw [hid]
  have htri : ∀ u₁ u₂ u₃ u₄ u₅ u₆ : ℝ,
      |u₁ + u₂ + u₃ + u₄ + u₅ + u₆| ≤ |u₁| + |u₂| + |u₃| + |u₄| + |u₅| + |u₆| :=
    fun u₁ u₂ u₃ u₄ u₅ u₆ ↦ by
    linarith [abs_add_le (u₁ + u₂ + u₃ + u₄ + u₅) u₆, abs_add_le (u₁ + u₂ + u₃ + u₄) u₅,
      abs_add_le (u₁ + u₂ + u₃) u₄, abs_add_le (u₁ + u₂) u₃, abs_add_le u₁ u₂]
  refine (htri _ _ _ _ _ _).trans_eq ?_
  have hnn1 : 0 ≤ κ * g * (m' / r ^ 2) * a'⁻¹ := by positivity
  have hnn2 : 0 ≤ 2 * κ * g * (m' / r ^ 3) * (-ζ) := by positivity
  have hnn3 : 0 ≤ κ * g * (-ζ) * a⁻¹ := by positivity
  have hnn4 : 0 ≤ g * r * a'⁻¹ := by positivity
  have hnn5 : 0 ≤ 2 * g * G := by positivity
  simp only [abs_mul, abs_div, abs_of_nonneg hnn1, abs_of_nonneg hnn2, abs_of_nonneg hnn3,
    abs_of_nonneg hnn4, abs_of_nonneg hnn5, abs_of_pos (mul_pos ha' ha),
    abs_of_pos (sq_pos_of_pos hr), abs_sub_comm ζ ζ']

/-- Universal `\sigma`-dependent Lipschitz prefactor `c_{10}(\sigma) > 0` for `I_\rho`,
independent of `\alpha`, `\eta`, `R`, `\delta`, `q`, `\rho`, and `\tilde{\rho}`. -/
noncomputable def constC10 (σ : ℝ) : ℝ :=
  let kz := constC4 σ * (4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ))
  max (max (max (kz * max ((4 * Real.pi / 3) * casimirKappa σ) (constC8 σ))
                ((4 * Real.pi / 3) * casimirKappa σ * constC8 σ * kz))
           (constC8 σ * constC2 σ * kz))
      (max (max (2 * casimirKappa σ * constC8 σ * (4 * Real.pi / 3) * (4 * Real.pi))
                (4 * Real.pi * casimirKappa σ * constC8 σ))
           (8 * Real.pi * constC8 σ ^ 2))

theorem constC10_def (σ : ℝ) :
    constC10 σ =
      let kz := constC4 σ * (4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ))
      max (max (max (kz * max ((4 * Real.pi / 3) * casimirKappa σ) (constC8 σ))
                    ((4 * Real.pi / 3) * casimirKappa σ * constC8 σ * kz))
               (constC8 σ * constC2 σ * kz))
          (max (max (2 * casimirKappa σ * constC8 σ * (4 * Real.pi / 3) * (4 * Real.pi))
                    (4 * Real.pi * casimirKappa σ * constC8 σ))
               (8 * Real.pi * constC8 σ ^ 2)) := (rfl)

theorem constC10_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC10 σ := by
  rw [constC10_def]
  have hc8 := constC8_pos hσ
  have h1 : 0 < 8 * Real.pi * constC8 σ ^ 2 := by positivity
  exact lt_of_lt_of_le h1 ((le_max_right _ _).trans (le_max_right _ _))

/-- Explicit profile-dependent factor `\hat{C}(\sigma, \delta, q) > 0` for the local Lipschitz
estimate of `I_\rho`. -/
noncomputable def constCHat (σ δ q : ℝ) : ℝ :=
  max (gSecondDerivLipConst σ q) 1 *
    max (δ ^ (-(4 * (1 + σ) / (3 + 2 * σ)))) (max (δ ^ 2)⁻¹ δ⁻¹)

theorem constCHat_def (σ δ q : ℝ) :
    constCHat σ δ q =
      max (gSecondDerivLipConst σ q) 1 *
        max (δ ^ (-(4 * (1 + σ) / (3 + 2 * σ)))) (max (δ ^ 2)⁻¹ δ⁻¹) := (rfl)

theorem constCHat_pos {σ δ q : ℝ} (hδ : 0 < δ) : 0 < constCHat σ δ q := by
  rw [constCHat_def]
  have h1 : (0 : ℝ) < max (gSecondDerivLipConst σ q) 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h2 : (0 : ℝ) < max (δ ^ (-(4 * (1 + σ) / (3 + 2 * σ)))) (max (δ ^ 2)⁻¹ δ⁻¹) :=
    lt_of_lt_of_le (inv_pos.2 hδ) ((le_max_right _ _).trans (le_max_right _ _))
  exact mul_pos h1 h2

/-- Explicit `(\delta, q)`-parameterized local Lipschitz estimate for the fixed-point integrand
`I_\rho`. -/
theorem abs_fixedPointIntegrand_sub_le_of_delta {α σ η R δ q r : ℝ} {ρ ρ' : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hδ : 0 < δ) (hq : q ∈ Set.Ico (1 / Real.sqrt 2) 1)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hρ' : ContinuousOn ρ' (Set.Icc 0 R))
    (hρ_bd : ∀ s ∈ Set.Icc 0 R, δ ≤ ρ s ∧ ρ s ≤ η)
    (hρ'_bd : ∀ s ∈ Set.Icc 0 R, δ ≤ ρ' s ∧ ρ' s ≤ η)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s ≤ 1 - δ)
    (hcomp' : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ') s ≤ 1 - δ)
    (hζ : ∀ s ∈ Set.Icc 0 R, -polytropicZeta α σ (ρ s) ≤ q * α)
    (hζ' : ∀ s ∈ Set.Icc 0 R, -polytropicZeta α σ (ρ' s) ≤ q * α)
    (hr : r ∈ Set.Icc 0 R) :
    |fixedPointIntegrand α σ ρ' r - fixedPointIntegrand α σ ρ r| ≤
      constC10 σ * constCHat σ δ q *
        (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
            (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) +
          η ^ (4 * (1 + σ) / (3 + 2 * σ)) +
          α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * R * |ρ' r - ρ r| +
      constC10 σ * constCHat σ δ q *
        (R ^ 2 * (η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) +
          α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) *
        ∫ s in (0 : ℝ)..r, |ρ' s - ρ s| := by
  have hR_nn : 0 ≤ R := hr.1.trans hr.2
  have hc10_pos : 0 < constC10 σ := constC10_pos hσ
  have hchat_pos : 0 < constCHat σ δ q := constCHat_pos hδ
  rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
  · simp only [fixedPointIntegrand_zero, sub_self, abs_zero, intervalIntegral.integral_same,
      mul_zero, add_zero]
    positivity
  have hk_pos : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hc2_pos : 0 < constC2 σ := constC2_pos hσ
  have hc4_pos : 0 < constC4 σ := constC4_pos hσ
  have hc8_pos : 0 < constC8 σ := constC8_pos hσ
  have hCq_pos : 0 < gSecondDerivLipConst σ q := gSecondDerivLipConst_pos hσ hq
  set kz : ℝ := constC4 σ * (4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ))
  have hkz_pos : 0 < kz := by positivity
  set g : ℝ := deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ r))
  set g' : ℝ := deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ (ρ' r))
  set m : ℝ := massFunction ρ r
  set m' : ℝ := massFunction ρ' r
  set a : ℝ := 1 - compactnessRatio (massFunction ρ) r
  set a' : ℝ := 1 - compactnessRatio (massFunction ρ') r
  set ζ : ℝ := polytropicZeta α σ (ρ r)
  set ζ' : ℝ := polytropicZeta α σ (ρ' r)
  set G0 : ℝ := polytropicG α σ (-ζ)
  set G0' : ℝ := polytropicG α σ (-ζ')
  set J : ℝ := ∫ s in (0 : ℝ)..r, |ρ' s - ρ s|
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hr_pos.le fun _ _ ↦ abs_nonneg _
  have ha_ge : δ ≤ a := by linarith [hcomp r hr]
  have ha'_ge : δ ≤ a' := by linarith [hcomp' r hr]
  have ha_pos : 0 < a := lt_of_lt_of_le hδ ha_ge
  have ha'_pos : 0 < a' := lt_of_lt_of_le hδ ha'_ge
  have ha_inv : a⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ ha_ge
  have ha'_inv : a'⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ ha'_ge
  have haa'_inv : (a' * a)⁻¹ ≤ (δ ^ 2)⁻¹ := by
    rw [sq]; exact inv_anti₀ (mul_pos hδ hδ) (mul_le_mul ha'_ge ha_ge hδ.le ha'_pos.le)
  have hρr_mem : ρ r ∈ Set.Icc 0 (etaThreshold α σ) :=
    ⟨(hδ.le.trans (hρ_bd r hr).1), (hρ_bd r hr).2.trans hη_le⟩
  have hρ'r_mem : ρ' r ∈ Set.Icc 0 (etaThreshold α σ) :=
    ⟨(hδ.le.trans (hρ'_bd r hr).1), (hρ'_bd r hr).2.trans hη_le⟩
  have hnegζ_mem := neg_polytropicZeta_mem_Icc hα hσ hρr_mem
  have hnegζ'_mem := neg_polytropicZeta_mem_Icc hα hσ hρ'r_mem
  have hnegζ_nn : 0 ≤ -ζ := (div_pos hα (Real.sqrt_pos.2 zero_lt_two)).le.trans hnegζ_mem.1
  have hnegζ'_nn : 0 ≤ -ζ' := (div_pos hα (Real.sqrt_pos.2 zero_lt_two)).le.trans hnegζ'_mem.1
  have hG''_bd := deriv2_polytropicG_neg_polytropicZeta_bounds hα hσ hρr_mem
  have hg_nn : 0 ≤ g := (mul_nonneg (mul_nonneg (constC7_pos hσ).le (by positivity))
    (Real.rpow_nonneg hρr_mem.1 _)).trans hG''_bd.1
  have hg_le : g ≤ constC8 σ * α ^ (-(3 / (3 + 2 * σ))) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) :=
    hG''_bd.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hρr_mem.1 (hρ_bd r hr).2 (by positivity)) (by positivity))
  have hG_bd := polytropicG_neg_polytropicZeta_bounds hα hσ hρr_mem
  have hG0_nn : 0 ≤ G0 := (mul_nonneg (mul_nonneg (constC7_pos hσ).le (by positivity))
    (Real.rpow_nonneg hρr_mem.1 _)).trans hG_bd.1
  have hG0_le : G0 ≤ constC8 σ * α ^ (3 / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)) :=
    hG_bd.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hρr_mem.1 (hρ_bd r hr).2 (by positivity)) (by positivity))
  have hG'_bd := polytropicG_neg_polytropicZeta_bounds hα hσ hρ'r_mem
  have hG0'_nn : 0 ≤ G0' := (mul_nonneg (mul_nonneg (constC7_pos hσ).le (by positivity))
    (Real.rpow_nonneg hρ'r_mem.1 _)).trans hG'_bd.1
  have hG0'_le : G0' ≤ constC8 σ * α ^ (3 / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)) :=
    hG'_bd.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hρ'r_mem.1 (hρ'_bd r hr).2 (by positivity)) (by positivity))
  have hm'_nn : 0 ≤ m' :=
    massFunction_nonneg_of_nonneg (fun s hs ↦ hδ.le.trans (hρ'_bd s hs).1) hr
  have hm'_cubic : m' ≤ (4 * Real.pi / 3) * η * r ^ 3 :=
    massFunction_le_cubic hρ' (fun s hs ↦ (hρ'_bd s hs).2) hr
  have hm'_div2 : m' / r ^ 2 ≤ (4 * Real.pi / 3) * η * R := by
    have h1 := massFunction_div_sq_le hρ' (fun s hs ↦ (hρ'_bd s hs).2) hr
    simp only [hr_pos.ne', ↓reduceIte] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hr.2 (by positivity))
  have hm'_div3 : m' / r ^ 3 ≤ (4 * Real.pi / 3) * η :=
    (div_le_iff₀ (pow_pos hr_pos 3)).2 hm'_cubic
  have hm_diff : |m' - m| ≤ 4 * Real.pi * r ^ 2 * J := abs_massFunction_sub_le hρ hρ' hr
  have hm_diff_R : |m' - m| ≤ 4 * Real.pi * R ^ 2 * J :=
    hm_diff.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr.2 2) (by positivity)) hJ_nn)
  have hm_diff_div2 : |m' - m| / r ^ 2 ≤ 4 * Real.pi * J := by
    rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]; linarith [hm_diff]
  have hζ_diff : |ζ' - ζ| ≤
      kz * α ^ (3 / (3 + 2 * σ)) * δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * |ρ' r - ρ r| :=
    abs_polytropicZeta_sub_le hα hσ hδ hη_le (hρ_bd r hr) (hρ'_bd r hr)
  have hG''_diff : |g' - g| ≤ gSecondDerivLipConst σ q * α ^ (-(2 - σ)) * |ζ' - ζ| := by
    have h1 := abs_deriv2_polytropicG_sub_le hα hσ hq ⟨hnegζ'_mem.1, hζ' r hr⟩
      ⟨hnegζ_mem.1, hζ r hr⟩
    rw [show -polytropicZeta α σ (ρ' r) - -polytropicZeta α σ (ρ r) =
      -(polytropicZeta α σ (ρ' r) - polytropicZeta α σ (ρ r)) by ring, abs_neg] at h1
    simpa [g, g', ζ, ζ'] using h1
  have hG_diff : |G0' - G0| ≤ constC2 σ * α ^ σ * |ζ' - ζ| := by
    have h1 := abs_polytropicG_sub_le hα hσ hnegζ_mem hnegζ'_mem
    rw [show -polytropicZeta α σ (ρ' r) - -polytropicZeta α σ (ρ r) =
      -(polytropicZeta α σ (ρ' r) - polytropicZeta α σ (ρ r)) by ring, abs_neg] at h1
    simpa [G0, G0', ζ, ζ'] using h1
  -- Exponent identities
  have hδ_exp : δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * δ⁻¹ =
      δ ^ (-(4 * (1 + σ) / (3 + 2 * σ))) := by
    rw [← Real.rpow_neg_one δ, ← Real.rpow_add hδ]; congr 1; field_simp; ring
  have hα_e1 : α ^ (-(2 - σ)) * α ^ (3 / (3 + 2 * σ)) * α =
      α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) := by
    rw [← Real.rpow_add hα, ← Real.rpow_add_one hα.ne']; congr 1; field_simp; ring
  have hα_e2 : α ^ (-(2 - σ)) * α ^ (3 / (3 + 2 * σ)) * α ^ (3 / (3 + 2 * σ)) =
      α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) * α ^ (-(2 * σ / (3 + 2 * σ))) := by
    rw [← Real.rpow_add hα, ← Real.rpow_add hα, ← Real.rpow_add hα]; congr 1; field_simp; ring
  have hα_e3 : α ^ (-(3 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ)) = 1 := by
    rw [← Real.rpow_add hα, neg_add_cancel, Real.rpow_zero]
  have hα_e4 : α ^ (-(3 / (3 + 2 * σ))) * α = α ^ (2 * σ / (3 + 2 * σ)) := by
    rw [← Real.rpow_add_one hα.ne']; congr 1; field_simp; ring
  have hη_e1 : η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η = η ^ (4 * (1 + σ) / (3 + 2 * σ)) := by
    rw [← Real.rpow_add_one hη.ne']; congr 1; field_simp; ring
  have hη_e2 : η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)) = η ^ 2 := by
    rw [← Real.rpow_add hη, show (1 + 2 * σ) / (3 + 2 * σ) + (5 + 2 * σ) / (3 + 2 * σ) =
      ((2 : ℕ) : ℝ) by push_cast; field_simp; ring, Real.rpow_natCast]
  -- Bounds comparing C10 and CHat to each sub-constant
  have hCH_Cq : gSecondDerivLipConst σ q * δ ^ (-(4 * (1 + σ) / (3 + 2 * σ))) ≤
      constCHat σ δ q :=
    mul_le_mul (le_max_left _ _) (le_max_left _ _) (by positivity) (by positivity)
  have hCH_d4 : δ ^ (-(4 * (1 + σ) / (3 + 2 * σ))) ≤ constCHat σ δ q := by
    rw [constCHat_def]
    simpa [one_mul] using mul_le_mul (le_max_right (gSecondDerivLipConst σ q) 1)
      (le_max_left (δ ^ (-(4 * (1 + σ) / (3 + 2 * σ)))) (max (δ ^ 2)⁻¹ δ⁻¹))
      (by positivity) (by positivity)
  have hCH_d2 : (δ ^ 2)⁻¹ ≤ constCHat σ δ q := by
    rw [constCHat_def]
    simpa [one_mul] using mul_le_mul (le_max_right (gSecondDerivLipConst σ q) 1)
      ((le_max_left (δ ^ 2)⁻¹ δ⁻¹).trans (le_max_right _ _)) (by positivity) (by positivity)
  have hCH_d1 : δ⁻¹ ≤ constCHat σ δ q := by
    rw [constCHat_def]
    simpa [one_mul] using mul_le_mul (le_max_right (gSecondDerivLipConst σ q) 1)
      ((le_max_right (δ ^ 2)⁻¹ δ⁻¹).trans (le_max_right _ _)) (by positivity) (by positivity)
  have hC10_1a : kz * ((4 * Real.pi / 3) * casimirKappa σ) ≤ constC10 σ := by
    rw [constC10_def]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hkz_pos.le).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hC10_1b : kz * constC8 σ ≤ constC10 σ := by
    rw [constC10_def]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hkz_pos.le).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hC10_2 : (4 * Real.pi / 3) * casimirKappa σ * constC8 σ * kz ≤ constC10 σ := by
    rw [constC10_def]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hC10_5 : constC8 σ * constC2 σ * kz ≤ constC10 σ := by
    rw [constC10_def]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hC10_3 : 2 * casimirKappa σ * constC8 σ * (4 * Real.pi / 3) * (4 * Real.pi) ≤
      constC10 σ := by
    rw [constC10_def]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hC10_4 : 4 * Real.pi * casimirKappa σ * constC8 σ ≤ constC10 σ := by
    rw [constC10_def]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hC10_6 : 8 * Real.pi * constC8 σ ^ 2 ≤ constC10 σ := by
    rw [constC10_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  -- Six-term triangle inequality
  have hsix : |fixedPointIntegrand α σ ρ' r - fixedPointIntegrand α σ ρ r| ≤
      |g' - g| * |casimirKappa σ * (m' / r ^ 2) * a'⁻¹ * (-ζ') + r * a'⁻¹ * G0'| +
      casimirKappa σ * g * (m' / r ^ 2) * a'⁻¹ * |ζ' - ζ| +
      2 * casimirKappa σ * g * (m' / r ^ 3) * (-ζ) * (|m' - m| / (a' * a)) +
      casimirKappa σ * g * (-ζ) * a⁻¹ * (|m' - m| / r ^ 2) +
      g * r * a'⁻¹ * |G0' - G0| +
      2 * g * G0 * (|m' - m| / (a' * a)) := by
    rw [fixedPointIntegrand_def, fixedPointIntegrand_def]
    simp only [hr_pos.ne', ↓reduceIte]
    exact abs_integrand_sub_le_six_terms hr_pos ha_pos ha'_pos
      (by rw [compactnessRatio_eq_div]) (by rw [compactnessRatio_eq_div])
      hg_nn hk_pos.le hm'_nn hnegζ_nn hG0_nn
  -- Term 1
  have hT1 : |g' - g| * |casimirKappa σ * (m' / r ^ 2) * a'⁻¹ * (-ζ') + r * a'⁻¹ * G0'| ≤
      constC10 σ * constCHat σ δ q *
        (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
          (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)))) *
        R * |ρ' r - ρ r| := by
    have hbr_nn : 0 ≤ casimirKappa σ * (m' / r ^ 2) * a'⁻¹ * (-ζ') + r * a'⁻¹ * G0' := by
      positivity
    rw [abs_of_nonneg hbr_nn]
    have hbr1 : casimirKappa σ * (m' / r ^ 2) * a'⁻¹ * (-ζ') ≤
        (4 * Real.pi / 3) * casimirKappa σ * δ⁻¹ * α * η * R := by
      have h := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm'_div2 hk_pos.le) ha'_inv
        (inv_pos.2 ha'_pos).le (by positivity)) hnegζ'_mem.2 hnegζ'_nn (by positivity)
      linarith
    have hbr2 : r * a'⁻¹ * G0' ≤
        constC8 σ * δ⁻¹ * α ^ (3 / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)) * R := by
      have h := mul_le_mul (mul_le_mul hr.2 ha'_inv (inv_pos.2 ha'_pos).le hR_nn) hG0'_le hG0'_nn
        (by positivity)
      linarith
    have hg'_bd : |g' - g| ≤ gSecondDerivLipConst σ q * kz *
        (α ^ (-(2 - σ)) * α ^ (3 / (3 + 2 * σ))) *
        δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * |ρ' r - ρ r| := by
      have h := hG''_diff.trans (mul_le_mul_of_nonneg_left hζ_diff (by positivity))
      linarith
    have hprod := mul_le_mul hg'_bd (add_le_add hbr1 hbr2) hbr_nn (by positivity)
    refine hprod.trans ?_
    have hpart1 : (gSecondDerivLipConst σ q * kz * (α ^ (-(2 - σ)) * α ^ (3 / (3 + 2 * σ))) *
          δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * |ρ' r - ρ r|) *
          ((4 * Real.pi / 3) * casimirKappa σ * δ⁻¹ * α * η * R) ≤
        constC10 σ * constCHat σ δ q * (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) * η) *
          R * |ρ' r - ρ r| := by
      have heq : (gSecondDerivLipConst σ q * kz * (α ^ (-(2 - σ)) * α ^ (3 / (3 + 2 * σ))) *
            δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * |ρ' r - ρ r|) *
            ((4 * Real.pi / 3) * casimirKappa σ * δ⁻¹ * α * η * R) =
          (kz * ((4 * Real.pi / 3) * casimirKappa σ)) *
            (gSecondDerivLipConst σ q * (δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * δ⁻¹)) *
            ((α ^ (-(2 - σ)) * α ^ (3 / (3 + 2 * σ)) * α) * η) * R * |ρ' r - ρ r| := by ring
      rw [heq, hδ_exp, hα_e1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hC10_1a hCH_Cq (by positivity) hc10_pos.le) (by positivity)) hR_nn)
        (abs_nonneg _)
    have hpart2 : (gSecondDerivLipConst σ q * kz * (α ^ (-(2 - σ)) * α ^ (3 / (3 + 2 * σ))) *
          δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * |ρ' r - ρ r|) *
          (constC8 σ * δ⁻¹ * α ^ (3 / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)) * R) ≤
        constC10 σ * constCHat σ δ q *
          (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
            (α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)))) *
          R * |ρ' r - ρ r| := by
      have heq : (gSecondDerivLipConst σ q * kz * (α ^ (-(2 - σ)) * α ^ (3 / (3 + 2 * σ))) *
            δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * |ρ' r - ρ r|) *
            (constC8 σ * δ⁻¹ * α ^ (3 / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)) * R) =
          (kz * constC8 σ) *
            (gSecondDerivLipConst σ q * (δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * δ⁻¹)) *
            ((α ^ (-(2 - σ)) * α ^ (3 / (3 + 2 * σ)) * α ^ (3 / (3 + 2 * σ))) *
              η ^ ((5 + 2 * σ) / (3 + 2 * σ))) * R * |ρ' r - ρ r| := by ring
      rw [heq, hδ_exp, hα_e2, mul_assoc (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hC10_1b hCH_Cq (by positivity) hc10_pos.le) (by positivity)) hR_nn)
        (abs_nonneg _)
    linarith
  -- Term 2
  have hT2 : casimirKappa σ * g * (m' / r ^ 2) * a'⁻¹ * |ζ' - ζ| ≤
      constC10 σ * constCHat σ δ q * η ^ (4 * (1 + σ) / (3 + 2 * σ)) * R * |ρ' r - ρ r| := by
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hg_le hk_pos.le)
      hm'_div2 (div_nonneg hm'_nn (sq_nonneg r)) (by positivity)) ha'_inv (inv_pos.2 ha'_pos).le
      (by positivity)) hζ_diff (abs_nonneg _) (by positivity)
    refine hmul.trans ?_
    have heq : casimirKappa σ * (constC8 σ * α ^ (-(3 / (3 + 2 * σ))) *
          η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * ((4 * Real.pi / 3) * η * R) * δ⁻¹ *
          (kz * α ^ (3 / (3 + 2 * σ)) * δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * |ρ' r - ρ r|) =
        ((4 * Real.pi / 3) * casimirKappa σ * constC8 σ * kz) *
          (δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * δ⁻¹) *
          (α ^ (-(3 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ))) *
          (η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η) * R * |ρ' r - ρ r| := by ring
    rw [heq, hδ_exp, hα_e3, hη_e1, mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hC10_2 hCH_d4 (by positivity) hc10_pos.le) (by positivity)) hR_nn) (abs_nonneg _)
  -- Term 3
  have hT3 : 2 * casimirKappa σ * g * (m' / r ^ 3) * (-ζ) * (|m' - m| / (a' * a)) ≤
      constC10 σ * constCHat σ δ q *
        (R ^ 2 * (α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ)))) * J := by
    have hdiv_bd : |m' - m| / (a' * a) ≤ 4 * Real.pi * R ^ 2 * J * (δ ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hm_diff_R haa'_inv (inv_pos.2 (mul_pos ha'_pos ha_pos)).le (by positivity)
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hg_le
      (by positivity : 0 ≤ 2 * casimirKappa σ)) hm'_div3
      (div_nonneg hm'_nn (pow_nonneg hr_pos.le 3))
      (by positivity)) hnegζ_mem.2 hnegζ_nn (by positivity)) hdiv_bd
      (div_nonneg (abs_nonneg _) (mul_pos ha'_pos ha_pos).le) (by positivity)
    refine hmul.trans ?_
    have heq : 2 * casimirKappa σ * (constC8 σ * α ^ (-(3 / (3 + 2 * σ))) *
          η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * ((4 * Real.pi / 3) * η) * α *
          (4 * Real.pi * R ^ 2 * J * (δ ^ 2)⁻¹) =
        (2 * casimirKappa σ * constC8 σ * (4 * Real.pi / 3) * (4 * Real.pi)) * (δ ^ 2)⁻¹ *
          (R ^ 2 * ((α ^ (-(3 / (3 + 2 * σ))) * α) *
            (η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η))) * J := by ring
    rw [heq, hα_e4, hη_e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hC10_3 hCH_d2 (by positivity) hc10_pos.le) (by positivity)) hJ_nn
  -- Term 4
  have hT4 : casimirKappa σ * g * (-ζ) * a⁻¹ * (|m' - m| / r ^ 2) ≤
      constC10 σ * constCHat σ δ q *
        (α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * J := by
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hg_le hk_pos.le)
      hnegζ_mem.2 hnegζ_nn (by positivity)) ha_inv (inv_pos.2 ha_pos).le (by positivity))
      hm_diff_div2 (div_nonneg (abs_nonneg _) (sq_nonneg r)) (by positivity)
    refine hmul.trans ?_
    have heq : casimirKappa σ * (constC8 σ * α ^ (-(3 / (3 + 2 * σ))) *
          η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * α * δ⁻¹ * (4 * Real.pi * J) =
        (4 * Real.pi * casimirKappa σ * constC8 σ) * δ⁻¹ *
          ((α ^ (-(3 / (3 + 2 * σ))) * α) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * J := by ring
    rw [heq, hα_e4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hC10_4 hCH_d1 (by positivity) hc10_pos.le) (by positivity)) hJ_nn
  -- Term 5
  have hT5 : g * r * a'⁻¹ * |G0' - G0| ≤
      constC10 σ * constCHat σ δ q * (α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * R *
        |ρ' r - ρ r| := by
    have hGd := hG_diff.trans (mul_le_mul_of_nonneg_left hζ_diff (by positivity))
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul hg_le hr.2 hr_pos.le (by positivity)) ha'_inv
      (inv_pos.2 ha'_pos).le (by positivity)) hGd (abs_nonneg _) (by positivity)
    refine hmul.trans ?_
    have heq : constC8 σ * α ^ (-(3 / (3 + 2 * σ))) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * R * δ⁻¹ *
          (constC2 σ * α ^ σ * (kz * α ^ (3 / (3 + 2 * σ)) *
            δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * |ρ' r - ρ r|)) =
        (constC8 σ * constC2 σ * kz) * (δ ^ (-((1 + 2 * σ) / (3 + 2 * σ))) * δ⁻¹) *
          (α ^ (-(3 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ))) *
          (α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * R * |ρ' r - ρ r| := by ring
    rw [heq, hδ_exp, hα_e3, mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hC10_5 hCH_d4 (by positivity) hc10_pos.le) (by positivity)) hR_nn) (abs_nonneg _)
  -- Term 6
  have hT6 : 2 * g * G0 * (|m' - m| / (a' * a)) ≤
      constC10 σ * constCHat σ δ q * (R ^ 2 * η ^ 2) * J := by
    have hdiv_bd : |m' - m| / (a' * a) ≤ 4 * Real.pi * R ^ 2 * J * (δ ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hm_diff_R haa'_inv (inv_pos.2 (mul_pos ha'_pos ha_pos)).le (by positivity)
    have hmul := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hg_le zero_le_two) hG0_le hG0_nn
      (by positivity)) hdiv_bd (div_nonneg (abs_nonneg _) (mul_pos ha'_pos ha_pos).le)
      (by positivity)
    refine hmul.trans ?_
    have heq : 2 * (constC8 σ * α ^ (-(3 / (3 + 2 * σ))) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) *
          (constC8 σ * α ^ (3 / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) *
          (4 * Real.pi * R ^ 2 * J * (δ ^ 2)⁻¹) =
        (8 * Real.pi * constC8 σ ^ 2) * (δ ^ 2)⁻¹ *
          (α ^ (-(3 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ))) *
          (R ^ 2 * (η ^ ((1 + 2 * σ) / (3 + 2 * σ)) * η ^ ((5 + 2 * σ) / (3 + 2 * σ)))) * J := by
      ring
    rw [heq, hα_e3, hη_e2, mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hC10_6 hCH_d2 (by positivity) hc10_pos.le) (by positivity)) hJ_nn
  linarith

private lemma neg_polytropicZeta_div_alpha_mem_Ico {α σ x : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : x ∈ Set.Ioc 0 (etaThreshold α σ)) :
    -(polytropicZeta α σ x) / α ∈ Set.Ico (1 / Real.sqrt 2) 1 := by
  have hmem1 := neg_polytropicZeta_mem_Icc hα hσ ⟨hx.1.le, hx.2⟩
  have hmem2 := neg_polytropicZeta_mem_Ioo hα hσ hx.1
  refine ⟨?_, (div_lt_one hα).2 hmem2.2⟩
  rw [le_div_iff₀ hα, one_div_mul_eq_div]; exact hmem1.1

private lemma neg_polytropicZeta_le_of_ge {α σ x y : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    -polytropicZeta α σ y ≤ -polytropicZeta α σ x := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < 4 * Real.pi * casimirKappa σ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by linarith))
  refine neg_le_neg ?_
  rw [polytropicZeta_def, polytropicZeta_def, polytropicCalG_def]
  exact (strictMonoOn_derivWithin_cutoffCalG hG).monotoneOn
    (mul_nonneg hk_pos.le hx) (mul_nonneg hk_pos.le (hx.trans hxy))
    (mul_le_mul_of_nonneg_left hxy hk_pos.le)

/-- Local Lipschitz estimate for the fixed-point integrand `I_\rho` on `[0, R]` for any pair of
continuous positive profiles with `2 m(r)/r < 1`. -/
theorem abs_fixedPointIntegrand_sub_le {α σ η R : ℝ} {ρ ρ' : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ) (hR : 0 < R)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hρ' : ContinuousOn ρ' (Set.Icc 0 R))
    (hρ_bd : ∀ s ∈ Set.Icc 0 R, 0 < ρ s ∧ ρ s ≤ η)
    (hρ'_bd : ∀ s ∈ Set.Icc 0 R, 0 < ρ' s ∧ ρ' s ≤ η)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s < 1)
    (hcomp' : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ') s < 1) :
    ∃ CHat > 0, ∀ r ∈ Set.Icc 0 R,
      |fixedPointIntegrand α σ ρ' r - fixedPointIntegrand α σ ρ r| ≤
        constC10 σ * CHat *
          (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
              (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) +
            η ^ (4 * (1 + σ) / (3 + 2 * σ)) +
            α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) * R * |ρ' r - ρ r| +
        constC10 σ * CHat *
          (R ^ 2 * (η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))) +
            α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))) *
          ∫ s in (0 : ℝ)..r, |ρ' s - ρ s| := by
  have hne : (Set.Icc (0 : ℝ) R).Nonempty := ⟨0, le_rfl, hR.le⟩
  obtain ⟨r₁, hr₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn hne hρ
  obtain ⟨r₂, hr₂, hmin₂⟩ := isCompact_Icc.exists_isMinOn hne hρ'
  obtain ⟨r₃, hr₃, hmin₃⟩ := isCompact_Icc.exists_isMinOn hne
    (continuousOn_const.sub (continuousOn_compactnessRatio_Icc hR hρ))
  obtain ⟨r₄, hr₄, hmin₄⟩ := isCompact_Icc.exists_isMinOn hne
    (continuousOn_const.sub (continuousOn_compactnessRatio_Icc hR hρ'))
  set δ : ℝ := min (min (ρ r₁) (ρ' r₂))
    (min (1 - compactnessRatio (massFunction ρ) r₃) (1 - compactnessRatio (massFunction ρ') r₄))
  have hδ_pos : 0 < δ := lt_min (lt_min (hρ_bd r₁ hr₁).1 (hρ'_bd r₂ hr₂).1)
    (lt_min (sub_pos.2 (hcomp r₃ hr₃)) (sub_pos.2 (hcomp' r₄ hr₄)))
  have hδ_le_η : δ ≤ η :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (hρ_bd r₁ hr₁).2
  set q : ℝ := -(polytropicZeta α σ δ) / α
  have hq_mem : q ∈ Set.Ico (1 / Real.sqrt 2) 1 :=
    neg_polytropicZeta_div_alpha_mem_Ico hα hσ ⟨hδ_pos, hδ_le_η.trans hη_le⟩
  have hqα : q * α = -polytropicZeta α σ δ := div_mul_cancel₀ _ hα.ne'
  refine ⟨constCHat σ δ q, constCHat_pos hδ_pos, fun r hr ↦ ?_⟩
  refine abs_fixedPointIntegrand_sub_le_of_delta hα hσ hη hη_le hδ_pos hq_mem hρ hρ'
    (fun s hs ↦ ⟨((min_le_left _ _).trans (min_le_left _ _)).trans (hmin₁ hs), (hρ_bd s hs).2⟩)
    (fun s hs ↦ ⟨((min_le_left _ _).trans (min_le_right _ _)).trans (hmin₂ hs), (hρ'_bd s hs).2⟩)
    (fun s hs ↦ by
      have h1 : δ ≤ 1 - compactnessRatio (massFunction ρ) s :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (hmin₃ hs)
      linarith)
    (fun s hs ↦ by
      have h1 : δ ≤ 1 - compactnessRatio (massFunction ρ') s :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (hmin₄ hs)
      linarith)
    (fun s hs ↦ hqα.symm ▸ neg_polytropicZeta_le_of_ge hα hσ hδ_pos.le
      (((min_le_left _ _).trans (min_le_left _ _)).trans (hmin₁ hs)))
    (fun s hs ↦ hqα.symm ▸ neg_polytropicZeta_le_of_ge hα hσ hδ_pos.le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (hmin₂ hs)))
    hr

/-- Explicit Lipschitz constant `\bar{C}(\alpha, \sigma, \eta) > 0` for the uniform contraction
bound of `I_\rho`. -/
noncomputable def constCBar (α σ η : ℝ) : ℝ :=
  constC10 σ * constCHat σ (min (η / 2) (1 / 2)) (-(polytropicZeta α σ (η / 2)) / α) *
    max (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
          (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) +
        η ^ (4 * (1 + σ) / (3 + 2 * σ)) +
        α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ)))
      (max (η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ)))
        (α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))))

theorem constCBar_def (α σ η : ℝ) :
    constCBar α σ η =
      constC10 σ * constCHat σ (min (η / 2) (1 / 2)) (-(polytropicZeta α σ (η / 2)) / α) *
        max (α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
              (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) +
            η ^ (4 * (1 + σ) / (3 + 2 * σ)) +
            α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ)))
          (max (η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ)))
            (α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)))) := (rfl)

theorem constCBar_pos {α σ η : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) :
    0 < constCBar α σ η := by
  rw [constCBar_def]
  have hδ : 0 < min (η / 2) (1 / 2) := lt_min (half_pos hη) (by norm_num)
  have h1 : 0 < constC10 σ *
      constCHat σ (min (η / 2) (1 / 2)) (-(polytropicZeta α σ (η / 2)) / α) :=
    mul_pos (constC10_pos hσ) (constCHat_pos hδ)
  have h2 : 0 < α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ)) := by positivity
  exact mul_pos h1 (lt_of_lt_of_le h2 ((le_max_right _ _).trans (le_max_right _ _)))

/-- Uniform Lipschitz bound for `I_\rho` on the closed ball `\eta / 2 \le \rho \le \eta` with
`2 m(r)/r \le 1 / 2`. -/
theorem abs_fixedPointIntegrand_sub_le_cBar {α σ η R r : ℝ} {ρ ρ' : ℝ → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hη : 0 < η) (hη_le : η ≤ etaThreshold α σ)
    (hρ : ContinuousOn ρ (Set.Icc 0 R)) (hρ' : ContinuousOn ρ' (Set.Icc 0 R))
    (hρ_bd : ∀ s ∈ Set.Icc 0 R, η / 2 ≤ ρ s ∧ ρ s ≤ η)
    (hρ'_bd : ∀ s ∈ Set.Icc 0 R, η / 2 ≤ ρ' s ∧ ρ' s ≤ η)
    (hcomp : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ) s ≤ 1 / 2)
    (hcomp' : ∀ s ∈ Set.Icc 0 R, compactnessRatio (massFunction ρ') s ≤ 1 / 2)
    (hr : r ∈ Set.Icc 0 R) :
    |fixedPointIntegrand α σ ρ' r - fixedPointIntegrand α σ ρ r| ≤
      constCBar α σ η * R * |ρ' r - ρ r| +
        constCBar α σ η * (R ^ 2 + 1) * ∫ s in (0 : ℝ)..r, |ρ' s - ρ s| := by
  set δ : ℝ := min (η / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hη) (by norm_num)
  set q : ℝ := -(polytropicZeta α σ (η / 2)) / α
  have hq_mem : q ∈ Set.Ico (1 / Real.sqrt 2) 1 :=
    neg_polytropicZeta_div_alpha_mem_Ico hα hσ ⟨half_pos hη, (half_le_self hη.le).trans hη_le⟩
  have hqα : q * α = -polytropicZeta α σ (η / 2) := div_mul_cancel₀ _ hα.ne'
  have hmain := abs_fixedPointIntegrand_sub_le_of_delta hα hσ hη hη_le hδ_pos hq_mem hρ hρ'
    (fun s hs ↦ ⟨(min_le_left _ _).trans (hρ_bd s hs).1, (hρ_bd s hs).2⟩)
    (fun s hs ↦ ⟨(min_le_left _ _).trans (hρ'_bd s hs).1, (hρ'_bd s hs).2⟩)
    (fun s hs ↦ by linarith [hcomp s hs, min_le_right (η / 2) (1 / 2)])
    (fun s hs ↦ by linarith [hcomp' s hs, min_le_right (η / 2) (1 / 2)])
    (fun s hs ↦ hqα.symm ▸ neg_polytropicZeta_le_of_ge hα hσ (half_pos hη).le (hρ_bd s hs).1)
    (fun s hs ↦ hqα.symm ▸ neg_polytropicZeta_le_of_ge hα hσ (half_pos hη).le (hρ'_bd s hs).1)
    hr
  have hC_pos : 0 < constC10 σ * constCHat σ δ q :=
    mul_pos (constC10_pos hσ) (constCHat_pos hδ_pos)
  set A : ℝ := α ^ (σ * (1 + 2 * σ) / (3 + 2 * σ)) *
      (η + α ^ (-(2 * σ / (3 + 2 * σ))) * η ^ ((5 + 2 * σ) / (3 + 2 * σ))) +
    η ^ (4 * (1 + σ) / (3 + 2 * σ)) +
    α ^ σ * η ^ ((1 + 2 * σ) / (3 + 2 * σ))
  set B₁ : ℝ := η ^ 2 + α ^ (2 * σ / (3 + 2 * σ)) * η ^ (4 * (1 + σ) / (3 + 2 * σ))
  set B₂ : ℝ := α ^ (2 * σ / (3 + 2 * σ)) * η ^ ((1 + 2 * σ) / (3 + 2 * σ))
  have hM_A : constC10 σ * constCHat σ δ q * A ≤ constCBar α σ η := by
    rw [constCBar_def]; exact mul_le_mul_of_nonneg_left (le_max_left A (max B₁ B₂)) hC_pos.le
  have hM_B1 : constC10 σ * constCHat σ δ q * B₁ ≤ constCBar α σ η := by
    rw [constCBar_def]
    exact mul_le_mul_of_nonneg_left ((le_max_left B₁ B₂).trans (le_max_right A _)) hC_pos.le
  have hM_B2 : constC10 σ * constCHat σ δ q * B₂ ≤ constCBar α σ η := by
    rw [constCBar_def]
    exact mul_le_mul_of_nonneg_left ((le_max_right B₁ B₂).trans (le_max_right A _)) hC_pos.le
  have hR_nn : 0 ≤ R := hr.1.trans hr.2
  have hJ_nn : 0 ≤ ∫ s in (0 : ℝ)..r, |ρ' s - ρ s| :=
    intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ abs_nonneg _
  have hterm1 : constC10 σ * constCHat σ δ q * A * R * |ρ' r - ρ r| ≤
      constCBar α σ η * R * |ρ' r - ρ r| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_A hR_nn) (abs_nonneg _)
  have hterm2 : constC10 σ * constCHat σ δ q * (R ^ 2 * B₁ + B₂) *
        ∫ s in (0 : ℝ)..r, |ρ' s - ρ s| ≤
      constCBar α σ η * (R ^ 2 + 1) * ∫ s in (0 : ℝ)..r, |ρ' s - ρ s| := by
    refine mul_le_mul_of_nonneg_right ?_ hJ_nn
    nlinarith [sq_nonneg R]
  exact hmain.trans (add_le_add hterm1 hterm2)

end FixedPointIntegrand

end Papers.arxiv_2202_01835
