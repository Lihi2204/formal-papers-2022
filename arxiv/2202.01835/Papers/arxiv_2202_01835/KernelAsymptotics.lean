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
public import Papers.arxiv_2202_01835.PolytropicKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantitative Conjugate Asymptotics, Bootstrap Constants, and Massless Contrast

This module completes the kernel-asymptotics analysis for Håkan Andréasson and Markus Kunze,
*Static solutions to the spherically symmetric Einstein-Vlasov system: a particle-number-Casimir
approach* (arXiv:2202.01835), building on `AuxPhi` and `PolytropicKernel` (which are publicly
re-exported here). It establishes quantitative small-argument asymptotics of the reflected
Legendre--Fenchel conjugate `\mathcal{G}''(s)`, defines the `\alpha`-independent bootstrap
constants `c_1, \dots, c_8` and central-density threshold `\eta`, proves the quantitative bounds on
`\alpha + \zeta(\rho)`, `-\zeta(\rho) \in [\alpha/\sqrt{2}, \alpha]`, `G(-\zeta(\rho))`, and
`G''(-\zeta(\rho))`, and evaluates the massless scale-invariant contrast kernel `\tilde{G}`.

## Main declarations

- **Conjugate wrappers and quantitative `\mathcal{G}''(s)` bounds**: `polytropicGConj`,
  `polytropicGDerivInv`, `polytropicCalG`, `polytropicZeta`,
  `deriv2_polytropicCalG_bounds_of_bounds`.
- **Bootstrap constants `c_1, \dots, c_8` and threshold `\eta`**: `constC1`, `constC2`,
  `constC3Star`, `constC3`, `constC4`, `constC5`, `constC6`, `constC7`, `constC8`, `etaThreshold`,
  `polytropicG_bounds_c1_c2`, `abs_deriv_polytropicG_bounds_c1_c2`,
  `deriv2_polytropicG_bounds_c1_c2`, `deriv2_polytropicCalG_bounds_c3_c4`, `polytropicZeta_bounds`,
  `neg_polytropicZeta_mem_Icc`, `polytropicG_neg_polytropicZeta_bounds`,
  `deriv2_polytropicG_neg_polytropicZeta_bounds`.
- **Massless contrast kernel `\tilde{G}`**: `masslessTildeG`, `masslessTildeG_eq`,
  `masslessTildeG_pos_at_cutoff`.

## Source correspondence

- Section 3 (--, lines 473--552): `constC1`--`constC8`,
  `etaThreshold`, `polytropicG_bounds_c1_c2`, `abs_deriv_polytropicG_bounds_c1_c2`,
  `deriv2_polytropicG_bounds_c1_c2`, `deriv2_polytropicCalG_bounds_c3_c4`,
  `polytropicZeta_bounds`, `neg_polytropicZeta_mem_Icc`,
  `polytropicG_neg_polytropicZeta_bounds`, `deriv2_polytropicG_neg_polytropicZeta_bounds`.
- Section 4, Remark 4.4(b) (, lines 1207--1212): `masslessTildeG`,
  `masslessTildeG_eq`, `masslessTildeG_pos_at_cutoff`.
- Appendix Section 7.1 (, --, lines 2063--2150):
  `polytropicGConj`, `polytropicGDerivInv`, `polytropicCalG`,
  `deriv2_polytropicCalG_bounds_of_bounds`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

section BootstrapAndMassless

private lemma one_lt_sqrt_two' : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt zero_le_one]; norm_num

/-- Extended-real Legendre--Fenchel conjugate `\hat{G}` of the polytropic kernel `G`. -/
noncomputable def polytropicGConj (α σ : ℝ) : ℝ → EReal := cutoffLegendre (polytropicG α σ)

theorem polytropicGConj_def (α σ : ℝ) :
    polytropicGConj α σ = cutoffLegendre (polytropicG α σ) := (rfl)

/-- Inverse derivative `(G')^{-1}(u)` of the polytropic kernel `G` on `(-\infty, 0]`. -/
noncomputable def polytropicGDerivInv (α σ : ℝ) : ℝ → ℝ := cutoffDerivInv α (polytropicG α σ)

theorem polytropicGDerivInv_def (α σ : ℝ) :
    polytropicGDerivInv α σ = cutoffDerivInv α (polytropicG α σ) := (rfl)

/-- Reflected real-valued conjugate `\mathcal{G}(s) = \hat{G}(-s)` on `[0, \infty)`. -/
noncomputable def polytropicCalG (α σ : ℝ) : ℝ → ℝ := cutoffCalG α (polytropicG α σ)

theorem polytropicCalG_def (α σ : ℝ) :
    polytropicCalG α σ = cutoffCalG α (polytropicG α σ) := (rfl)

/-- The density-to-energy map `\zeta(\rho) = \mathcal{G}'(4 \pi \kappa \rho)` on `[0, \infty)`. -/
noncomputable def polytropicZeta (α σ ρ : ℝ) : ℝ :=
  derivWithin (polytropicCalG α σ) (Set.Ici 0) (4 * Real.pi * casimirKappa σ * ρ)

theorem polytropicZeta_def (α σ ρ : ℝ) :
    polytropicZeta α σ ρ =
      derivWithin (polytropicCalG α σ) (Set.Ici 0) (4 * Real.pi * casimirKappa σ * ρ) := (rfl)

@[simp, grind =] theorem polytropicZeta_zero {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    polytropicZeta α σ 0 = -α := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  rw [polytropicZeta_def, mul_zero, polytropicCalG_def, derivWithin_cutoffCalG_Ici hG le_rfl,
    neg_zero, cutoffDerivInv_of_nonneg le_rfl]

/-- Quantitative small-argument asymptotics of `\mathcal{G}''(s)` on `(0, 2 c_3^\ast \alpha^\sigma]`
from two-sided bounds on `G'` and `G''` with `\alpha`-independent constants
`c_1^\ast, c_2^\ast, c_3^\ast, c_4^\ast, c_5^\ast > 0`. -/
theorem deriv2_polytropicCalG_bounds_of_bounds {α σ c1s c2s c3s c4s c5s s : ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hc1 : 0 < c1s) (hc2 : 0 < c2s) (hc3 : 0 < c3s)
    (hc4 : 0 < c4s) (hc5 : 0 < c5s)
    (hG'_near : ∀ ε ∈ Set.Icc (α / Real.sqrt 2) α,
      -(c2s * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (3 / 2 + σ)) ≤ deriv (polytropicG α σ) ε ∧
        deriv (polytropicG α σ) ε ≤ -(c1s * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (3 / 2 + σ)))
    (hG'_far : ∀ ε ∈ Set.Ioc 0 (α / Real.sqrt 2),
      deriv (polytropicG α σ) ε ≤ -(c3s * ε ^ (-4 : ℝ) * α ^ (4 + σ)))
    (hG''_near : ∀ ε ∈ Set.Icc (α / Real.sqrt 2) α,
      c4s * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (1 / 2 + σ) ≤ deriv (deriv (polytropicG α σ)) ε ∧
        deriv (deriv (polytropicG α σ)) ε ≤ c5s * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (1 / 2 + σ))
    (hs : s ∈ Set.Ioc 0 (2 * c3s * α ^ σ)) :
    c5s⁻¹ * c1s ^ ((1 + 2 * σ) / (3 + 2 * σ)) *
        α ^ (3 / (3 + 2 * σ)) * s ^ (-((1 + 2 * σ) / (3 + 2 * σ))) ≤
        deriv (deriv (polytropicCalG α σ)) s ∧
      deriv (deriv (polytropicCalG α σ)) s ≤
        c4s⁻¹ * c2s ^ ((1 + 2 * σ) / (3 + 2 * σ)) *
          α ^ (3 / (3 + 2 * σ)) * s ^ (-((1 + 2 * σ) / (3 + 2 * σ))) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  set ε : ℝ := cutoffDerivInv α (polytropicG α σ) (-s)
  have hε_ioo : ε ∈ Set.Ioo 0 α := cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs.1)
  have hG'_eq : deriv (polytropicG α σ) ε = -s := deriv_cutoffDerivInv_eq hG (neg_nonpos.2 hs.1.le)
  have hε_near : ε ∈ Set.Icc (α / Real.sqrt 2) α := by
    refine ⟨?_, hε_ioo.2.le⟩
    by_contra! hlt
    have hfar := hG'_far ε ⟨hε_ioo.1, hlt.le⟩
    rw [hG'_eq] at hfar
    have hε4_le : ε ^ 4 ≤ α ^ 4 / 4 := by
      have hsq : ε ^ 2 ≤ α ^ 2 / 2 := by
        have := mul_le_mul hlt.le hlt.le hε_ioo.1.le (div_pos hα (Real.sqrt_pos.2 zero_lt_two)).le
        rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt zero_le_two, ← sq] at this; exact this
      have := mul_le_mul hsq hsq (sq_nonneg ε) (by positivity)
      linarith [show ε ^ 2 * ε ^ 2 = ε ^ 4 by ring]
    have hε_neg4 : ε ^ (-4 : ℝ) = (ε ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε_ioo.1.le, Real.rpow_natCast]
    rw [hε_neg4] at hfar
    have hs_ge : c3s * (ε ^ 4)⁻¹ * α ^ (4 + σ) ≤ s := by linarith
    have hα4σ : α ^ (4 + σ) = α ^ 4 * α ^ σ := by
      rw [Real.rpow_add hα, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    have hmul : c3s * α ^ (4 + σ) ≤ s * ε ^ 4 := by
      have := mul_le_mul_of_nonneg_right hs_ge (pow_pos hε_ioo.1 4).le
      rwa [mul_right_comm, mul_assoc c3s, inv_mul_cancel₀ (pow_pos hε_ioo.1 4).ne', mul_one] at this
    have hle_rhs : s * ε ^ 4 ≤ (2 * c3s * α ^ σ) * (α ^ 4 / 4) :=
      mul_le_mul hs.2 hε4_le (pow_pos hε_ioo.1 4).le (by positivity)
    rw [hα4σ] at hmul
    have hpos4 : 0 < c3s * α ^ 4 * α ^ σ := mul_pos (mul_pos hc3 (pow_pos hα 4)) (by positivity)
    nlinarith
  have hnear := hG'_near ε hε_near
  rw [hG'_eq] at hnear
  have hsub_pos : 0 < α - ε := sub_pos.2 hε_ioo.2
  have hden3 : 0 < 3 + 2 * σ := by linarith
  have h12 : (3 / 2 + σ) * (2 / (3 + 2 * σ)) = 1 := by field_simp
  have hα_exp : (α ^ (3 / 2 : ℝ)) ^ (2 / (3 + 2 * σ)) = α ^ (3 / (3 + 2 * σ)) := by
    rw [← Real.rpow_mul hα.le]; congr 1; ring
  have hlo_sub : c2s ^ (-(2 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ)) * s ^ (2 / (3 + 2 * σ)) ≤
      α - ε := by
    have h1 : s * α ^ (3 / 2 : ℝ) * c2s⁻¹ ≤ (α - ε) ^ (3 / 2 + σ) := by
      have hα_inv : α ^ (-3 / 2 : ℝ) = (α ^ (3 / 2 : ℝ))⁻¹ := by
        rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.rpow_neg hα.le]
      rw [hα_inv] at hnear
      have := mul_le_mul_of_nonneg_right (by linarith [hnear.1] :
        s ≤ c2s * (α ^ (3 / 2 : ℝ))⁻¹ * (α - ε) ^ (3 / 2 + σ))
        (by positivity : 0 ≤ α ^ (3 / 2 : ℝ) * c2s⁻¹)
      have hne1 : α ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
      have hne2 : c2s ≠ 0 := hc2.ne'
      calc
        s * α ^ (3 / 2 : ℝ) * c2s⁻¹ = s * (α ^ (3 / 2 : ℝ) * c2s⁻¹) := by ring
        _ ≤ c2s * (α ^ (3 / 2 : ℝ))⁻¹ * (α - ε) ^ (3 / 2 + σ) * (α ^ (3 / 2 : ℝ) * c2s⁻¹) := this
        _ = (α - ε) ^ (3 / 2 + σ) := by field_simp
    have h2 := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hs.1.le (by positivity))
      (inv_nonneg.2 hc2.le)) h1 (div_pos zero_lt_two hden3).le
    rw [← Real.rpow_mul hsub_pos.le, h12, Real.rpow_one,
      Real.mul_rpow (mul_nonneg hs.1.le (by positivity)) (inv_nonneg.2 hc2.le),
      Real.mul_rpow hs.1.le (by positivity), hα_exp,
      Real.inv_rpow hc2.le, ← Real.rpow_neg hc2.le] at h2
    linarith
  have hhi_sub : α - ε ≤
      c1s ^ (-(2 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ)) * s ^ (2 / (3 + 2 * σ)) := by
    have h1 : (α - ε) ^ (3 / 2 + σ) ≤ s * α ^ (3 / 2 : ℝ) * c1s⁻¹ := by
      have hα_inv : α ^ (-3 / 2 : ℝ) = (α ^ (3 / 2 : ℝ))⁻¹ := by
        rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.rpow_neg hα.le]
      rw [hα_inv] at hnear
      have := mul_le_mul_of_nonneg_right (by linarith [hnear.2] :
        c1s * (α ^ (3 / 2 : ℝ))⁻¹ * (α - ε) ^ (3 / 2 + σ) ≤ s)
        (by positivity : 0 ≤ α ^ (3 / 2 : ℝ) * c1s⁻¹)
      have hne1 : α ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
      have hne2 : c1s ≠ 0 := hc1.ne'
      calc
        (α - ε) ^ (3 / 2 + σ) =
            c1s * (α ^ (3 / 2 : ℝ))⁻¹ * (α - ε) ^ (3 / 2 + σ) * (α ^ (3 / 2 : ℝ) * c1s⁻¹) := by
          field_simp
        _ ≤ s * (α ^ (3 / 2 : ℝ) * c1s⁻¹) := this
        _ = s * α ^ (3 / 2 : ℝ) * c1s⁻¹ := by ring
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hsub_pos.le _) h1 (div_pos zero_lt_two hden3).le
    rw [← Real.rpow_mul hsub_pos.le, h12, Real.rpow_one,
      Real.mul_rpow (mul_nonneg hs.1.le (by positivity)) (inv_nonneg.2 hc1.le),
      Real.mul_rpow hs.1.le (by positivity), hα_exp,
      Real.inv_rpow hc1.le, ← Real.rpow_neg hc1.le] at h2
    linarith
  have hd2 := hG''_near ε hε_near
  have hd2_pos : 0 < deriv (deriv (polytropicG α σ)) ε := hG.deriv2_pos_of_mem_Ioo hε_ioo
  rw [polytropicCalG_def, deriv2_cutoffCalG hG hs.1]
  have hpow_neg : -(1 / 2 + σ) < 0 := by linarith
  have hα_comb : α ^ (3 / 2 : ℝ) * α ^ (3 / (3 + 2 * σ) * -(1 / 2 + σ)) =
      α ^ (3 / (3 + 2 * σ)) := by
    rw [← Real.rpow_add hα]; congr 1; field_simp; ring
  have h12_exp : -(2 / (3 + 2 * σ)) * -(1 / 2 + σ) = (1 + 2 * σ) / (3 + 2 * σ) := by field_simp
  have hs_exp : 2 / (3 + 2 * σ) * -(1 / 2 + σ) = -((1 + 2 * σ) / (3 + 2 * σ)) := by field_simp
  have hα_neg_inv : (α ^ (-3 / 2 : ℝ))⁻¹ = α ^ (3 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.rpow_neg hα.le, inv_inv]
  have hs_pow_pos : 0 < s ^ (2 / (3 + 2 * σ)) := Real.rpow_pos_of_pos hs.1 _
  have hα_pow_pos : 0 < α ^ (3 / (3 + 2 * σ)) := Real.rpow_pos_of_pos hα _
  refine ⟨?_, ?_⟩
  · have hinv : (c5s * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (1 / 2 + σ))⁻¹ ≤
        (deriv (deriv (polytropicG α σ)) ε)⁻¹ := inv_anti₀ hd2_pos hd2.2
    have hsub_inv :
        (c1s ^ (-(2 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ)) * s ^ (2 / (3 + 2 * σ))) ^
          (-(1 / 2 + σ)) ≤ (α - ε) ^ (-(1 / 2 + σ)) :=
      Real.rpow_le_rpow_of_nonpos hsub_pos hhi_sub hpow_neg.le
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hc1.le _) hα_pow_pos.le) hs_pow_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hc1.le _) hα_pow_pos.le, ← Real.rpow_mul hc1.le,
      ← Real.rpow_mul hα.le, ← Real.rpow_mul hs.1.le, h12_exp, hs_exp] at hsub_inv
    rw [mul_inv, mul_inv, hα_neg_inv, ← Real.rpow_neg hsub_pos.le] at hinv
    calc
      c5s⁻¹ * c1s ^ ((1 + 2 * σ) / (3 + 2 * σ)) * α ^ (3 / (3 + 2 * σ)) *
          s ^ (-((1 + 2 * σ) / (3 + 2 * σ))) =
          c5s⁻¹ * α ^ (3 / 2 : ℝ) *
            (c1s ^ ((1 + 2 * σ) / (3 + 2 * σ)) * α ^ (3 / (3 + 2 * σ) * -(1 / 2 + σ)) *
              s ^ (-((1 + 2 * σ) / (3 + 2 * σ)))) := by
        rw [← hα_comb]; ring
      _ ≤ c5s⁻¹ * α ^ (3 / 2 : ℝ) * (α - ε) ^ (-(1 / 2 + σ)) :=
        mul_le_mul_of_nonneg_left hsub_inv (by positivity)
      _ ≤ (deriv (deriv (polytropicG α σ)) ε)⁻¹ := hinv
  · have hinv : (deriv (deriv (polytropicG α σ)) ε)⁻¹ ≤
        (c4s * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (1 / 2 + σ))⁻¹ :=
      inv_anti₀ (mul_pos (mul_pos hc4 (by positivity)) (by positivity)) hd2.1
    have hlo_pos : 0 < c2s ^ (-(2 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ)) *
        s ^ (2 / (3 + 2 * σ)) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hc2 _) hα_pow_pos) hs_pow_pos
    have hsub_inv : (α - ε) ^ (-(1 / 2 + σ)) ≤
        (c2s ^ (-(2 / (3 + 2 * σ))) * α ^ (3 / (3 + 2 * σ)) * s ^ (2 / (3 + 2 * σ))) ^
          (-(1 / 2 + σ)) :=
      Real.rpow_le_rpow_of_nonpos hlo_pos hlo_sub hpow_neg.le
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hc2.le _) hα_pow_pos.le) hs_pow_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hc2.le _) hα_pow_pos.le, ← Real.rpow_mul hc2.le,
      ← Real.rpow_mul hα.le, ← Real.rpow_mul hs.1.le, h12_exp, hs_exp] at hsub_inv
    rw [mul_inv, mul_inv, hα_neg_inv, ← Real.rpow_neg hsub_pos.le] at hinv
    calc
      (deriv (deriv (polytropicG α σ)) ε)⁻¹ ≤
          c4s⁻¹ * α ^ (3 / 2 : ℝ) * (α - ε) ^ (-(1 / 2 + σ)) := hinv
      _ ≤ c4s⁻¹ * α ^ (3 / 2 : ℝ) *
            (c2s ^ ((1 + 2 * σ) / (3 + 2 * σ)) * α ^ (3 / (3 + 2 * σ) * -(1 / 2 + σ)) *
              s ^ (-((1 + 2 * σ) / (3 + 2 * σ)))) :=
        mul_le_mul_of_nonneg_left hsub_inv (by positivity)
      _ = c4s⁻¹ * c2s ^ ((1 + 2 * σ) / (3 + 2 * σ)) * α ^ (3 / (3 + 2 * σ)) *
            s ^ (-((1 + 2 * σ) / (3 + 2 * σ))) := by
        rw [← hα_comb]; ring

/-- Unified lower constant `c_1 > 0` for `G`, `|G'|`, `G''` on `[\alpha/\sqrt{2}, \alpha]`. -/
noncomputable def constC1 (σ : ℝ) : ℝ :=
  min (gNearLower σ) (min (gDerivNearLower σ) (gSecondDerivNearLower σ))

/-- Unified upper constant `c_2 > c_1 > 0` for `G`, `|G'|`, `G''` on `[\alpha/\sqrt{2}, \alpha]`. -/
noncomputable def constC2 (σ : ℝ) : ℝ :=
  max (gNearUpper σ) (max (gDerivNearUpper σ) (gSecondDerivNearUpper σ)) + 1

/-- Far-region slope constant `c_3^\ast > 0` for
`G'(\varepsilon) \le -c_3^\ast \varepsilon^{-4} \alpha^{4+\sigma}`. -/
noncomputable def constC3Star (σ : ℝ) : ℝ := gDerivFarLower σ

/-- Lower constant `c_3 > 0` for `\mathcal{G}''(s)` on `(0, 2 c_3^\ast \alpha^\sigma]`. -/
noncomputable def constC3 (σ : ℝ) : ℝ :=
  (constC2 σ)⁻¹ * (constC1 σ) ^ ((1 + 2 * σ) / (3 + 2 * σ))

/-- Upper constant `c_4 > c_3 > 0` for `\mathcal{G}''(s)` on `(0, 2 c_3^\ast \alpha^\sigma]`. -/
noncomputable def constC4 (σ : ℝ) : ℝ :=
  (constC1 σ)⁻¹ * (constC2 σ) ^ ((1 + 2 * σ) / (3 + 2 * σ))

/-- Lower constant `c_5` for `\alpha + \zeta(\rho)` from integrating `\mathcal{G}''`. -/
noncomputable def constC5 (σ : ℝ) : ℝ :=
  constC3 σ * (4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ)) * ((3 + 2 * σ) / 2)

/-- Upper constant `c_6` for `\alpha + \zeta(\rho)` from integrating `\mathcal{G}''`. -/
noncomputable def constC6 (σ : ℝ) : ℝ :=
  constC4 σ * (4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ)) * ((3 + 2 * σ) / 2)

/-- Lower constant `c_7` for `G(-\zeta(\rho))` and `G''(-\zeta(\rho))`. -/
noncomputable def constC7 (σ : ℝ) : ℝ :=
  min (constC5 σ ^ ((5 + 2 * σ) / 2)) (constC5 σ ^ ((1 + 2 * σ) / 2)) * constC1 σ

/-- Upper constant `c_8` for `G(-\zeta(\rho))` and `G''(-\zeta(\rho))`. -/
noncomputable def constC8 (σ : ℝ) : ℝ :=
  max (constC6 σ ^ ((5 + 2 * σ) / 2)) (constC6 σ ^ ((1 + 2 * σ) / 2)) * constC2 σ

/-- Central-density upper threshold for `\eta` ensuring
`-\zeta(\rho) \in [\alpha/\sqrt{2}, \alpha]`. -/
noncomputable def etaThreshold (α σ : ℝ) : ℝ :=
  min (constC3Star σ / (2 * Real.pi * casimirKappa σ))
    ((1 / (4 * Real.pi * casimirKappa σ)) *
      (Real.sqrt 2 / (Real.sqrt 2 - 1)) ^ (-((3 + 2 * σ) / 2)) *
      (3 / 2 + σ) ^ (-((3 + 2 * σ) / 2)) *
      (constC4 σ) ^ (-((3 + 2 * σ) / 2))) * α ^ σ

theorem etaThreshold_def (α σ : ℝ) :
    etaThreshold α σ =
      min (constC3Star σ / (2 * Real.pi * casimirKappa σ))
        ((1 / (4 * Real.pi * casimirKappa σ)) *
          (Real.sqrt 2 / (Real.sqrt 2 - 1)) ^ (-((3 + 2 * σ) / 2)) *
          (3 / 2 + σ) ^ (-((3 + 2 * σ) / 2)) *
          (constC4 σ) ^ (-((3 + 2 * σ) / 2))) * α ^ σ := (rfl)

theorem constC1_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC1 σ :=
  lt_min (gNearLower_pos (by linarith))
    (lt_min (gDerivNearLower_pos hσ) (gSecondDerivNearLower_pos hσ))

theorem constC1_lt_constC2 {σ : ℝ} (hσ : 0 < σ) : constC1 σ < constC2 σ := by
  have h1 : gNearLower σ ≤ gNearUpper σ := by
    have h := polytropicG_bounds_near (α := 2) (ε := 3 / 2) zero_lt_two (by linarith)
      ⟨by
        rw [div_le_iff₀ (Real.sqrt_pos.2 zero_lt_two)]
        have : (1 : ℝ) < Real.sqrt 2 := one_lt_sqrt_two'
        nlinarith [Real.sq_sqrt zero_le_two], by norm_num⟩
    have hpos : 0 < (2 : ℝ) ^ (-3 / 2 : ℝ) * (2 - 3 / 2) ^ (5 / 2 + σ) := by positivity
    nlinarith [h.1.trans h.2]
  have hle : constC1 σ ≤ gNearLower σ := min_le_left _ _
  have hge : gNearUpper σ ≤
      max (gNearUpper σ) (max (gDerivNearUpper σ) (gSecondDerivNearUpper σ)) := le_max_left _ _
  rw [constC2]; linarith

theorem constC2_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC2 σ :=
  (constC1_pos hσ).trans (constC1_lt_constC2 hσ)

theorem constC3Star_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC3Star σ := gDerivFarLower_pos hσ

theorem constC3_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC3 σ :=
  mul_pos (inv_pos.2 (constC2_pos hσ)) (Real.rpow_pos_of_pos (constC1_pos hσ) _)

theorem constC3_lt_constC4 {σ : ℝ} (hσ : 0 < σ) : constC3 σ < constC4 σ := by
  have hc1 := constC1_pos hσ
  have hlt := constC1_lt_constC2 hσ
  have hinv : (constC2 σ)⁻¹ < (constC1 σ)⁻¹ := inv_strictAnti₀ hc1 hlt
  have hpow : constC1 σ ^ ((1 + 2 * σ) / (3 + 2 * σ)) < constC2 σ ^ ((1 + 2 * σ) / (3 + 2 * σ)) :=
    Real.rpow_lt_rpow hc1.le hlt (div_pos (by linarith) (by linarith))
  rw [constC3, constC4]
  exact mul_lt_mul hinv hpow.le (Real.rpow_pos_of_pos hc1 _) (inv_pos.2 hc1).le

theorem constC4_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC4 σ :=
  (constC3_pos hσ).trans (constC3_lt_constC4 hσ)

theorem constC5_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC5 σ :=
  mul_pos (mul_pos (constC3_pos hσ) (Real.rpow_pos_of_pos
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by linarith))) _)) (by linarith)

theorem constC5_lt_constC6 {σ : ℝ} (hσ : 0 < σ) : constC5 σ < constC6 σ := by
  rw [constC5, constC6]
  have hfac : 0 < (4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ)) * ((3 + 2 * σ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by linarith))) _)
      (by linarith)
  nlinarith [constC3_lt_constC4 hσ]

theorem constC6_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC6 σ :=
  (constC5_pos hσ).trans (constC5_lt_constC6 hσ)

theorem constC7_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC7 σ :=
  mul_pos (lt_min (Real.rpow_pos_of_pos (constC5_pos hσ) _)
    (Real.rpow_pos_of_pos (constC5_pos hσ) _)) (constC1_pos hσ)

theorem constC8_pos {σ : ℝ} (hσ : 0 < σ) : 0 < constC8 σ :=
  mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos (constC6_pos hσ) _) (le_max_left _ _))
    (constC2_pos hσ)

theorem etaThreshold_pos {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) : 0 < etaThreshold α σ := by
  have hk : 0 < casimirKappa σ := casimirKappa_pos (by linarith)
  have hsq : 0 < Real.sqrt 2 - 1 := sub_pos.2 one_lt_sqrt_two'
  rw [etaThreshold]
  exact mul_pos (lt_min (div_pos (constC3Star_pos hσ) (by positivity))
    (mul_pos (mul_pos (mul_pos (one_div_pos.2 (by positivity))
      (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.2 zero_lt_two) hsq) _))
      (Real.rpow_pos_of_pos (by linarith) _))
      (Real.rpow_pos_of_pos (constC4_pos hσ) _))) (Real.rpow_pos_of_pos hα _)

/-- Unified `c_1, c_2` bounds for `G` on `[\alpha/\sqrt{2}, \alpha]`. -/
theorem polytropicG_bounds_c1_c2 {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Icc (α / Real.sqrt 2) α) :
    constC1 σ * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (5 / 2 + σ) ≤ polytropicG α σ ε ∧
      polytropicG α σ ε ≤ constC2 σ * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (5 / 2 + σ) := by
  have h := polytropicG_bounds_near hα (by linarith) hε
  have hfac : 0 ≤ α ^ (-3 / 2 : ℝ) * (α - ε) ^ (5 / 2 + σ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.2 hε.2) _)
  have hc1 : constC1 σ ≤ gNearLower σ := min_le_left _ _
  have hc2 : gNearUpper σ ≤ constC2 σ :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨?_, ?_⟩
  · rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hc1 hfac).trans h.1
  · rw [mul_assoc]; exact h.2.trans (mul_le_mul_of_nonneg_right hc2 hfac)

/-- Unified `c_1, c_2` bounds for `|G'|` on `[\alpha/\sqrt{2}, \alpha]`. -/
theorem abs_deriv_polytropicG_bounds_c1_c2 {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Icc (α / Real.sqrt 2) α) :
    constC1 σ * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (3 / 2 + σ) ≤ |deriv (polytropicG α σ) ε| ∧
      |deriv (polytropicG α σ) ε| ≤ constC2 σ * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (3 / 2 + σ) := by
  have h := deriv_polytropicG_bounds_near hα hσ hε
  have hfac : 0 ≤ α ^ (-3 / 2 : ℝ) * (α - ε) ^ (3 / 2 + σ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.2 hε.2) _)
  have hneg : deriv (polytropicG α σ) ε ≤ 0 :=
    h.2.trans (neg_nonpos.2 (mul_nonneg (gDerivNearLower_pos hσ).le hfac))
  rw [abs_of_nonpos hneg]
  have hc1 : constC1 σ ≤ gDerivNearLower σ := (min_le_right _ _).trans (min_le_left _ _)
  have hc2 : gDerivNearUpper σ ≤ constC2 σ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨?_, ?_⟩
  · rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hc1 hfac).trans (le_neg.2 h.2)
  · rw [mul_assoc]; exact (neg_le.1 h.1).trans (mul_le_mul_of_nonneg_right hc2 hfac)

/-- Unified `c_1, c_2` bounds for `G''` on `[\alpha/\sqrt{2}, \alpha]`. -/
theorem deriv2_polytropicG_bounds_c1_c2 {α σ ε : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hε : ε ∈ Set.Icc (α / Real.sqrt 2) α) :
    constC1 σ * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (1 / 2 + σ) ≤ deriv (deriv (polytropicG α σ)) ε ∧
      deriv (deriv (polytropicG α σ)) ε ≤ constC2 σ * α ^ (-3 / 2 : ℝ) * (α - ε) ^ (1 / 2 + σ) := by
  have h := deriv2_polytropicG_bounds_near hα hσ hε
  have hfac : 0 ≤ α ^ (-3 / 2 : ℝ) * (α - ε) ^ (1 / 2 + σ) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.2 hε.2) _)
  have hc1 : constC1 σ ≤ gSecondDerivNearLower σ := (min_le_right _ _).trans (min_le_right _ _)
  have hc2 : gSecondDerivNearUpper σ ≤ constC2 σ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨?_, ?_⟩
  · rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right hc1 hfac).trans h.1
  · rw [mul_assoc]; exact h.2.trans (mul_le_mul_of_nonneg_right hc2 hfac)

/-- Concrete `c_3, c_4` bounds for `\mathcal{G}''(s)` on `(0, 2 c_3^\ast \alpha^\sigma]`. -/
theorem deriv2_polytropicCalG_bounds_c3_c4 {α σ s : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hs : s ∈ Set.Ioc 0 (2 * constC3Star σ * α ^ σ)) :
    constC3 σ * α ^ (3 / (3 + 2 * σ)) * s ^ (-((1 + 2 * σ) / (3 + 2 * σ))) ≤
        deriv (deriv (polytropicCalG α σ)) s ∧
      deriv (deriv (polytropicCalG α σ)) s ≤
        constC4 σ * α ^ (3 / (3 + 2 * σ)) * s ^ (-((1 + 2 * σ) / (3 + 2 * σ))) := by
  refine deriv2_polytropicCalG_bounds_of_bounds hα hσ (constC1_pos hσ) (constC2_pos hσ)
    (constC3Star_pos hσ) (constC1_pos hσ) (constC2_pos hσ) ?_ ?_ ?_ hs
  · intro ε hε
    have h := abs_deriv_polytropicG_bounds_c1_c2 hα hσ hε
    have hneg : deriv (polytropicG α σ) ε ≤ 0 := by
      have hn := deriv_polytropicG_bounds_near hα hσ hε
      exact hn.2.trans (neg_nonpos.2 (mul_nonneg (gDerivNearLower_pos hσ).le
        (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.2 hε.2) _))))
    rw [abs_of_nonpos hneg] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · intro ε hε
    have h := (deriv_polytropicG_bounds_far hα hσ hε).2
    rw [constC3Star]; linarith
  · intro ε hε; exact deriv2_polytropicG_bounds_c1_c2 hα hσ hε

/-- Quantitative two-sided bounds on `\alpha + \zeta(\rho)` for
`0 \le \rho \le \etaThreshold \alpha \sigma`. -/
theorem polytropicZeta_bounds {α σ ρ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Icc 0 (etaThreshold α σ)) :
    constC5 σ * α ^ (3 / (3 + 2 * σ)) * ρ ^ (2 / (3 + 2 * σ)) ≤ α + polytropicZeta α σ ρ ∧
      α + polytropicZeta α σ ρ ≤ constC6 σ * α ^ (3 / (3 + 2 * σ)) * ρ ^ (2 / (3 + 2 * σ)) := by
  have hG := isCutoffConvexProfile_polytropicG hα hσ
  have hk_pos : 0 < 4 * Real.pi * casimirKappa σ :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by linarith))
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
  · rw [polytropicZeta_zero hα hσ, add_neg_cancel,
      Real.zero_rpow (div_pos zero_lt_two (by linarith : 0 < 3 + 2 * σ)).ne', mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · set b : ℝ := 4 * Real.pi * casimirKappa σ * ρ
    have hb_pos : 0 < b := mul_pos hk_pos hρ_pos
    have hb_le : b ≤ 2 * constC3Star σ * α ^ σ := by
      have h1 : etaThreshold α σ ≤ constC3Star σ / (2 * Real.pi * casimirKappa σ) * α ^ σ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hα.le σ)
      have h2 : ρ ≤ constC3Star σ / (2 * Real.pi * casimirKappa σ) * α ^ σ := hρ.2.trans h1
      have hne_k : casimirKappa σ ≠ 0 := (casimirKappa_pos (by linarith)).ne'
      have hne_pi : Real.pi ≠ 0 := Real.pi_ne_zero
      calc
        b = 4 * Real.pi * casimirKappa σ * ρ := rfl
        _ ≤ 4 * Real.pi * casimirKappa σ *
              (constC3Star σ / (2 * Real.pi * casimirKappa σ) * α ^ σ) :=
          mul_le_mul_of_nonneg_left h2 hk_pos.le
        _ = 2 * constC3Star σ * α ^ σ := by field_simp; ring
    set g : ℝ → ℝ := derivWithin (polytropicCalG α σ) (Set.Ici 0)
    set g' : ℝ → ℝ := deriv (deriv (polytropicCalG α σ))
    have hg_cont : ContinuousOn g (Set.Icc 0 b) :=
      (contDiffOn_cutoffCalG_Ici hG).continuousOn_derivWithin
        (uniqueDiffOn_Ici 0) le_rfl |>.mono fun _ hx ↦ hx.1
    have hg_deriv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt g (g' t) t := by
      intro t ht
      have hcd : ContDiffAt ℝ 1 (deriv (polytropicCalG α σ)) t :=
        ((contDiffOn_cutoffCalG_Ioi hG).deriv_of_isOpen isOpen_Ioi
          (by norm_num)).contDiffAt (Ioi_mem_nhds ht.1)
      refine (hcd.differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht.1] with x hx
      rw [show g x = derivWithin (polytropicCalG α σ) (Set.Ici 0) x from rfl,
        polytropicCalG_def, derivWithin_cutoffCalG_Ici hG hx.le, deriv_cutoffCalG hG hx]
    have hg'_nn : ∀ t ∈ Set.Ioo 0 b, 0 ≤ g' t := fun t ht ↦
      (deriv2_cutoffCalG_pos hG ht.1).le
    have hg'_int : IntervalIntegrable g' volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_pos.le).2
        (intervalIntegral.integrableOn_deriv_of_nonneg hg_cont hg_deriv hg'_nn)
    have hftc : ∫ t in (0 : ℝ)..b, g' t = α + polytropicZeta α σ ρ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb_pos.le hg_cont hg_deriv hg'_int]
      have hg0 : g 0 = -α := by
        dsimp only [g]; rw [polytropicCalG_def, derivWithin_cutoffCalG_Ici hG le_rfl, neg_zero,
          cutoffDerivInv_of_nonneg le_rfl]
      rw [hg0]; dsimp only [g, b]; rw [polytropicZeta_def]; ring
    set p : ℝ := -((1 + 2 * σ) / (3 + 2 * σ))
    have hp : -1 < p := by
      dsimp only [p]; rw [neg_lt, neg_neg, div_lt_one (by linarith)]; linarith
    have hp1 : p + 1 = 2 / (3 + 2 * σ) := by dsimp only [p]; field_simp; ring
    have hint_pow : IntervalIntegrable (fun t : ℝ ↦ t ^ p) volume 0 b :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have heval_pow : ∫ t in (0 : ℝ)..b, t ^ p = b ^ (2 / (3 + 2 * σ)) * ((3 + 2 * σ) / 2) := by
      rw [integral_rpow (Or.inl hp), hp1,
        Real.zero_rpow (div_pos zero_lt_two (by linarith : 0 < 3 + 2 * σ)).ne', sub_zero,
        div_eq_mul_inv, inv_div]
    rw [← hftc]
    have hlo_int : ∫ t in (0 : ℝ)..b, constC3 σ * α ^ (3 / (3 + 2 * σ)) * t ^ p ≤
        ∫ t in (0 : ℝ)..b, g' t := by
      rw [intervalIntegral.integral_of_le hb_pos.le, intervalIntegral.integral_of_le hb_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le).1 (hint_pow.const_mul _))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le).1 hg'_int)
        measurableSet_Ioo fun t ht ↦
          (deriv2_polytropicCalG_bounds_c3_c4 hα hσ ⟨ht.1, ht.2.le.trans hb_le⟩).1
    have hhi_int : ∫ t in (0 : ℝ)..b, g' t ≤
        ∫ t in (0 : ℝ)..b, constC4 σ * α ^ (3 / (3 + 2 * σ)) * t ^ p := by
      rw [intervalIntegral.integral_of_le hb_pos.le, intervalIntegral.integral_of_le hb_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le).1 hg'_int)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le).1 (hint_pow.const_mul _))
        measurableSet_Ioo fun t ht ↦
          (deriv2_polytropicCalG_bounds_c3_c4 hα hσ ⟨ht.1, ht.2.le.trans hb_le⟩).2
    rw [intervalIntegral.integral_const_mul, heval_pow,
      show b ^ (2 / (3 + 2 * σ)) =
        (4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ)) * ρ ^ (2 / (3 + 2 * σ)) from
        Real.mul_rpow hk_pos.le hρ_pos.le] at hlo_int hhi_int
    exact ⟨hlo_int.trans_eq' (by rw [constC5]; ring), hhi_int.trans_eq (by rw [constC6]; ring)⟩

/-- Range inclusion `-\zeta(\rho) \in [\alpha / \sqrt{2}, \alpha]` for
`0 \le \rho \le \etaThreshold \alpha \sigma`. -/
theorem neg_polytropicZeta_mem_Icc {α σ ρ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Icc 0 (etaThreshold α σ)) :
    -polytropicZeta α σ ρ ∈ Set.Icc (α / Real.sqrt 2) α := by
  have hbd := polytropicZeta_bounds hα hσ hρ
  refine ⟨?_, ?_⟩
  · have hρ_le : ρ ≤ (1 / (4 * Real.pi * casimirKappa σ)) *
        (Real.sqrt 2 / (Real.sqrt 2 - 1)) ^ (-((3 + 2 * σ) / 2)) *
        (3 / 2 + σ) ^ (-((3 + 2 * σ) / 2)) *
        (constC4 σ) ^ (-((3 + 2 * σ) / 2)) * α ^ σ :=
      hρ.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hα.le σ))
    have hk_pos : 0 < 4 * Real.pi * casimirKappa σ :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (casimirKappa_pos (by linarith))
    have hsq : 0 < Real.sqrt 2 - 1 := sub_pos.2 one_lt_sqrt_two'
    have hq_pos : 0 < Real.sqrt 2 / (Real.sqrt 2 - 1) := div_pos (Real.sqrt_pos.2 zero_lt_two) hsq
    have hexp_pos : 0 < 2 / (3 + 2 * σ) := div_pos zero_lt_two (by linarith)
    have hinv_exp : -((3 + 2 * σ) / 2) * (2 / (3 + 2 * σ)) = -1 := by field_simp
    have h1_pos : 0 < 1 / (4 * Real.pi * casimirKappa σ) := one_div_pos.2 hk_pos
    have h2_pos : 0 < (Real.sqrt 2 / (Real.sqrt 2 - 1)) ^ (-((3 + 2 * σ) / 2)) :=
      Real.rpow_pos_of_pos hq_pos _
    have h3_pos : 0 < (3 / 2 + σ) ^ (-((3 + 2 * σ) / 2)) :=
      Real.rpow_pos_of_pos (by linarith) _
    have h4_pos : 0 < constC4 σ ^ (-((3 + 2 * σ) / 2)) :=
      Real.rpow_pos_of_pos (constC4_pos hσ) _
    have hpow := Real.rpow_le_rpow hρ.1 hρ_le hexp_pos.le
    rw [Real.mul_rpow (mul_pos (mul_pos (mul_pos h1_pos h2_pos) h3_pos) h4_pos).le
        (Real.rpow_nonneg hα.le _),
      Real.mul_rpow (mul_pos (mul_pos h1_pos h2_pos) h3_pos).le h4_pos.le,
      Real.mul_rpow (mul_pos h1_pos h2_pos).le h3_pos.le,
      Real.mul_rpow h1_pos.le h2_pos.le,
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 3 / 2 + σ),
      ← Real.rpow_mul (constC4_pos hσ).le, ← Real.rpow_mul hα.le, hinv_exp,
      Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one,
      one_div, Real.inv_rpow hk_pos.le] at hpow
    have hα_comb : α ^ (3 / (3 + 2 * σ)) * α ^ (σ * (2 / (3 + 2 * σ))) = α := by
      rw [← Real.rpow_add hα, show 3 / (3 + 2 * σ) + σ * (2 / (3 + 2 * σ)) = 1 by field_simp,
        Real.rpow_one]
    have hupper : constC6 σ * α ^ (3 / (3 + 2 * σ)) * ρ ^ (2 / (3 + 2 * σ)) ≤
        (1 - 1 / Real.sqrt 2) * α := by
      calc
        constC6 σ * α ^ (3 / (3 + 2 * σ)) * ρ ^ (2 / (3 + 2 * σ)) ≤
            constC6 σ * α ^ (3 / (3 + 2 * σ)) *
              (((4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ)))⁻¹ *
                (Real.sqrt 2 / (Real.sqrt 2 - 1))⁻¹ * (3 / 2 + σ)⁻¹ * (constC4 σ)⁻¹ *
                α ^ (σ * (2 / (3 + 2 * σ)))) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (constC6_pos hσ).le (by positivity))
        _ = (Real.sqrt 2 / (Real.sqrt 2 - 1))⁻¹ *
              (α ^ (3 / (3 + 2 * σ)) * α ^ (σ * (2 / (3 + 2 * σ)))) := by
          rw [constC6]
          have hne1 : (4 * Real.pi * casimirKappa σ) ^ (2 / (3 + 2 * σ)) ≠ 0 :=
            (Real.rpow_pos_of_pos hk_pos _).ne'
          have hne2 : constC4 σ ≠ 0 := (constC4_pos hσ).ne'
          have hne3 : 3 / 2 + σ ≠ 0 := by linarith
          have h32 : (3 + 2 * σ) / 2 = 3 / 2 + σ := by ring
          rw [h32]; field_simp
        _ = (1 - 1 / Real.sqrt 2) * α := by
          rw [hα_comb, inv_div]
          have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
          field_simp
    linarith [hbd.2, show (1 - 1 / Real.sqrt 2) * α = α - α / Real.sqrt 2 by ring]
  · have hnn : 0 ≤ constC5 σ * α ^ (3 / (3 + 2 * σ)) * ρ ^ (2 / (3 + 2 * σ)) :=
      mul_nonneg (mul_nonneg (constC5_pos hσ).le (by positivity)) (Real.rpow_nonneg hρ.1 _)
    linarith [hbd.1]

/-- Quantitative two-sided bounds on `G(-\zeta(\rho))` for
`0 \le \rho \le \etaThreshold \alpha \sigma`. -/
theorem polytropicG_neg_polytropicZeta_bounds {α σ ρ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Icc 0 (etaThreshold α σ)) :
    constC7 σ * α ^ (3 / (3 + 2 * σ)) * ρ ^ ((5 + 2 * σ) / (3 + 2 * σ)) ≤
        polytropicG α σ (-polytropicZeta α σ ρ) ∧
      polytropicG α σ (-polytropicZeta α σ ρ) ≤
        constC8 σ * α ^ (3 / (3 + 2 * σ)) * ρ ^ ((5 + 2 * σ) / (3 + 2 * σ)) := by
  have hmem := neg_polytropicZeta_mem_Icc hα hσ hρ
  have hG := polytropicG_bounds_c1_c2 hα hσ hmem
  have hz := polytropicZeta_bounds hα hσ hρ
  have hsub_eq : α - -polytropicZeta α σ ρ = α + polytropicZeta α σ ρ := sub_neg_eq_add _ _
  rw [hsub_eq] at hG
  have hexp_pos : 0 < 5 / 2 + σ := by linarith
  have hα_exp : α ^ (-3 / 2 : ℝ) * α ^ (3 / (3 + 2 * σ) * (5 / 2 + σ)) = α ^ (3 / (3 + 2 * σ)) := by
    rw [← Real.rpow_add hα]; congr 1; field_simp; ring
  have hρ_exp : 2 / (3 + 2 * σ) * (5 / 2 + σ) = (5 + 2 * σ) / (3 + 2 * σ) := by field_simp
  have h52 : 5 / 2 + σ = (5 + 2 * σ) / 2 := by ring
  refine ⟨?_, ?_⟩
  · have hpow := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (constC5_pos hσ).le (by positivity)) (Real.rpow_nonneg hρ.1 _))
      hz.1 hexp_pos.le
    rw [Real.mul_rpow (mul_nonneg (constC5_pos hσ).le (by positivity)) (Real.rpow_nonneg hρ.1 _),
      Real.mul_rpow (constC5_pos hσ).le (by positivity), ← Real.rpow_mul hα.le,
      ← Real.rpow_mul hρ.1, hρ_exp] at hpow
    have h1 := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (constC1_pos hσ).le (by positivity : 0 ≤ α ^ (-3 / 2 : ℝ)))
    have hc7 : constC7 σ ≤ constC5 σ ^ (5 / 2 + σ) * constC1 σ :=
      mul_le_mul_of_nonneg_right (h52 ▸ min_le_left _ _) (constC1_pos hσ).le
    have hfac : 0 ≤ α ^ (3 / (3 + 2 * σ)) * ρ ^ ((5 + 2 * σ) / (3 + 2 * σ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hρ.1 _)
    calc
      constC7 σ * α ^ (3 / (3 + 2 * σ)) * ρ ^ ((5 + 2 * σ) / (3 + 2 * σ)) =
          constC7 σ * (α ^ (3 / (3 + 2 * σ)) * ρ ^ ((5 + 2 * σ) / (3 + 2 * σ))) := by ring
      _ ≤ (constC5 σ ^ (5 / 2 + σ) * constC1 σ) *
            (α ^ (3 / (3 + 2 * σ)) * ρ ^ ((5 + 2 * σ) / (3 + 2 * σ))) :=
        mul_le_mul_of_nonneg_right hc7 hfac
      _ = constC1 σ * α ^ (-3 / 2 : ℝ) *
            (constC5 σ ^ (5 / 2 + σ) * α ^ (3 / (3 + 2 * σ) * (5 / 2 + σ)) *
              ρ ^ ((5 + 2 * σ) / (3 + 2 * σ))) := by rw [← hα_exp]; ring
      _ ≤ _ := h1.trans hG.1
  · have hpow := Real.rpow_le_rpow (by linarith [hmem.2]) hz.2 hexp_pos.le
    rw [Real.mul_rpow (mul_nonneg (constC6_pos hσ).le (by positivity)) (Real.rpow_nonneg hρ.1 _),
      Real.mul_rpow (constC6_pos hσ).le (by positivity), ← Real.rpow_mul hα.le,
      ← Real.rpow_mul hρ.1, hρ_exp] at hpow
    have h1 := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (constC2_pos hσ).le (by positivity : 0 ≤ α ^ (-3 / 2 : ℝ)))
    have hc8 : constC6 σ ^ (5 / 2 + σ) * constC2 σ ≤ constC8 σ :=
      mul_le_mul_of_nonneg_right (h52 ▸ le_max_left _ _) (constC2_pos hσ).le
    have hfac : 0 ≤ α ^ (3 / (3 + 2 * σ)) * ρ ^ ((5 + 2 * σ) / (3 + 2 * σ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hρ.1 _)
    calc
      polytropicG α σ (-polytropicZeta α σ ρ) ≤
          constC2 σ * α ^ (-3 / 2 : ℝ) *
            (constC6 σ ^ (5 / 2 + σ) * α ^ (3 / (3 + 2 * σ) * (5 / 2 + σ)) *
              ρ ^ ((5 + 2 * σ) / (3 + 2 * σ))) := hG.2.trans h1
      _ = (constC6 σ ^ (5 / 2 + σ) * constC2 σ) *
            (α ^ (3 / (3 + 2 * σ)) * ρ ^ ((5 + 2 * σ) / (3 + 2 * σ))) := by rw [← hα_exp]; ring
      _ ≤ constC8 σ * (α ^ (3 / (3 + 2 * σ)) * ρ ^ ((5 + 2 * σ) / (3 + 2 * σ))) :=
        mul_le_mul_of_nonneg_right hc8 hfac
      _ = _ := by ring

/-- Quantitative two-sided bounds on `G''(-\zeta(\rho))` for
`0 \le \rho \le \etaThreshold \alpha \sigma`. -/
theorem deriv2_polytropicG_neg_polytropicZeta_bounds {α σ ρ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hρ : ρ ∈ Set.Icc 0 (etaThreshold α σ)) :
    constC7 σ * α ^ (-(3 / (3 + 2 * σ))) * ρ ^ ((1 + 2 * σ) / (3 + 2 * σ)) ≤
        deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ ρ) ∧
      deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ ρ) ≤
        constC8 σ * α ^ (-(3 / (3 + 2 * σ))) * ρ ^ ((1 + 2 * σ) / (3 + 2 * σ)) := by
  have hmem := neg_polytropicZeta_mem_Icc hα hσ hρ
  have hG := deriv2_polytropicG_bounds_c1_c2 hα hσ hmem
  have hz := polytropicZeta_bounds hα hσ hρ
  have hsub_eq : α - -polytropicZeta α σ ρ = α + polytropicZeta α σ ρ := sub_neg_eq_add _ _
  rw [hsub_eq] at hG
  have hexp_pos : 0 < 1 / 2 + σ := by linarith
  have hα_exp : α ^ (-3 / 2 : ℝ) * α ^ (3 / (3 + 2 * σ) * (1 / 2 + σ)) =
      α ^ (-(3 / (3 + 2 * σ))) := by
    rw [← Real.rpow_add hα]; congr 1; field_simp; ring
  have hρ_exp : 2 / (3 + 2 * σ) * (1 / 2 + σ) = (1 + 2 * σ) / (3 + 2 * σ) := by field_simp
  have h12 : 1 / 2 + σ = (1 + 2 * σ) / 2 := by ring
  refine ⟨?_, ?_⟩
  · have hpow := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg (constC5_pos hσ).le (by positivity)) (Real.rpow_nonneg hρ.1 _))
      hz.1 hexp_pos.le
    rw [Real.mul_rpow (mul_nonneg (constC5_pos hσ).le (by positivity)) (Real.rpow_nonneg hρ.1 _),
      Real.mul_rpow (constC5_pos hσ).le (by positivity), ← Real.rpow_mul hα.le,
      ← Real.rpow_mul hρ.1, hρ_exp] at hpow
    have h1 := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (constC1_pos hσ).le (by positivity : 0 ≤ α ^ (-3 / 2 : ℝ)))
    have hc7 : constC7 σ ≤ constC5 σ ^ (1 / 2 + σ) * constC1 σ :=
      mul_le_mul_of_nonneg_right (h12 ▸ min_le_right _ _) (constC1_pos hσ).le
    have hfac : 0 ≤ α ^ (-(3 / (3 + 2 * σ))) * ρ ^ ((1 + 2 * σ) / (3 + 2 * σ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hρ.1 _)
    calc
      constC7 σ * α ^ (-(3 / (3 + 2 * σ))) * ρ ^ ((1 + 2 * σ) / (3 + 2 * σ)) =
          constC7 σ * (α ^ (-(3 / (3 + 2 * σ))) * ρ ^ ((1 + 2 * σ) / (3 + 2 * σ))) := by ring
      _ ≤ (constC5 σ ^ (1 / 2 + σ) * constC1 σ) *
            (α ^ (-(3 / (3 + 2 * σ))) * ρ ^ ((1 + 2 * σ) / (3 + 2 * σ))) :=
        mul_le_mul_of_nonneg_right hc7 hfac
      _ = constC1 σ * α ^ (-3 / 2 : ℝ) *
            (constC5 σ ^ (1 / 2 + σ) * α ^ (3 / (3 + 2 * σ) * (1 / 2 + σ)) *
              ρ ^ ((1 + 2 * σ) / (3 + 2 * σ))) := by rw [← hα_exp]; ring
      _ ≤ _ := h1.trans hG.1
  · have hpow := Real.rpow_le_rpow (by linarith [hmem.2]) hz.2 hexp_pos.le
    rw [Real.mul_rpow (mul_nonneg (constC6_pos hσ).le (by positivity)) (Real.rpow_nonneg hρ.1 _),
      Real.mul_rpow (constC6_pos hσ).le (by positivity), ← Real.rpow_mul hα.le,
      ← Real.rpow_mul hρ.1, hρ_exp] at hpow
    have h1 := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (constC2_pos hσ).le (by positivity : 0 ≤ α ^ (-3 / 2 : ℝ)))
    have hc8 : constC6 σ ^ (1 / 2 + σ) * constC2 σ ≤ constC8 σ :=
      mul_le_mul_of_nonneg_right (h12 ▸ le_max_right _ _) (constC2_pos hσ).le
    have hfac : 0 ≤ α ^ (-(3 / (3 + 2 * σ))) * ρ ^ ((1 + 2 * σ) / (3 + 2 * σ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hρ.1 _)
    calc
      deriv (deriv (polytropicG α σ)) (-polytropicZeta α σ ρ) ≤
          constC2 σ * α ^ (-3 / 2 : ℝ) *
            (constC6 σ ^ (1 / 2 + σ) * α ^ (3 / (3 + 2 * σ) * (1 / 2 + σ)) *
              ρ ^ ((1 + 2 * σ) / (3 + 2 * σ))) := hG.2.trans h1
      _ = (constC6 σ ^ (1 / 2 + σ) * constC2 σ) *
            (α ^ (-(3 / (3 + 2 * σ))) * ρ ^ ((1 + 2 * σ) / (3 + 2 * σ))) := by rw [← hα_exp]; ring
      _ ≤ constC8 σ * (α ^ (-(3 / (3 + 2 * σ))) * ρ ^ ((1 + 2 * σ) / (3 + 2 * σ))) :=
        mul_le_mul_of_nonneg_right hc8 hfac
      _ = _ := by ring

/-- Massless contrast kernel
`\tilde{G}(\varepsilon) = \int_0^\infty \xi^2 (\alpha - \varepsilon \xi)_+^{\sigma + 1} \, d\xi`,
which exhibits homogeneous `\varepsilon^{-3}` scaling without cutoff at `\varepsilon = \alpha`. -/
noncomputable def masslessTildeG (α σ ε : ℝ) : ℝ :=
  ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * max (α - ε * ξ) 0 ^ (σ + 1)

theorem masslessTildeG_def (α σ ε : ℝ) :
    masslessTildeG α σ ε = ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * max (α - ε * ξ) 0 ^ (σ + 1) := (rfl)

/-- Exact closed form of the massless contrast kernel `\tilde{G}(\varepsilon)` for `\alpha > 0`,
`\sigma > -1`, and `\varepsilon > 0`: pure power law with no cutoff at `\varepsilon = \alpha`. -/
theorem masslessTildeG_eq {α σ ε : ℝ} (hα : 0 < α) (hσ : -1 < σ) (hε : 0 < ε) :
    masslessTildeG α σ ε =
      (2 / ((σ + 2) * (σ + 3) * (σ + 4))) * α ^ (4 + σ) * ε ^ (-3 : ℝ) := by
  set R : ℝ := α / ε
  have hR : 0 < R := div_pos hα hε
  rw [masslessTildeG_def]
  have htrunc : (∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * max (α - ε * ξ) 0 ^ (σ + 1)) =
      ∫ ξ in Set.Ioo (0 : ℝ) R, ξ ^ 2 * (α - ε * ξ) ^ (σ + 1) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1; ext ξ
    by_cases h1 : 0 < ξ
    · by_cases h2 : ξ < R
      · have hpos : 0 ≤ α - ε * ξ := by
          have : ε * ξ < α := (lt_div_iff₀' hε).1 h2; linarith
        simp [Set.indicator, h1, h2, max_eq_left hpos]
      · have hle : α - ε * ξ ≤ 0 := by
          have : α ≤ ε * ξ := (div_le_iff₀' hε).1 (not_lt.1 h2); linarith
        simp [Set.indicator, h1, h2, max_eq_right hle, Real.zero_rpow (by linarith : σ + 1 ≠ 0)]
    · have hnot : ξ ∉ Set.Ioo 0 R := fun h ↦ h1 h.1
      simp [Set.indicator, h1, hnot]
  rw [htrunc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have hcomp := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun ξ : ℝ ↦ ξ ^ 2 * (α - ε * ξ) ^ (σ + 1)) R
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [← hcomp, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  have heq : EqOn (fun τ : ℝ ↦ R * ((R * τ) ^ 2 * (α - ε * (R * τ)) ^ (σ + 1)))
      (fun τ : ℝ ↦ (α ^ (4 + σ) * ε ^ (-3 : ℝ)) * (τ ^ 2 * (1 - τ) ^ (σ + 1))) (Set.Ioo 0 1) := by
    intro τ hτ
    dsimp only
    have hεR : ε * (R * τ) = α * τ := by dsimp only [R]; field_simp [hε.ne']
    have hR3 : R * R ^ 2 = α ^ 3 * ε ^ (-3 : ℝ) := by
      dsimp only [R]
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast]
      field_simp [hε.ne']
    have hα_pow : α ^ 3 * α ^ (σ + 1) = α ^ (4 + σ) := by
      rw [← Real.rpow_natCast α 3, ← Real.rpow_add hα, Nat.cast_ofNat]; congr 1; ring
    rw [hεR, show α - α * τ = α * (1 - τ) by ring, Real.mul_rpow hα.le (sub_pos.2 hτ.2).le]
    calc
      R * ((R * τ) ^ 2 * (α ^ (σ + 1) * (1 - τ) ^ (σ + 1))) =
          (R * R ^ 2) * α ^ (σ + 1) * (τ ^ 2 * (1 - τ) ^ (σ + 1)) := by ring
      _ = (α ^ 3 * α ^ (σ + 1)) * ε ^ (-3 : ℝ) * (τ ^ 2 * (1 - τ) ^ (σ + 1)) := by rw [hR3]; ring
      _ = _ := by rw [hα_pow]
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul]
  have hbeta : ∫ τ in Set.Ioo (0 : ℝ) 1, τ ^ 2 * (1 - τ) ^ (σ + 1) =
      2 / ((σ + 2) * (σ + 3) * (σ + 4)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [show ∀ τ : ℝ, τ ^ 2 * (1 - τ) ^ (σ + 1) =
      (1 - (1 - τ)) ^ 2 * (1 - τ) ^ (σ + 1) from fun _ ↦ by ring]
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ (1 - u) ^ 2 * u ^ (σ + 1)) 1,
      sub_self, sub_zero]
    have hpoly : EqOn (fun u : ℝ ↦ (1 - u) ^ 2 * u ^ (σ + 1))
        (fun u : ℝ ↦ u ^ (σ + 1) - 2 * u ^ (σ + 2) + u ^ (σ + 3)) (Set.Ioc 0 1) := by
      intro u hu
      have h1 : u * u ^ (σ + 1) = u ^ (σ + 2) := by
        rw [← Real.rpow_one_add' hu.1.le (by linarith)]; congr 1; ring
      have h2 : u ^ 2 * u ^ (σ + 1) = u ^ (σ + 3) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu.1, Nat.cast_ofNat]; congr 1; ring
      calc
        (1 - u) ^ 2 * u ^ (σ + 1) =
            u ^ (σ + 1) - 2 * (u * u ^ (σ + 1)) + u ^ 2 * u ^ (σ + 1) := by ring
        _ = _ := by rw [h1, h2]
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hpoly,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hi0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (σ + 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ 2 * u ^ (σ + 2)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul 2
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (σ + 3)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [intervalIntegral.integral_add (hi0.sub hi1) hi2, intervalIntegral.integral_sub hi0 hi1,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
    rw [show σ + 1 + 1 = σ + 2 by ring, show σ + 2 + 1 = σ + 3 by ring,
      show σ + 3 + 1 = σ + 4 by ring]
    simp only [Real.zero_rpow (by linarith : σ + 2 ≠ 0), Real.zero_rpow (by linarith : σ + 3 ≠ 0),
      Real.zero_rpow (by linarith : σ + 4 ≠ 0), Real.one_rpow, sub_zero]
    have h2 : σ + 2 ≠ 0 := by linarith
    have h3 : σ + 3 ≠ 0 := by linarith
    have h4 : σ + 4 ≠ 0 := by linarith
    field_simp; ring
  rw [hbeta]; ring

/-- Contrast with `polytropicG`: `\tilde{G}(\alpha) > 0`, whereas `G(\alpha) = 0`. -/
theorem masslessTildeG_pos_at_cutoff {α σ : ℝ} (hα : 0 < α) (hσ : -1 < σ) :
    0 < masslessTildeG α σ α ∧ polytropicG α σ α = 0 := by
  refine ⟨?_, polytropicG_of_ge hα hσ le_rfl⟩
  rw [masslessTildeG_eq hα hσ hα]
  exact mul_pos (mul_pos (div_pos zero_lt_two (mul_pos (mul_pos (by linarith) (by linarith))
    (by linarith))) (Real.rpow_pos_of_pos hα _)) (Real.rpow_pos_of_pos hα _)

end BootstrapAndMassless

end Papers.arxiv_2202_01835
