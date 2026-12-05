module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Checkerboard
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Dependence.Concordance.Spearman
public import Papers.arxiv_2204_04336.Regularity
public import Papers.arxiv_2204_04336.Spearman

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2204_04336.Properties

/-!
# Checkerboard Non-Differentiability and Section 4 `∗`-Product Non-Closure

This module formalizes the two comparative/structural remarks in Sections 2.2 and 4 of Lalancette
and Zimmerman (`arXiv:2204.04336`, lines 217, 468, and 474):

1. **Checkerboard copula non-differentiability** (`copula_density.tex`, lines 217, 468): the
   `2 × 2` diagonal checkerboard copula `checkerboardDiagCopula` has bounded, almost everywhere
   continuous density `2 * 1_{[0, 1/2]^2 ∪ [1/2, 1]^2}`
   (`cdf_checkerboardDiagCopula_eq_setIntegral`), yet fails to be differentiable along `u₁ = 1 / 2`
   for every `u₂ ∈ (0, 1) \ {1 / 2}` (`not_differentiableAt_checkerboardDiagCopula_left`), and
   symmetrically along `u₂ = 1 / 2` (`not_differentiableAt_checkerboardDiagCopula_right`).
2. **Bivariate `∗`-product non-closure** (`copula_density.tex`, line 474): we construct the Markov
   `∗`-product `copulaStarProduct A B` of two bivariate copulas `A, B : ProbabilityTheory.Copula`
   via their canonical regular conditional CDF kernels `condCdf` and prove that the bivariate
   class $\mathcal{C}$ is not closed under `∗`
   (`not_closed_under_starProduct_bivariateCopulaFamily`): for
   $f = \mathrm{concentratedZeroDensity}\ 11 = 12\,\mathbf{1}_{[0, 1/12]}$, the copula
   $C_f * C_f$ has Spearman's rank correlation $\rho_{C_f * C_f} \ge 899/1728 > 1/2$, outside the
   range $(-1, 1/2)$ of $\mathcal{C}$ established in .

## Main declarations

* `Papers.arxiv_2204_04336.checkerboardDiagCopula`,
  `Papers.arxiv_2204_04336.checkerboardDiagDensity`,
  `Papers.arxiv_2204_04336.cdf_checkerboardDiagCopula_eq_setIntegral`,
  `Papers.arxiv_2204_04336.not_differentiableAt_checkerboardDiagCopula_left`,
  `Papers.arxiv_2204_04336.not_differentiableAt_checkerboardDiagCopula_right`: checkerboard
  copula with density `2 * 1_{[0, 1/2]^2 ∪ [1/2, 1]^2}` and failure of differentiability at
  `1 / 2`.
* `Papers.arxiv_2204_04336.copulaStarProductFun`,
  `Papers.arxiv_2204_04336.copulaStarProduct`: bivariate Markov `∗`-product on
  `ProbabilityTheory.Copula`.
* `Papers.arxiv_2204_04336.condCdf_bivariateCopulaOfDensity`,
  `Papers.arxiv_2204_04336.spearmanRho_copulaStarProduct_bivariateCopulaOfDensity`,
  `Papers.arxiv_2204_04336.spearmanRho_copulaStarProduct_concentratedZeroEleven`,
  `Papers.arxiv_2204_04336.not_closed_under_starProduct_bivariateCopulaFamily`: explicit proof
  that the bivariate family $\mathcal{C}$ is not closed under the `∗`-product.

## Source correspondence

Corresponds to `copula_density.tex`:
* Section 2.2 (line 217) & Section 4 (line 468): checkerboard copula non-differentiability.
* Section 4 (line 474): non-closure of bivariate $\mathcal{C}$ under the `∗`-product.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2204_04336

/-! ### 1. Checkerboard Copula Non-Differentiability -/

/-- The `2 × 2` diagonal checkerboard copula (`copula_density.tex`, lines 217, 468) with uniform
mass `1 / 2` on each of `[0, 1/2]^2` and `[1/2, 1]^2`. -/
def checkerboardDiagCopula : Copula :=
  Copula.checkerboardPerm (1 : Equiv.Perm (Fin 2))

/-- Definitional unfolding of `checkerboardDiagCopula`. -/
theorem checkerboardDiagCopula_def :
    checkerboardDiagCopula = Copula.checkerboardPerm (1 : Equiv.Perm (Fin 2)) :=
  (rfl)

/-- The diagonal checkerboard density `c(u₁, u₂) = 2 * 1_{[0, 1/2]^2 ∪ [1/2, 1]^2}(u₁, u₂)`. -/
def checkerboardDiagDensity (p : ℝ × ℝ) : ℝ :=
  if (p.1 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ p.2 ∈ Set.Icc (0 : ℝ) (1 / 2)) ∨
      (p.1 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1) then 2 else 0

/-- Symmetry of `checkerboardDiagCopula` under coordinate swap. -/
theorem checkerboardDiagCopula_swap : checkerboardDiagCopula.swap = checkerboardDiagCopula := by
  rw [checkerboardDiagCopula_def, Copula.swap_checkerboardPerm]
  rfl

private lemma checkerboardDiagCopula_eval {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    checkerboardDiagCopula.cdf x y =
      2 * min x (1 / 2) * min y (1 / 2) + 2 * max 0 (x - 1 / 2) * max 0 (y - 1 / 2) := by
  have hc0 : ∀ {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1),
      (cellCoverage 2 0 ⟨z, hz⟩ : ℝ) = 2 * min z (1 / 2) := by
    intro z hz
    rw [coe_cellCoverage, Set.coe_projIcc]
    simp only [Nat.cast_ofNat, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, sub_zero]
    rw [max_eq_right (le_min zero_le_one (by linarith [hz.1]))]
    rcases le_total z (1 / 2) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]
    · rw [min_eq_right h, min_eq_left (by linarith)]; norm_num
  have hc1 : ∀ {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1),
      (cellCoverage 2 1 ⟨z, hz⟩ : ℝ) = 2 * max 0 (z - 1 / 2) := by
    intro z hz
    rw [coe_cellCoverage, Set.coe_projIcc]
    simp only [Nat.cast_ofNat, Fin.val_one, Nat.cast_one]
    rw [min_eq_right (by linarith [hz.2])]
    rcases le_total z (1 / 2) with h | h
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), mul_zero]
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  rw [Copula.cdf_of_mem_Icc _ hx hy, checkerboardDiagCopula_def, Copula.checkerboardPerm_apply,
    Fin.sum_univ_two, Equiv.Perm.one_apply, Equiv.Perm.one_apply,
    hc0 hx, hc0 hy, hc1 hx, hc1 hy]
  norm_num; ring

/-- The joint CDF of `checkerboardDiagCopula` on `[0, 1]^2` is the Lebesgue integral of
`checkerboardDiagDensity`. -/
theorem cdf_checkerboardDiagCopula_eq_setIntegral {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    checkerboardDiagCopula.cdf x y =
      ∫ p in Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y, checkerboardDiagDensity p := by
  let S₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)
  let S₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) 1
  have hS₁ : MeasurableSet S₁ := measurableSet_Icc.prod measurableSet_Icc
  have hS₂ : MeasurableSet S₂ := measurableSet_Icc.prod measurableSet_Icc
  have hS₁_fin : volume S₁ ≠ ⊤ := by
    simp only [S₁, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hS₂_fin : volume S₂ ≠ ⊤ := by
    simp only [S₂, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hint1 : IntegrableOn (S₁.indicator fun _ : ℝ × ℝ ↦ (2 : ℝ))
      (Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y) :=
    ((integrableOn_const (C := (2 : ℝ)) hS₁_fin).integrable_indicator hS₁).integrableOn
  have hint2 : IntegrableOn (S₂.indicator fun _ : ℝ × ℝ ↦ (2 : ℝ))
      (Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y) :=
    ((integrableOn_const (C := (2 : ℝ)) hS₂_fin).integrable_indicator hS₂).integrableOn
  have hsing : volume (({((1 / 2 : ℝ), (1 / 2 : ℝ))} : Set (ℝ × ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, ← Set.singleton_prod_singleton, Measure.prod_prod]
    simp
  have hae : ∀ᵐ p ∂volume,
      checkerboardDiagDensity p =
        S₁.indicator (fun _ ↦ (2 : ℝ)) p + S₂.indicator (fun _ ↦ (2 : ℝ)) p := by
    have hnot : ∀ᵐ p ∂volume, p ≠ ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
      simpa [ae_iff] using hsing
    filter_upwards [hnot] with p hp
    by_cases h1 : p ∈ S₁ <;> by_cases h2 : p ∈ S₂
    · exfalso; apply hp; ext
      · exact le_antisymm h1.1.2 h2.1.1
      · exact le_antisymm h1.2.2 h2.2.1
    · have hp1 : p.1 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ p.2 ∈ Set.Icc (0 : ℝ) (1 / 2) := h1
      rw [checkerboardDiagDensity, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hp1)),
        Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
    · have hp2 : p.1 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 := h2
      rw [checkerboardDiagDensity, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hp2)),
        Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
    · have hno : ¬ ((p.1 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ p.2 ∈ Set.Icc (0 : ℝ) (1 / 2)) ∨
          (p.1 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1)) := not_or.mpr ⟨h1, h2⟩
      rw [checkerboardDiagDensity, ite_eq_right_of_eq_false _ _ (eq_false hno),
        Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
  rw [setIntegral_congr_ae (measurableSet_Icc.prod measurableSet_Icc) (hae.mono fun _ h _ ↦ h),
    integral_add hint1 hint2,
    setIntegral_indicator hS₁, setIntegral_indicator hS₂]
  have hinter1 : (Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y) ∩ S₁ =
      Set.Icc (0 : ℝ) (min x (1 / 2)) ×ˢ Set.Icc (0 : ℝ) (min y (1 / 2)) := by
    ext ⟨a, b⟩
    simp only [S₁, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, le_min_iff]
    tauto
  have hinter2 : (Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y) ∩ S₂ =
      Set.Icc (1 / 2 : ℝ) x ×ˢ Set.Icc (1 / 2 : ℝ) y := by
    ext ⟨a, b⟩
    simp only [S₂, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun ⟨⟨⟨_, hax⟩, ⟨_, hby⟩⟩, ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩⟩ ↦ ⟨⟨ha1, hax⟩, ⟨hb1, hby⟩⟩,
      fun ⟨⟨ha1, hax⟩, ⟨hb1, hby⟩⟩ ↦
        ⟨⟨⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha1, hax⟩,
          ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hb1, hby⟩⟩,
         ⟨⟨ha1, hax.trans hx.2⟩, ⟨hb1, hby.trans hy.2⟩⟩⟩⟩
  have hmax_x : (ENNReal.ofReal (x - 1 / 2)).toReal = max 0 (x - 1 / 2) := by
    rcases le_total 0 (x - 1 / 2) with h | h
    · rw [ENNReal.toReal_ofReal h, max_eq_right h]
    · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, max_eq_left h]
  have hmax_y : (ENNReal.ofReal (y - 1 / 2)).toReal = max 0 (y - 1 / 2) := by
    rcases le_total 0 (y - 1 / 2) with h | h
    · rw [ENNReal.toReal_ofReal h, max_eq_right h]
    · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, max_eq_left h]
  rw [hinter1, hinter2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    measureReal_def, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
    sub_zero, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (le_min hx.1 (by norm_num)),
    ENNReal.toReal_ofReal (le_min hy.1 (by norm_num)),
    hmax_x, hmax_y, checkerboardDiagCopula_eval hx hy]
  ring

/-- **Checkerboard non-differentiability (`copula_density.tex`, lines 217, 468)**: for every
`v ∈ (0, 1)` with `v ≠ 1 / 2`, the first partial derivative of `checkerboardDiagCopula` fails to
exist along the line `u = 1 / 2`. -/
theorem not_differentiableAt_checkerboardDiagCopula_left {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (hv_ne : v ≠ 1 / 2) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ checkerboardDiagCopula.cdf t v) (1 / 2) := by
  intro hdiff
  rcases lt_or_gt_of_ne hv_ne with hv_lt | hv_gt
  · have hleft : (fun t : ℝ ↦ checkerboardDiagCopula.cdf t v) =ᶠ[𝓝[<] (1 / 2 : ℝ)]
        fun t : ℝ ↦ (2 * v) * t := by
      have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2 : ℝ) :=
        Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [hmem] with t ht
      rw [checkerboardDiagCopula_eval ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩ ⟨hv.1.le, hv.2.le⟩,
        min_eq_left ht.2.le, min_eq_left hv_lt.le,
        max_eq_left (by linarith [ht.2]), max_eq_left (by linarith [hv_lt])]
      ring
    have hright : (fun t : ℝ ↦ checkerboardDiagCopula.cdf t v) =ᶠ[𝓝[>] (1 / 2 : ℝ)]
        fun _ : ℝ ↦ v := by
      have hmem : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[>] (1 / 2 : ℝ) :=
        Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)
      filter_upwards [hmem] with t ht
      have hmv : max 0 (v - 1 / 2) = 0 := max_eq_left (by linarith [hv_lt])
      rw [checkerboardDiagCopula_eval ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1.le, ht.2.le⟩
          ⟨hv.1.le, hv.2.le⟩,
        min_eq_right ht.1.le, min_eq_left hv_lt.le, hmv, mul_zero]
      ring
    have hdL : HasDerivWithinAt (fun t : ℝ ↦ checkerboardDiagCopula.cdf t v)
        (2 * v) (Set.Iio (1 / 2)) (1 / 2) :=
      ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * v)).congr_deriv
        (by ring)).hasDerivWithinAt).congr_of_eventuallyEq hleft (by
        rw [checkerboardDiagCopula_eval ⟨by norm_num, by norm_num⟩ ⟨hv.1.le, hv.2.le⟩,
          min_self, min_eq_left hv_lt.le, sub_self, max_self, mul_zero, zero_mul, add_zero]
        dsimp; ring)
    have hdR : HasDerivWithinAt (fun t : ℝ ↦ checkerboardDiagCopula.cdf t v)
        0 (Set.Ioi (1 / 2)) (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) v).hasDerivWithinAt.congr_of_eventuallyEq
        hright (by
          rw [checkerboardDiagCopula_eval ⟨by norm_num, by norm_num⟩ ⟨hv.1.le, hv.2.le⟩,
            min_self, min_eq_left hv_lt.le, sub_self, max_self, mul_zero, zero_mul, add_zero]
          ring)
    have hL := (uniqueDiffWithinAt_Iio (1 / 2 : ℝ)).eq_deriv _ hdL
      hdiff.hasDerivAt.hasDerivWithinAt
    have hR := (uniqueDiffWithinAt_Ioi (1 / 2 : ℝ)).eq_deriv _ hdR
      hdiff.hasDerivAt.hasDerivWithinAt
    linarith [hv.1]
  · have hleft : (fun t : ℝ ↦ checkerboardDiagCopula.cdf t v) =ᶠ[𝓝[<] (1 / 2 : ℝ)]
        fun t : ℝ ↦ t := by
      have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[<] (1 / 2 : ℝ) :=
        Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [hmem] with t ht
      rw [checkerboardDiagCopula_eval ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩ ⟨hv.1.le, hv.2.le⟩,
        min_eq_left ht.2.le, min_eq_right hv_gt.le,
        max_eq_left (by linarith [ht.2])]
      ring
    have hright : (fun t : ℝ ↦ checkerboardDiagCopula.cdf t v) =ᶠ[𝓝[>] (1 / 2 : ℝ)]
        fun t : ℝ ↦ (2 * v - 1) * t + (1 - v) := by
      have hmem : Set.Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[>] (1 / 2 : ℝ) :=
        Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)
      filter_upwards [hmem] with t ht
      rw [checkerboardDiagCopula_eval ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1.le, ht.2.le⟩
          ⟨hv.1.le, hv.2.le⟩,
        min_eq_right ht.1.le, min_eq_right hv_gt.le,
        max_eq_right (by linarith [ht.1]), max_eq_right (by linarith [hv_gt])]
      ring
    have hdL : HasDerivWithinAt (fun t : ℝ ↦ checkerboardDiagCopula.cdf t v)
        1 (Set.Iio (1 / 2)) (1 / 2) :=
      (hasDerivAt_id (1 / 2 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hleft (by
        rw [checkerboardDiagCopula_eval ⟨by norm_num, by norm_num⟩ ⟨hv.1.le, hv.2.le⟩,
          min_self, min_eq_right hv_gt.le, sub_self, max_self, mul_zero, zero_mul, add_zero]
        norm_num)
    have hdR : HasDerivWithinAt (fun t : ℝ ↦ checkerboardDiagCopula.cdf t v)
        (2 * v - 1) (Set.Ioi (1 / 2)) (1 / 2) :=
      ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * v - 1)).add_const (1 - v)).congr_deriv
        (by ring)).hasDerivWithinAt.congr_of_eventuallyEq hright (by
        rw [checkerboardDiagCopula_eval ⟨by norm_num, by norm_num⟩ ⟨hv.1.le, hv.2.le⟩,
          min_self, min_eq_right hv_gt.le, sub_self, max_self, mul_zero, zero_mul, add_zero]
        dsimp; ring)
    have hL := (uniqueDiffWithinAt_Iio (1 / 2 : ℝ)).eq_deriv _ hdL
      hdiff.hasDerivAt.hasDerivWithinAt
    have hR := (uniqueDiffWithinAt_Ioi (1 / 2 : ℝ)).eq_deriv _ hdR
      hdiff.hasDerivAt.hasDerivWithinAt
    linarith [hv.2]

/-- Symmetric non-differentiability of `checkerboardDiagCopula` in the second coordinate at
`1 / 2` for every `u ∈ (0, 1) \ {1 / 2}`. -/
theorem not_differentiableAt_checkerboardDiagCopula_right {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hu_ne : u ≠ 1 / 2) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ checkerboardDiagCopula.cdf u t) (1 / 2) := by
  have heq : (fun t : ℝ ↦ checkerboardDiagCopula.cdf u t) =
      fun t : ℝ ↦ checkerboardDiagCopula.cdf t u := by
    ext t
    have h := congrArg (fun C : Copula ↦ C.cdf t u) checkerboardDiagCopula_swap
    simpa [Copula.cdf_def, Copula.swap_apply] using h
  rw [heq]
  exact not_differentiableAt_checkerboardDiagCopula_left hu hu_ne

/-! ### 2. Bivariate `∗`-Product and Non-Closure of `𝒞` (Section 4) -/

/-- Underlying function of the bivariate copula `∗`-product `(A * B)(u, v)` defined via the
canonical conditional CDF kernels `A.swap.condCdf` and `B.condCdf`:
`(A * B)(u, v) = ∫ t in [0, 1], ∂₂ A(u, t) * ∂₁ B(t, v) dt`. -/
def copulaStarProductFun (A B : Copula) (u v : unitInterval) : ℝ :=
  ∫ t in Set.Icc (0 : ℝ) 1, A.swap.condCdf t u * B.condCdf t v

private lemma integrableOn_condCdf_mul_condCdf (A B : Copula) (x y : ℝ) :
    IntegrableOn (fun t : ℝ ↦ A.swap.condCdf t x * B.condCdf t y) (Set.Icc (0 : ℝ) 1) := by
  have hmeas : Measurable (fun t : ℝ ↦ A.swap.condCdf t x * B.condCdf t y) :=
    (A.swap.measurable_condCdf_left x).mul (B.measurable_condCdf_left y)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ ?_)
  have hA := (A.swap.isUnitCdf_condCdf t).mem_Icc x
  have hB := (B.isUnitCdf_condCdf t).mem_Icc y
  rw [Real.norm_of_nonneg (mul_nonneg hA.1 hB.1)]
  exact (mul_le_mul hA.2 hB.2 hB.1 zero_le_one).trans_eq (one_mul 1)

private lemma ae_condCdf_zero_eq_zero (C : Copula) :
    (fun t : ℝ ↦ C.condCdf t 0) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun t : ℝ ↦ C.condCdf t 0 :=
    Eventually.of_forall fun t ↦ (C.isUnitCdf_condCdf t).mem_Icc 0 |>.1
  have hint : IntegrableOn (fun t : ℝ ↦ C.condCdf t 0) (Set.Icc (0 : ℝ) 1) := by
    refine Integrable.of_bound (C.measurable_condCdf_left 0).aestronglyMeasurable 1
      (Eventually.of_forall fun t ↦ ?_)
    have hC := (C.isUnitCdf_condCdf t).mem_Icc 0
    rw [Real.norm_of_nonneg hC.1]
    exact hC.2
  have hzero : (∫ t in Set.Icc (0 : ℝ) 1, C.condCdf t 0) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      C.isCopulaKernel_condCdf.integral_eq ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩,
      C.cdf_of_nonpos_right 1 le_rfl]
  exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero

private lemma isCopula_copulaStarProductFun (A B : Copula) :
    IsCopula (copulaStarProductFun A B) := by
  rw [isCopula_iff]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · have hae : (fun t : ℝ ↦ A.swap.condCdf t u * B.condCdf t ((0 : unitInterval) : ℝ)) =ᵐ[
        volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
      filter_upwards [ae_condCdf_zero_eq_zero B] with t ht
      simp [ht]
    dsimp only [copulaStarProductFun]
    rw [setIntegral_congr_ae measurableSet_Icc (by
      rwa [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae)]
    simp only [Pi.zero_apply, integral_zero]
  · have hae : (fun t : ℝ ↦ A.swap.condCdf t ((0 : unitInterval) : ℝ) * B.condCdf t v) =ᵐ[
        volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
      filter_upwards [ae_condCdf_zero_eq_zero A.swap] with t ht
      simp [ht]
    dsimp only [copulaStarProductFun]
    rw [setIntegral_congr_ae measurableSet_Icc (by
      rwa [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae)]
    simp only [Pi.zero_apply, integral_zero]
  · dsimp only [copulaStarProductFun]
    simp_rw [Set.Icc.coe_one, B.condCdf_one, mul_one]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      A.swap.isCopulaKernel_condCdf.integral_eq ⟨zero_le_one, le_rfl⟩ u.2,
      A.swap.cdf_of_one_le_left le_rfl, Set.projIcc_val]
  · dsimp only [copulaStarProductFun]
    simp_rw [Set.Icc.coe_one, A.swap.condCdf_one, one_mul]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      B.isCopulaKernel_condCdf.integral_eq ⟨zero_le_one, le_rfl⟩ v.2,
      B.cdf_of_one_le_left le_rfl, Set.projIcc_val]
  · dsimp only [copulaStarProductFun]
    have hi22 := integrableOn_condCdf_mul_condCdf A B u₂ v₂
    have hi21 := integrableOn_condCdf_mul_condCdf A B u₂ v₁
    have hi12 := integrableOn_condCdf_mul_condCdf A B u₁ v₂
    have hi11 := integrableOn_condCdf_mul_condCdf A B u₁ v₁
    have h22_21 : IntegrableOn
        (fun t : ℝ ↦ A.swap.condCdf t u₂ * B.condCdf t v₂ - A.swap.condCdf t u₂ * B.condCdf t v₁)
        (Set.Icc (0 : ℝ) 1) := hi22.sub hi21
    have h12' : IntegrableOn
        (fun t : ℝ ↦ A.swap.condCdf t u₂ * B.condCdf t v₂ -
          A.swap.condCdf t u₂ * B.condCdf t v₁ - A.swap.condCdf t u₁ * B.condCdf t v₂)
        (Set.Icc (0 : ℝ) 1) := h22_21.sub hi12
    rw [← integral_sub hi22 hi21, ← integral_sub h22_21 hi12, ← integral_add h12' hi11]
    refine setIntegral_nonneg measurableSet_Icc fun t _ ↦ ?_
    have hfac : A.swap.condCdf t u₂ * B.condCdf t v₂ - A.swap.condCdf t u₂ * B.condCdf t v₁ -
          A.swap.condCdf t u₁ * B.condCdf t v₂ + A.swap.condCdf t u₁ * B.condCdf t v₁ =
        (A.swap.condCdf t u₂ - A.swap.condCdf t u₁) * (B.condCdf t v₂ - B.condCdf t v₁) := by
      ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr ((A.swap.isUnitCdf_condCdf t).monotone hu))
      (sub_nonneg.mpr ((B.isUnitCdf_condCdf t).monotone hv))

/-- The **bivariate copula `∗`-product** `A * B` (Darsow–Nguyen–Olsen product), obtained by
integrating `A.swap.condCdf t u * B.condCdf t v` over `t ∈ [0, 1]`. -/
def copulaStarProduct (A B : Copula) : Copula :=
  Copula.ofIsCopula (copulaStarProductFun A B) (isCopula_copulaStarProductFun A B)

/-- Pointwise evaluation of `copulaStarProduct`. -/
@[simp, grind =]
theorem copulaStarProduct_apply (A B : Copula) (u v : unitInterval) :
    copulaStarProduct A B u v =
      ∫ t in Set.Icc (0 : ℝ) 1, A.swap.condCdf t u * B.condCdf t v :=
  Copula.ofIsCopula_apply _ _ u v

/-- Symmetry of `bivariateCopulaOfDensity f hf` under coordinate transposition. -/
theorem bivariateCopulaOfDensity_swap {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (bivariateCopulaOfDensity f hf).swap = bivariateCopulaOfDensity f hf := by
  ext u v
  rw [Copula.swap_apply, bivariateCopulaOfDensity_apply, bivariateCopulaOfDensity_apply]
  have hperm := congrArg (fun C : MultivariateCopula 2 ↦ C ![v, u])
    (copulaOfDensity_perm (d := 2) le_rfl hf (Equiv.swap 0 1))
  rw [MultivariateCopula.perm_apply] at hperm
  have heq : ![v, u] ∘ (Equiv.swap (0 : Fin 2) 1) = ![u, v] := by
    ext i; fin_cases i <;> simp
  rw [heq] at hperm
  exact hperm.symm

private lemma firstPartialCopula_two_eq_integral (f : ℝ → ℝ) (t u : ℝ) :
    firstPartialCopula f 0 ![t, u] = ∫ s in Set.Icc (0 : ℝ) u, f (Int.fract (s + t)) := by
  let J : Finset (Fin 2) := Finset.univ.erase (0 : Fin 2)
  let e : Fin 1 ≃ J :=
    { toFun := fun _ ↦ ⟨1, by decide⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        fin_cases x
        · exact False.elim (Finset.notMem_erase 0 _ hx)
        · rfl) }
  let ψ₁ : (Fin 1 → ℝ) ≃ᵐ (J → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) e
  let ψ₂ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let ψ : ℝ ≃ᵐ (J → ℝ) := ψ₂.symm.trans ψ₁
  have hmp : MeasurePreserving ψ volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : J ↦ ℝ) e).comp
      (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hψ_apply : ∀ (s : ℝ) (j : J), ψ s j = s := by
    intro s j
    obtain ⟨r, rfl⟩ := e.surjective j
    change Equiv.piCongrLeft (fun _ : J ↦ ℝ) e (ψ₂.symm s) (e r) = s
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  have hpre : ψ ⁻¹' (Set.univ.pi fun i : J ↦ Set.Icc (0 : ℝ) (![t, u] i.1)) =
      Set.Icc (0 : ℝ) u := by
    ext s
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h ↦ ?_, fun hs j ↦ ?_⟩
    · simpa [hψ_apply s ⟨1, by decide⟩] using h ⟨1, by decide⟩
    · have hj : j.1 = 1 := by
        rcases j with ⟨x, hx⟩
        fin_cases x
        · exact False.elim (Finset.notMem_erase 0 _ hx)
        · rfl
      rw [hψ_apply s j, hj]
      exact hs
  rw [firstPartialCopula_def, sliceBoxIntegral_def,
    ← hmp.setIntegral_preimage_emb ψ.measurableEmbedding
      (fun z : J → ℝ ↦ copulaDensityReal f (mergeSlice J z fun k ↦ ![t, u] k.1)) _, hpre]
  congr 1 with s
  rw [copulaDensityReal_apply, Fin.sum_univ_two]
  have h0 : (0 : Fin 2) ∉ J := Finset.notMem_erase 0 _
  have h1 : (1 : Fin 2) ∈ J := by decide
  rw [mergeSlice_of_notMem _ _ _ h0, mergeSlice_of_mem _ _ _ h1, hψ_apply s ⟨1, h1⟩]
  simp [add_comm]

private lemma firstPartialCopula_two_mono_right {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {t v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) (hv₂ : v₂ ≤ 1) :
    firstPartialCopula f 0 ![t, v₁] ≤ firstPartialCopula f 0 ![t, v₂] := by
  rw [firstPartialCopula_two_eq_integral, firstPartialCopula_two_eq_integral]
  refine setIntegral_mono_set
    ((integrableOn_Icc_fract_add_const hf.integrableOn t).mono_set
      fun s hs ↦ ⟨hs.1, hs.2.trans hv₂⟩)
    (Eventually.of_forall fun s ↦ hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    (Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans hv⟩)

/-- Exact identification of the canonical conditional CDF kernel of `bivariateCopulaOfDensity f hf`
on `(0, 1) × [0, 1]` with `firstPartialCopula f 0`. -/
theorem condCdf_bivariateCopulaOfDensity {f : ℝ → ℝ} (hf : IsUnitDensity f)
    {t v : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (bivariateCopulaOfDensity f hf).condCdf t v = firstPartialCopula f 0 ![t, v] := by
  have hderiv_q : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      deriv (fun x : ℝ ↦ (bivariateCopulaOfDensity f hf).cdf x q) t =
        firstPartialCopula f 0 ![t, q] := by
    intro q hq
    have hfun : (fun x : ℝ ↦ (bivariateCopulaOfDensity f hf).cdf x q) =
        fun x : ℝ ↦ copulaOfDensity 2 le_rfl f hf
          (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update ![t, q] 0 x i)) := by
      ext x
      rw [Copula.cdf_def, bivariateCopulaOfDensity_apply]
      congr 1
      ext i
      fin_cases i <;> simp
    have hmem : ![t, q] ∈ vSet 2 0 :=
      mem_vSet.mpr ⟨fun i ↦ by fin_cases i <;> [exact ⟨ht.1.le, ht.2.le⟩; exact hq], ht⟩
    have hder := deriv_copulaOfDensityFun le_rfl hf 0 hmem
    change deriv (fun x : ℝ ↦ copulaOfDensity 2 le_rfl f hf
      (fun i ↦ Set.projIcc 0 1 zero_le_one (Function.update ![t, q] 0 x i))) t =
      firstPartialCopula f 0 ![t, q] at hder
    rw [hfun, hder]
  rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · rw [(bivariateCopulaOfDensity f hf).condCdf_one t, firstPartialCopula_two_eq_integral]
    simpa [add_comm] using
      ((integral_Icc_fract_add_const hf.integrableOn t).trans hf.integral_eq_one).symm
  · rw [Copula.condCdf_def, ite_eq_right (not_lt.mpr hv.1), ite_eq_right (not_le.mpr hv1)]
    have hterm : ∀ q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1},
        max 0 (min (deriv (fun x : ℝ ↦ (bivariateCopulaOfDensity f hf).cdf x (q : ℝ)) t) 1) =
          firstPartialCopula f 0 ![t, (q : ℝ)] := by
      intro q
      have hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨hv.1.trans q.2.1.le, q.2.2⟩
      have hfp := firstPartialCopula_mem_Icc le_rfl hf 0
        (u := ![t, (q : ℝ)]) (fun i ↦ by fin_cases i <;> [exact ⟨ht.1.le, ht.2.le⟩; exact hq])
      rw [hderiv_q (q : ℝ) hq, min_eq_left hfp.2, max_eq_right hfp.1]
    simp_rw [hterm]
    have hne : Nonempty {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} :=
      ⟨⟨1, by exact_mod_cast hv1, by norm_num⟩⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_ciInf fun q ↦ ?_)
    · have hcont : Continuous (fun y : ℝ ↦ firstPartialCopula f 0 ![t, y]) := by
        refine (continuous_firstPartialCopula_univ le_rfl hf 0).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact continuous_const
        · exact continuous_id
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := v)) ε hε
      obtain ⟨q, hqv, hqlt⟩ := exists_rat_btwn (lt_min hv1 (lt_add_of_pos_right v hδ0))
      have hq1 : (q : ℝ) ≤ 1 := hqlt.le.trans (min_le_left _ _)
      have hdist : dist (q : ℝ) v < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqv)]
        linarith [hqlt.trans_le (min_le_right _ _)]
      have hlt_eps := hδ hdist
      rw [Real.dist_eq] at hlt_eps
      have hbdd : BddBelow (Set.range fun r : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1} ↦
          firstPartialCopula f 0 ![t, (r : ℝ)]) := by
        refine ⟨(0 : ℝ), ?_⟩
        rintro _ ⟨r, rfl⟩
        exact (firstPartialCopula_mem_Icc le_rfl hf 0
          (fun i ↦ by
            fin_cases i
            · exact ⟨ht.1.le, ht.2.le⟩
            · exact ⟨hv.1.trans r.2.1.le, r.2.2⟩)).1
      have hci : (⨅ q : {q : ℚ // v < (q : ℝ) ∧ (q : ℝ) ≤ 1},
            firstPartialCopula f 0 ![t, (q : ℝ)]) ≤ firstPartialCopula f 0 ![t, (q : ℝ)] :=
        ciInf_le hbdd ⟨q, hqv, hq1⟩
      linarith [le_abs_self (firstPartialCopula f 0 ![t, (q : ℝ)] -
        firstPartialCopula f 0 ![t, v])]
    · exact firstPartialCopula_two_mono_right hf q.2.1.le q.2.2

/-- Exact formula for Spearman's `ρ` of the `∗`-square `C_f * C_f`:
`ρ(C_f * C_f) = 12 * ∫ t in [0, 1], (∫ u in [0, 1], firstPartialCopula f 0 ![t, u] du)^2 dt - 3`. -/
theorem spearmanRho_copulaStarProduct_bivariateCopulaOfDensity {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    (copulaStarProduct (bivariateCopulaOfDensity f hf)
        (bivariateCopulaOfDensity f hf)).spearmanRho =
      12 * (∫ t in Set.Icc (0 : ℝ) 1,
          (∫ u in Set.Icc (0 : ℝ) 1, firstPartialCopula f 0 ![t, u]) ^ 2) - 3 := by
  let C := bivariateCopulaOfDensity f hf
  let g : ℝ → ℝ → ℝ := fun t u ↦ firstPartialCopula f 0 ![t, u]
  have hg_cont : Continuous (Function.uncurry g) := by
    refine (continuous_firstPartialCopula_univ le_rfl hf 0).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hg_ae : ∀ {u : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 →
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), C.condCdf t u = g t u := by
    intro u hu
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)] with t ht ht_icc
    exact condCdf_bivariateCopulaOfDensity hf (ht.mpr ht_icc) hu
  have hcdf_eq : ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      (copulaStarProduct C C).cdf z.1 z.2 = ∫ t in Set.Icc (0 : ℝ) 1, g t z.1 * g t z.2 := by
    intro z hz
    rw [Copula.cdf_of_mem_Icc _ hz.1 hz.2, copulaStarProduct_apply,
      bivariateCopulaOfDensity_swap hf]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hae1 := hg_ae hz.1
    have hae2 := hg_ae hz.2
    rw [ae_restrict_iff' measurableSet_Icc] at hae1 hae2
    filter_upwards [hae1, hae2] with t ht1 ht2 ht_icc
    rw [ht1 ht_icc, ht2 ht_icc]
  rw [Copula.spearmanRho_eq_setIntegral,
    setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) hcdf_eq]
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let μS : Measure (ℝ × ℝ) := volume.restrict S
  let μI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfinS : IsFiniteMeasure μS := ⟨by
    rw [Measure.restrict_apply_univ]
    simp only [S, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (by simp)⟩
  have hfinI : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hcont_prod : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ g p.2 p.1.1 * g p.2 p.1.2) :=
    (hg_cont.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).mul
      (hg_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ g p.2 p.1.1 * g p.2 p.1.2) (μS.prod μI) := by
    have hint0 : IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.2 p.1.1 * g p.2 p.1.2)
        (S ×ˢ Set.Icc (0 : ℝ) 1) :=
      hcont_prod.continuousOn.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
    simpa only [IntegrableOn, μS, μI, Measure.prod_restrict, ← Measure.volume_eq_prod] using hint0
  change 12 * (∫ z, ∫ t, g t z.1 * g t z.2 ∂μI ∂μS) - 3 = _
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ t : ℝ, (∫ z in S, g t z.1 * g t z.2) =
      (∫ u in Set.Icc (0 : ℝ) 1, g t u) ^ 2 := by
    intro t
    dsimp only [S]
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (f := g t) (g := g t)
      (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1), sq]
  rw [show (∫ t, ∫ z, g t z.1 * g t z.2 ∂μS ∂μI) =
      ∫ t in Set.Icc (0 : ℝ) 1, ∫ z in S, g t z.1 * g t z.2 from rfl]
  simp_rw [hinner]
  dsimp only [g]

/-- Explicit lower bound for `f = concentratedZeroDensity 11 = 12 * 1_{[0, 1/12]}`:
`ρ(C_f * C_f) ≥ 899 / 1728 > 1 / 2`. -/
theorem spearmanRho_copulaStarProduct_concentratedZeroEleven :
    899 / 1728 ≤
      (copulaStarProduct
        (bivariateCopulaOfDensity (concentratedZeroDensity 11)
          (isUnitDensity_concentratedZeroDensity 11))
        (bivariateCopulaOfDensity (concentratedZeroDensity 11)
          (isUnitDensity_concentratedZeroDensity 11))).spearmanRho := by
  let f := concentratedZeroDensity 11
  have hf := isUnitDensity_concentratedZeroDensity 11
  rw [spearmanRho_copulaStarProduct_bivariateCopulaOfDensity hf]
  have hf_val : ∀ x : ℝ, f x = if x ∈ Set.Icc (0 : ℝ) (1 / 12) then 12 else 0 := fun x ↦ by
    simp only [f, concentratedZeroDensity_apply]
    norm_num
  have hinner_val : ∀ {t : ℝ}, t ∈ Set.Ioo (1 / 12 : ℝ) 1 →
      (∫ u in Set.Icc (0 : ℝ) 1, firstPartialCopula f 0 ![t, u]) = t - 1 / 24 := by
    intro t ht
    have hfun : ∀ u : ℝ, firstPartialCopula f 0 ![t, u] =
        ∫ s in Set.Icc (0 : ℝ) u, f (Int.fract (s + t)) :=
      fun u ↦ firstPartialCopula_two_eq_integral f t u
    simp_rw [hfun]
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hf_int : IntegrableOn (fun s : ℝ ↦ f (Int.fract (s + t))) (Set.Icc (0 : ℝ) 1) := by
      simpa only [add_comm] using integrableOn_Icc_fract_add_const hf.integrableOn t
    have hcongr : EqOn (fun u : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) u, f (Int.fract (s + t)))
        (fun u : ℝ ↦ ∫ s in Set.Icc (0 : ℝ) 1, (Set.Iic u).indicator
          (fun s ↦ f (Int.fract (s + t))) s) (Set.Icc (0 : ℝ) 1) := by
      intro u hu
      dsimp only
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic u = Set.Icc (0 : ℝ) u := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
        exact ⟨fun ⟨⟨hs0, _⟩, hsu⟩ ↦ ⟨hs0, hsu⟩, fun ⟨hs0, hsu⟩ ↦ ⟨⟨hs0, hsu.trans hu.2⟩, hsu⟩⟩
      rw [setIntegral_indicator measurableSet_Iic, hinter]
    have haesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (Set.Iic p.1).indicator (fun s ↦ f (Int.fract (s + t))) p.2) (μ.prod μ) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      exact ((hf.measurable.comp (Measurable.fract (measurable_snd.add measurable_const))).indicator
        hset).aestronglyMeasurable
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        (Set.Iic p.1).indicator (fun s ↦ f (Int.fract (s + t))) p.2) (μ.prod μ) := by
      refine (hf_int.comp_snd (μ := μ)).mono' haesm (Eventually.of_forall fun p ↦ ?_)
      have hnn : ∀ s : ℝ, 0 ≤ f (Int.fract (s + t)) := fun s ↦
        hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun s _ ↦ hnn s) p.2)]
      exact Set.indicator_le_self' (fun s _ ↦ hnn s) p.2
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    change ∫ u, ∫ s, (Set.Iic u).indicator (fun s ↦ f (Int.fract (s + t))) s ∂μ ∂μ = _
    rw [integral_integral_swap hint_prod]
    change ∫ s in Set.Icc (0 : ℝ) 1, ∫ u in Set.Icc (0 : ℝ) 1,
        (Set.Iic u).indicator (fun s ↦ f (Int.fract (s + t))) s = t - 1 / 24
    have hswap : EqOn
        (fun s : ℝ ↦ ∫ u in Set.Icc (0 : ℝ) 1,
          (Set.Iic u).indicator (fun s ↦ f (Int.fract (s + t))) s)
        (fun s : ℝ ↦ (Set.Icc (1 - t) (1 - t + 1 / 12)).indicator (fun y ↦ 12 * (1 - y)) s)
        (Set.Icc (0 : ℝ) 1) := by
      intro s hs
      have hflip : ∀ u : ℝ, (Set.Iic u).indicator (fun s ↦ f (Int.fract (s + t))) s =
          (Set.Ici s).indicator (fun _ ↦ f (Int.fract (s + t))) u := by
        intro u
        by_cases hsu : s ≤ u
        · have h1 : s ∈ Set.Iic u := hsu
          have h2 : u ∈ Set.Ici s := hsu
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : s ∉ Set.Iic u := hsu
          have h2 : u ∉ Set.Ici s := hsu
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      simp_rw [hflip]
      rw [setIntegral_indicator (measurableSet_Ici (a := s))]
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici s = Set.Icc s 1 := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [hinter, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2), hf_val]
      by_cases hs_mem : s ∈ Set.Icc (1 - t) (1 - t + 1 / 12)
      · have hfr : Int.fract (s + t) = s + t - 1 := by
          have h1 : (s + t) = (s + t - 1) + (1 : ℤ) := by push_cast; ring
          nth_rw 1 [h1]
          rw [Int.fract_add_intCast,
            Int.fract_eq_self.mpr ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩]
        have hfr_mem : Int.fract (s + t) ∈ Set.Icc (0 : ℝ) (1 / 12) := by
          rw [hfr]; exact ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
        rw [Set.indicator_of_mem hs_mem, ite_eq_left_of_eq_true _ _ (eq_true hfr_mem)]
        ring
      · rw [Set.indicator_of_notMem hs_mem]
        have hnot : Int.fract (s + t) ∉ Set.Icc (0 : ℝ) (1 / 12) := by
          simp only [Set.mem_Icc, not_and, not_le] at hs_mem ⊢
          rcases lt_or_ge s (1 - t) with hlt | hge
          · intro _
            have hfr : Int.fract (s + t) = s + t :=
              Int.fract_eq_self.mpr ⟨by linarith [hs.1, ht.1], by linarith⟩
            rw [hfr]; linarith [hs.1, ht.1]
          · have hgt : 1 - t + 1 / 12 < s := hs_mem hge
            intro _
            have hfr : Int.fract (s + t) = s + t - 1 := by
              have h1 : (s + t) = (s + t - 1) + (1 : ℤ) := by push_cast; ring
              nth_rw 1 [h1]
              rw [Int.fract_add_intCast,
                Int.fract_eq_self.mpr ⟨by linarith, by linarith [hs.2, ht.2]⟩]
            rw [hfr]; linarith
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Icc hswap, setIntegral_indicator measurableSet_Icc]
    have hinter_sub : Set.Icc (0 : ℝ) 1 ∩ Set.Icc (1 - t) (1 - t + 1 / 12) =
        Set.Icc (1 - t) (1 - t + 1 / 12) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [ht.2, h.1], by linarith [ht.1, h.2]⟩, h⟩⟩
    rw [hinter_sub, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hftc : (∫ s in (1 - t)..(1 - t + 1 / 12), 12 * (1 - s)) =
        (-6 * (1 - (1 - t + 1 / 12)) ^ 2) - (-6 * (1 - (1 - t)) ^ 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ -6 * (1 - s) ^ 2)
        (fun s _ ↦ ?_)
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      have hd : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - s) ^ 1 * (-1)) s :=
        (((hasDerivAt_id s).neg.const_add (1 : ℝ)).pow 2).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ by
            simp only [Pi.pow_apply, Pi.neg_apply, id_eq]; ring)
      exact (hd.const_mul (-6 : ℝ)).congr_deriv (by ring)
    rw [hftc]; ring
  have hint_sq : IntegrableOn
      (fun t : ℝ ↦ (∫ u in Set.Icc (0 : ℝ) 1, firstPartialCopula f 0 ![t, u]) ^ 2)
      (Set.Icc (0 : ℝ) 1) := by
    have hcont : Continuous (fun t : ℝ ↦
        (∫ u in Set.Icc (0 : ℝ) 1, firstPartialCopula f 0 ![t, u]) ^ 2) := by
      have hg_cont :
          Continuous (Function.uncurry fun t u : ℝ ↦ firstPartialCopula f 0 ![t, u]) := by
        refine (continuous_firstPartialCopula_univ le_rfl hf 0).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd
      have hlin : Continuous (fun t : ℝ ↦
          ∫ u in Set.Icc (0 : ℝ) 1, firstPartialCopula f 0 ![t, u]) := by
        refine continuous_iff_continuousAt.mpr fun t₀ ↦
          MeasureTheory.continuousAt_of_dominated
            (bound := fun _ ↦ (1 : ℝ))
            (F := fun t u ↦ firstPartialCopula f 0 ![t, u])
            (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
            (Eventually.of_forall fun t ↦
              (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ by
              rw [ae_restrict_iff' measurableSet_Icc]
              exact Eventually.of_forall fun u hu ↦ by
                have hmem := sliceBoxIntegral_mem_Icc (J := Finset.univ.erase (0 : Fin 2))
                  (by decide) hf ![t, u] ![t, u] (fun r hr ↦ by
                    fin_cases r
                    · exact False.elim (Finset.notMem_erase 0 _ hr)
                    · exact hu)
                rw [← firstPartialCopula_def] at hmem
                rw [Real.norm_of_nonneg hmem.1]
                exact hmem.2)
            (integrableOn_const (hs := by simp))
            (Eventually.of_forall fun u ↦
              (hg_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
      exact hlin.pow 2
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hmono_int : (∫ t in Set.Icc (1 / 12 : ℝ) 1,
        (∫ u in Set.Icc (0 : ℝ) 1, firstPartialCopula f 0 ![t, u]) ^ 2) ≤
      ∫ t in Set.Icc (0 : ℝ) 1,
        (∫ u in Set.Icc (0 : ℝ) 1, firstPartialCopula f 0 ![t, u]) ^ 2 :=
    setIntegral_mono_set hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun t ht ↦ ⟨(by norm_num : (0 : ℝ) ≤ 1 / 12).trans ht.1, ht.2⟩)
  have hsub_eval : (∫ t in Set.Icc (1 / 12 : ℝ) 1,
        (∫ u in Set.Icc (0 : ℝ) 1, firstPartialCopula f 0 ![t, u]) ^ 2) =
      6083 / 20736 := by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.Icc (1 / 12 : ℝ) 1 →
        (∫ u in Set.Icc (0 : ℝ) 1, firstPartialCopula f 0 ![t, u]) ^ 2 = (t - 1 / 24) ^ 2 := by
      filter_upwards [Ioo_ae_eq_Icc (a := (1 / 12 : ℝ)) (b := 1)] with t ht ht_icc
      rw [hinner_val (ht.mpr ht_icc)]
    rw [setIntegral_congr_ae measurableSet_Icc hae, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hftc : (∫ t in (1 / 12 : ℝ)..1, (t - 1 / 24) ^ 2) =
        ((1 - 1 / 24 : ℝ) ^ 3 / 3) - ((1 / 12 - 1 / 24 : ℝ) ^ 3 / 3) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ (t - 1 / 24) ^ 3 / 3) (fun t _ ↦ ?_)
        (((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _)
      have hd : HasDerivAt (fun x : ℝ ↦ (x - 1 / 24) ^ 3) (3 * (t - 1 / 24) ^ 2 * 1) t :=
        ((hasDerivAt_id t).sub_const _).pow 3
      exact (hd.div_const 3).congr_deriv (by ring)
    rw [hftc]; norm_num
  have hlow : (899 / 1728 : ℝ) = 12 * (6083 / 20736) - 3 := by norm_num
  dsimp only [f] at hmono_int hsub_eval
  rw [hlow, ← hsub_eval]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hmono_int (by norm_num : (0 : ℝ) ≤ 12)) 3

/-- **Section 4 (`copula_density.tex`, line 474), non-closure under the `∗`-product**:
the bivariate family `𝒞 = {bivariateCopulaOfDensity f hf}` is not closed under
`copulaStarProduct`. -/
theorem not_closed_under_starProduct_bivariateCopulaFamily :
    ∃ (f : ℝ → ℝ) (hf : IsUnitDensity f),
      ¬ ∃ (g : ℝ → ℝ) (hg : IsUnitDensity g),
        copulaStarProduct (bivariateCopulaOfDensity f hf) (bivariateCopulaOfDensity f hf) =
          bivariateCopulaOfDensity g hg := by
  refine ⟨concentratedZeroDensity 11, isUnitDensity_concentratedZeroDensity 11, ?_⟩
  rintro ⟨g, hg, hEq⟩
  have hrho_ge := spearmanRho_copulaStarProduct_concentratedZeroEleven
  have hrho_lt := (spearmanRho_bivariateCopulaOfDensity_mem_Ioo hg).2
  rw [hEq] at hrho_ge
  linarith

end Papers.arxiv_2204_04336
