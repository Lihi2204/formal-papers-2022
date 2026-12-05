module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.HeatFlow
public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Tsallis Differential Entropy, Cauchy Heat Solution, and DiBenedetto Uniqueness

Foundational definitions and PDE preliminaries from Section 1 of Li-Chang Hung,
*"Generalization of Completely Monotone Conjecture for Tsallis entropy"* (`arXiv:2212.09269v1`):
continuous Tsallis differential entropy $H_\alpha[w]$ and its Shannon limit $\alpha \to 1$, the
generalized Tsallis entropy for unnormalized densities, the Cauchy heat solution $u(t, x)$ solving
$u_t = \frac{1}{2} u_{xx}$ via `TauCeti.heatCauchyPotential` and
`InformationTheory.densityConv`, mass conservation, positivity, smoothness, and DiBenedetto's
uniqueness theorem for bounded continuous solutions.

## Main declarations

* `tsallisDiffEntropy`, `generalizedTsallisDiffEntropy`, `hasDerivAt_integral_rpow_one`,
  `tendsto_tsallisDiffEntropy_one`
* `heatSolution`, `heatSolution_eq_convolution`, `heatSolution_eq_densityConv`
* `abs_heatSolution_le`, `nonneg_heatSolution`, `pos_heatSolution`, `integral_heatSolution`,
  `isProbabilityDensity_heatSolution`, `continuous_heatSolution`, `contDiff_heatSolution`,
  `iteratedDeriv_heatSolution`, `hasDerivAt_heatSolution`,
  `isHeatEquationSolution_heatSolution_two_mul`
* `dibenedetto_heatSolution_unique`

## Source correspondence (`arXiv:2212.09269v1`)

* `\thlabel{def: Tsallis Entropy}` (`main.tex:329-337`) and Shannon limit (`main.tex:305,341-347`):
  `tsallisDiffEntropy`, `generalizedTsallisDiffEntropy`, `tendsto_tsallisDiffEntropy_one`.
* `\eqref{eqn: Cauchy problem for heat eqn}` and `\thlabel{thm: dibenedetto's convolution ...}`
  (`main.tex:351-380`): `heatSolution`, `hasDerivAt_heatSolution`,
  `isHeatEquationSolution_heatSolution_two_mul`, `dibenedetto_heatSolution_unique`.

## Formalization Notes

None in this module (Section 1–2 integrability of $u^\alpha$ for $\alpha \in (0, 1)$ is
documented in `TailIntegrability.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

open Filter InnerProductSpace Laplacian MeasureTheory Real Set
open scoped Convolution Topology

noncomputable section

section TsallisEntropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Continuous Tsallis differential entropy of order `α` for a density `w : E → ℝ`, agreeing
with `InformationTheory.shannonDiffEntropy w` at `α = 1` and `(1 - ∫ w ^ α) / (α - 1)` for
`α ≠ 1`. -/
def tsallisDiffEntropy (α : ℝ) (w : E → ℝ) : ℝ :=
  if α = 1 then InformationTheory.shannonDiffEntropy w
  else (α - 1)⁻¹ * (1 - ∫ x : E, (w x) ^ α)

/-- Unfolding lemma for `tsallisDiffEntropy`. -/
theorem tsallisDiffEntropy_def (α : ℝ) (w : E → ℝ) :
    tsallisDiffEntropy α w =
      if α = 1 then InformationTheory.shannonDiffEntropy w
      else (α - 1)⁻¹ * (1 - ∫ x : E, (w x) ^ α) := rfl

/-- At `α = 1`, `tsallisDiffEntropy` reduces to `InformationTheory.shannonDiffEntropy`. -/
@[simp, grind =] theorem tsallisDiffEntropy_one (w : E → ℝ) :
    tsallisDiffEntropy 1 w = InformationTheory.shannonDiffEntropy w := by
  simp [tsallisDiffEntropy]

/-- Explicit formula for `tsallisDiffEntropy` away from `α = 1`. -/
theorem tsallisDiffEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (w : E → ℝ) :
    tsallisDiffEntropy α w = (α - 1)⁻¹ * (1 - ∫ x : E, (w x) ^ α) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- Generalized Tsallis differential entropy with unnormalized initial condition `g`, matching
`((∫ g) - ∫ w ^ α) / (α - 1)` for `α ≠ 1`. -/
def generalizedTsallisDiffEntropy (α : ℝ) (g w : E → ℝ) : ℝ :=
  if α = 1 then InformationTheory.shannonDiffEntropy w
  else (α - 1)⁻¹ * ((∫ x : E, g x) - ∫ x : E, (w x) ^ α)

/-- Unfolding lemma for `generalizedTsallisDiffEntropy`. -/
theorem generalizedTsallisDiffEntropy_def (α : ℝ) (g w : E → ℝ) :
    generalizedTsallisDiffEntropy α g w =
      if α = 1 then InformationTheory.shannonDiffEntropy w
      else (α - 1)⁻¹ * ((∫ x : E, g x) - ∫ x : E, (w x) ^ α) := rfl

/-- When `g` integrates to `1`, `generalizedTsallisDiffEntropy` agrees with
`tsallisDiffEntropy`. -/
theorem generalizedTsallisDiffEntropy_eq_tsallisDiffEntropy {α : ℝ} {g : E → ℝ}
    (hg : ∫ x : E, g x = 1) (w : E → ℝ) :
    generalizedTsallisDiffEntropy α g w = tsallisDiffEntropy α w := by
  rw [generalizedTsallisDiffEntropy_def, tsallisDiffEntropy_def, hg]

/-- Pointwise derivative bound for `α ↦ (y ^ α)` on `[1 - δ / 2, 1 + δ / 2]` when `0 < δ < 1`
and `0 ≤ y`: `‖y ^ α * log y‖ ≤ (δ / 2)⁻¹ * (y ^ (1 - δ) + y ^ (1 + δ))`. -/
private lemma abs_rpow_mul_log_le {y δ α : ℝ} (hy : 0 ≤ y) (hδ₀ : 0 < δ)
    (hα : α ∈ Icc (1 - δ / 2) (1 + δ / 2)) :
    |y ^ α * Real.log y| ≤ (δ / 2)⁻¹ * (y ^ (1 - δ) + y ^ (1 + δ)) := by
  have hδ₂ : 0 < δ / 2 := half_pos hδ₀
  rcases hy.eq_or_lt with rfl | hy0
  · simp only [Real.log_zero, mul_zero, abs_zero]
    positivity
  rcases le_or_gt 1 y with hy1 | hy1
  · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
    have hlog_bd : Real.log y ≤ y ^ (δ / 2) / (δ / 2) := by
      have h1 : Real.log (y ^ (δ / 2)) ≤ y ^ (δ / 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 _)
      rw [Real.log_rpow hy0, le_div_iff₀ hδ₂] at *
      linarith
    have hpow_le : y ^ α ≤ y ^ (1 + δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hy1 hα.2
    have hmul : y ^ α * Real.log y ≤ (δ / 2)⁻¹ * y ^ (1 + δ) := by
      calc y ^ α * Real.log y ≤ y ^ (1 + δ / 2) * (y ^ (δ / 2) / (δ / 2)) :=
            mul_le_mul hpow_le hlog_bd hlog_nn (Real.rpow_nonneg hy0.le _)
        _ = (δ / 2)⁻¹ * (y ^ (1 + δ / 2) * y ^ (δ / 2)) := by ring
        _ = (δ / 2)⁻¹ * y ^ (1 + δ) := by
            rw [← Real.rpow_add hy0]; congr 2; ring
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le _) hlog_nn)]
    exact hmul.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg hy0.le _)) (by positivity))
  · have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
    have hlog_bd : |Real.log y| ≤ (δ / 2)⁻¹ * y ^ (-(δ / 2)) := by
      rw [abs_of_neg hlog_neg, ← Real.log_inv]
      have hinv_ge : 1 ≤ y⁻¹ := (one_le_inv₀ hy0).mpr hy1.le
      have h1 : Real.log ((y⁻¹) ^ (δ / 2)) ≤ (y⁻¹) ^ (δ / 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hy0) _)
      rw [Real.log_rpow (inv_pos.mpr hy0)] at h1
      have hdiv : Real.log (y⁻¹) ≤ (δ / 2)⁻¹ * (y⁻¹) ^ (δ / 2) := by
        rw [inv_mul_eq_div, le_div_iff₀ hδ₂]; linarith
      simpa only [Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le] using hdiv
    have hpow_le : y ^ α ≤ y ^ (1 - δ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hy0 hy1.le hα.1
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    calc y ^ α * |Real.log y|
        ≤ y ^ (1 - δ / 2) * ((δ / 2)⁻¹ * y ^ (-(δ / 2))) :=
          mul_le_mul hpow_le hlog_bd (abs_nonneg _) (Real.rpow_nonneg hy0.le _)
      _ = (δ / 2)⁻¹ * (y ^ (1 - δ / 2) * y ^ (-(δ / 2))) := by ring
      _ = (δ / 2)⁻¹ * y ^ (1 - δ) := by
          rw [← Real.rpow_add hy0]; congr 2; ring
      _ ≤ (δ / 2)⁻¹ * (y ^ (1 - δ) + y ^ (1 + δ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hy0.le _))
            (by positivity)

/-- Parametric differentiation at `α = 1` for `α ↦ ∫ x : E, (w x) ^ α`: if `w` is a probability
density and `w ^ (1 - δ)` and `w ^ (1 + δ)` are integrable for some `0 < δ < 1`, then
`HasDerivAt (fun α ↦ ∫ x : E, (w x) ^ α) (∫ x : E, w x * Real.log (w x)) 1`. -/
theorem hasDerivAt_integral_rpow_one {w : E → ℝ}
    (hw : InformationTheory.IsProbabilityDensity w) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hw_lo : Integrable (fun x : E ↦ (w x) ^ (1 - δ)) volume)
    (hw_hi : Integrable (fun x : E ↦ (w x) ^ (1 + δ)) volume) :
    HasDerivAt (fun α : ℝ ↦ ∫ x : E, (w x) ^ α) (∫ x : E, w x * Real.log (w x)) 1 := by
  let sSet : Set ℝ := Icc (1 - δ / 2) (1 + δ / 2)
  have hsSet : sSet ∈ 𝓝 (1 : ℝ) :=
    mem_nhds_iff.mpr ⟨Ioo (1 - δ / 2) (1 + δ / 2), Ioo_subset_Icc_self, isOpen_Ioo,
      ⟨by linarith, by linarith⟩⟩
  have hmeas_w : AEStronglyMeasurable w volume := hw.integrable.aestronglyMeasurable
  have hF_meas : ∀ᶠ α in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (fun x : E ↦ (w x) ^ α) volume :=
    Eventually.of_forall fun α ↦
      (hmeas_w.aemeasurable.pow_const α).aestronglyMeasurable
  have hF_int : Integrable (fun x : E ↦ (w x) ^ (1 : ℝ)) volume := by
    simpa only [Real.rpow_one] using hw.integrable
  have hF'_meas : AEStronglyMeasurable (fun x : E ↦ w x * Real.log (w x)) volume :=
    hmeas_w.mul (hmeas_w.aemeasurable.log).aestronglyMeasurable
  have hbound : Integrable (fun x : E ↦ (δ / 2)⁻¹ * ((w x) ^ (1 - δ) + (w x) ^ (1 + δ)))
      volume :=
    (hw_lo.add hw_hi).const_mul _
  have hbound_ae : ∀ᵐ x ∂volume, ∀ α ∈ sSet,
      ‖(w x) ^ α * Real.log (w x)‖ ≤
        (δ / 2)⁻¹ * ((w x) ^ (1 - δ) + (w x) ^ (1 + δ)) := by
    filter_upwards with x α hα
    simpa only [Real.norm_eq_abs] using abs_rpow_mul_log_le (hw.nonneg x) hδ₀ hα
  have hdiff_ae : ∀ᵐ x ∂volume, ∀ α ∈ sSet,
      HasDerivAt (fun p : ℝ ↦ (w x) ^ p) ((w x) ^ α * Real.log (w x)) α := by
    filter_upwards with x α hα
    rcases (hw.nonneg x).eq_or_lt with hx0 | hx0
    · have hα_pos : 0 < α := by linarith [hα.1, hδ₁]
      have hzero : ∀ᶠ p in 𝓝 α, (w x) ^ p = (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hα_pos] with p (hp : 0 < p)
        rw [← hx0, Real.zero_rpow hp.ne']
      simpa only [← hx0, Real.log_zero, mul_zero] using
        (hasDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq hzero
    · exact (hasStrictDerivAt_const_rpow hx0 α).hasDerivAt
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hsSet hF_meas hF_int
    (by simpa only [Real.rpow_one] using hF'_meas) hbound_ae hbound hdiff_ae).2
  simpa only [Real.rpow_one] using hres

/-- Shannon entropy limit of Tsallis differential entropy as `α → 1` (`α ≠ 1`): for any
probability density `w` with `w^(1 - δ)` and `w^(1 + δ)` integrable for some `0 < δ < 1`,
`tsallisDiffEntropy α w → InformationTheory.shannonDiffEntropy w`. -/
theorem tendsto_tsallisDiffEntropy_one {w : E → ℝ}
    (hw : InformationTheory.IsProbabilityDensity w) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hw_lo : Integrable (fun x : E ↦ (w x) ^ (1 - δ)) volume)
    (hw_hi : Integrable (fun x : E ↦ (w x) ^ (1 + δ)) volume) :
    Tendsto (fun α : ℝ ↦ tsallisDiffEntropy α w) (𝓝[≠] 1)
      (𝓝 (InformationTheory.shannonDiffEntropy w)) := by
  have hderiv := hasDerivAt_integral_rpow_one hw hδ₀ hδ₁ hw_lo hw_hi
  have hg1 : (∫ x : E, (w x) ^ (1 : ℝ)) = 1 := by
    simp only [Real.rpow_one]; exact hw.integral_eq_one
  have hslope := hderiv.tendsto_slope.neg
  rw [← InformationTheory.shannonDiffEntropy_def] at hslope
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
  dsimp only
  rw [tsallisDiffEntropy_of_ne_one hα, slope_def_field, hg1, ← neg_div, neg_sub, inv_mul_eq_div]

end TsallisEntropy

section CauchyHeatSolution

/-- Explicit convolution solution `u(t, x) = (K_{t/2} ⋆ g)(x)` to the scaled 1D heat equation
`u_t = (1 / 2) u_{xx}` with initial datum `g`, realized via `TauCeti.heatCauchyPotential`. -/
def heatSolution (g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  TauCeti.heatCauchyPotential g (t / 2) x

/-- Unfolding lemma for `heatSolution`. -/
theorem heatSolution_def (g : ℝ → ℝ) (t x : ℝ) :
    heatSolution g t x = TauCeti.heatCauchyPotential g (t / 2) x := rfl

/-- For `t ≤ 0`, `heatSolution g t x = g x`. -/
theorem heatSolution_of_nonpos (g : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) (x : ℝ) :
    heatSolution g t x = g x :=
  TauCeti.heatCauchyPotential_of_nonpos g (div_nonpos_of_nonpos_of_nonneg ht two_pos.le) x

/-- At `t = 0`, `heatSolution g 0 = g`. -/
@[simp] theorem heatSolution_zero (g : ℝ → ℝ) : heatSolution g 0 = g :=
  funext fun x ↦ heatSolution_of_nonpos g le_rfl x

/-- For `t > 0`, `heatSolution g t` equals the heat-kernel convolution `K_{t/2} ⋆ g`. -/
theorem heatSolution_eq_convolution (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatSolution g t x = (TauCeti.heatKernel (t / 2) ⋆ g) x :=
  TauCeti.heatCauchyPotential_eq_convolution g (half_pos ht) x

/-- For `t > 0`, `heatSolution g t` agrees with `InformationTheory.densityConv` against the
isotropic Gaussian density `InformationTheory.isotropicGaussianPDF t`. -/
theorem heatSolution_eq_densityConv (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatSolution g t x =
      InformationTheory.densityConv g (InformationTheory.isotropicGaussianPDF t) x := by
  rw [heatSolution_eq_convolution g ht x, InformationTheory.densityConv_def,
    MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub :
      (∫ z : ℝ, TauCeti.heatKernel (t / 2) z * g (x - z)) =
        ∫ y : ℝ, TauCeti.heatKernel (t / 2) (x - y) * g y := by
    have h := integral_sub_left_eq_self
      (fun z : ℝ ↦ TauCeti.heatKernel (t / 2) z * g (x - z)) volume x
    simpa [sub_sub_cancel] using h.symm
  rw [hsub]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [mul_comm, InformationTheory.isotropicGaussianPDF_of_pos ht]

/-- Uniform maximum principle bound: if `|g y| ≤ M` everywhere, then `|heatSolution g t x| ≤ M`.
-/
theorem abs_heatSolution_le {g : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M) (t x : ℝ) :
    |heatSolution g t x| ≤ M := by
  have hM' : ∀ y : ℝ, ‖g y‖ ≤ M := fun y ↦ by simpa only [Real.norm_eq_abs] using hM y
  rw [heatSolution_def]
  simpa only [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le hM' (t / 2) x

/-- Nonnegativity of `heatSolution`: if `g ≥ 0` everywhere, then `0 ≤ heatSolution g t x`. -/
theorem nonneg_heatSolution {g : ℝ → ℝ} (hg : ∀ y, 0 ≤ g y) (t x : ℝ) :
    0 ≤ heatSolution g t x := by
  rw [heatSolution_def, TauCeti.heatCauchyPotential_def]
  exact integral_nonneg fun y ↦ mul_nonneg (TauCeti.heatKernel_pos one_pos y).le (hg _)

/-- Strict positivity of `heatSolution g t x` for `t > 0` when `g` is a continuous probability
density. -/
theorem pos_heatSolution {g : ℝ → ℝ} (hgc : Continuous g)
    (hg : InformationTheory.IsProbabilityDensity g) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < heatSolution g t x := by
  rw [heatSolution_eq_densityConv g ht x, InformationTheory.densityConv_apply]
  have hne : ∃ y₀ : ℝ, 0 < g y₀ := by
    by_contra hle
    push Not at hle
    have h0 : (∫ y : ℝ, g y) = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun y ↦ le_antisymm (hle y) (hg.nonneg y))
    linarith [hg.integral_eq_one]
  obtain ⟨y₀, hy₀⟩ := hne
  have hcont_g : Continuous (fun y : ℝ ↦ InformationTheory.isotropicGaussianPDF t (x - y)) :=
    (InformationTheory.contDiff_isotropicGaussianPDF t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)
  have hpos_int : Continuous fun y : ℝ ↦ g y * InformationTheory.isotropicGaussianPDF t (x - y) :=
    hgc.mul hcont_g
  have hint_prod :
      Integrable (fun y : ℝ ↦ g y * InformationTheory.isotropicGaussianPDF t (x - y)) volume := by
    have hbd : ∀ᵐ y : ℝ ∂volume,
        ‖g y * InformationTheory.isotropicGaussianPDF t (x - y)‖ ≤
          ((2 * π * t) ^ (-(1 : ℝ) / 2)) * ‖g y‖ :=
      ae_of_all _ fun y ↦ by
        rw [norm_mul, Real.norm_of_nonneg (InformationTheory.isotropicGaussianPDF_nonneg t _),
          InformationTheory.isotropicGaussianPDF_apply ht, Module.finrank_self, Nat.cast_one]
        have hexp : Real.exp (-‖x - y‖ ^ 2 / (2 * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        calc |g y| * ((2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t)))
            ≤ |g y| * ((2 * π * t) ^ (-(1 : ℝ) / 2) * 1) := by gcongr
          _ = (2 * π * t) ^ (-(1 : ℝ) / 2) * ‖g y‖ := by rw [Real.norm_eq_abs]; ring
    exact (hg.integrable.norm.const_mul _).mono' hpos_int.aestronglyMeasurable hbd
  have hnn : ∀ y : ℝ, 0 ≤ g y * InformationTheory.isotropicGaussianPDF t (x - y) := fun y ↦
    mul_nonneg (hg.nonneg y) (InformationTheory.isotropicGaussianPDF_nonneg t _)
  have hc_pos : 0 < g y₀ * InformationTheory.isotropicGaussianPDF t (x - y₀) :=
    mul_pos hy₀ (InformationTheory.isotropicGaussianPDF_pos ht _)
  have hmin_set :
      ∃ δ > 0, ∀ y ∈ Icc (y₀ - δ) (y₀ + δ),
        (g y₀ * InformationTheory.isotropicGaussianPDF t (x - y₀)) / 2 ≤
          g y * InformationTheory.isotropicGaussianPDF t (x - y) := by
    have hev : ∀ᶠ y in 𝓝 y₀,
        (g y₀ * InformationTheory.isotropicGaussianPDF t (x - y₀)) / 2 ≤
          g y * InformationTheory.isotropicGaussianPDF t (x - y) :=
      hpos_int.continuousAt.eventually (le_mem_nhds (half_lt_self hc_pos))
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hev
    exact ⟨δ / 2, half_pos hδ0, fun y hy ↦ hδ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2])⟩
  obtain ⟨δ, hδ0, hδ⟩ := hmin_set
  have hle := setIntegral_le_integral hint_prod (ae_of_all _ hnn) (s := Icc (y₀ - δ) (y₀ + δ))
  have hconst :
      ∫ _ in Icc (y₀ - δ) (y₀ + δ),
        (g y₀ * InformationTheory.isotropicGaussianPDF t (x - y₀)) / 2 ≤
      ∫ y in Icc (y₀ - δ) (y₀ + δ),
        g y * InformationTheory.isotropicGaussianPDF t (x - y) :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint_prod.integrableOn
      measurableSet_Icc hδ
  have hvol :
      0 < ∫ _ in Icc (y₀ - δ) (y₀ + δ),
        (g y₀ * InformationTheory.isotropicGaussianPDF t (x - y₀)) / 2 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    have : 0 < (y₀ + δ) - (y₀ - δ) := by linarith
    positivity
  linarith

/-- Mass conservation: for any integrable `g` and `t > 0`, `∫ heatSolution g t = ∫ g`. -/
theorem integral_heatSolution {g : ℝ → ℝ} (hg : Integrable g volume) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, heatSolution g t x = ∫ x : ℝ, g x := by
  simp_rw [heatSolution_eq_densityConv g ht]
  rw [InformationTheory.integral_densityConv hg
      (InformationTheory.integrable_isotropicGaussianPDF t),
    InformationTheory.integral_isotropicGaussianPDF ht, mul_one]

/-- The heat solution starting from a probability density remains a probability density for every
`t > 0`. -/
theorem isProbabilityDensity_heatSolution {g : ℝ → ℝ}
    (hg : InformationTheory.IsProbabilityDensity g) {t : ℝ} (ht : 0 < t) :
    InformationTheory.IsProbabilityDensity (heatSolution g t) := by
  refine ⟨fun x ↦ nonneg_heatSolution hg.nonneg t x, ?_, ?_⟩
  · have heq : heatSolution g t =
        InformationTheory.densityConv g (InformationTheory.isotropicGaussianPDF t) :=
      funext fun x ↦ heatSolution_eq_densityConv g ht x
    rw [heq]
    exact InformationTheory.integrable_densityConv hg.integrable
      (InformationTheory.integrable_isotropicGaussianPDF t)
  · rw [integral_heatSolution hg.integrable ht, hg.integral_eq_one]

/-- Joint space-time continuity of `heatSolution` when `g` is continuous and bounded. -/
theorem continuous_heatSolution {g : ℝ → ℝ} {M : ℝ} (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M) :
    Continuous (fun p : ℝ × ℝ ↦ heatSolution g p.1 p.2) := by
  have hcap := TauCeti.continuous_heatCauchyPotential hgc (M := M)
    (fun y ↦ by simpa only [Real.norm_eq_abs] using hM y)
  exact hcap.comp (Continuous.prodMk (continuous_fst.div_const 2) continuous_snd)

/-- Spatial smoothness `C^∞` of `heatSolution g t` for `t > 0` when `g` is measurable and
essentially bounded. -/
theorem contDiff_heatSolution {g : ℝ → ℝ} {M : ℝ} (hg : AEStronglyMeasurable g volume)
    (hM : ∀ᵐ y ∂volume, |g y| ≤ M) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (heatSolution g t) := by
  let _ := hg
  have heq : heatSolution g t = TauCeti.heatKernel (t / 2) ⋆ g :=
    funext fun x ↦ heatSolution_eq_convolution g ht x
  rw [heq]
  exact TauCeti.contDiff_heatKernel_convolution (half_pos ht)
    (hM.mono fun y hy ↦ by simpa only [Real.norm_eq_abs] using hy)

/-- Representation of higher spatial derivatives `iteratedDeriv m (heatSolution g t) x` as a
convolution against `iteratedDeriv m (TauCeti.heatKernel (t / 2))`. -/
theorem iteratedDeriv_heatSolution {g : ℝ → ℝ} {M : ℝ} (hg : AEStronglyMeasurable g volume)
    (hM : ∀ᵐ y ∂volume, |g y| ≤ M) {t : ℝ} (ht : 0 < t) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (heatSolution g t) x =
      ∫ z : ℝ, iteratedDeriv m (TauCeti.heatKernel (t / 2)) z * g (x - z) := by
  have heq : heatSolution g t = TauCeti.heatKernel (t / 2) ⋆ g :=
    funext fun y ↦ heatSolution_eq_convolution g ht y
  have hf := TauCeti.iteratedFDeriv_heatKernel_convolution (half_pos ht) hg
    (hM.mono fun y hy ↦ by simpa only [Real.norm_eq_abs] using hy) m x
  rw [heq, iteratedDeriv_eq_iteratedFDeriv, hf]
  have hint :
      Integrable (fun z : ℝ ↦
        (iteratedFDeriv ℝ m (TauCeti.heatKernel (t / 2)) z).smulRight (g (x - z))) volume := by
    have hK := (TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) (half_pos ht) m).norm
    refine (hK.mul_const M).mono' ?_ ?_
    · have hcont : Continuous (fun z : ℝ ↦
          iteratedFDeriv ℝ m (TauCeti.heatKernel (t / 2) : ℝ → ℝ) z) :=
        ((TauCeti.contDiff_heatKernel (t / 2) (k := ⊤)).continuous_iteratedFDeriv
          (m := m) (by exact_mod_cast le_top))
      have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ g (x - z)) volume :=
        hg.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure ℝ) x)
      exact (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m ↦ ℝ) ℝ)
        |>.aestronglyMeasurable_comp₂ hcont.aestronglyMeasurable hmeas
    · have hqmp :=
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving
      filter_upwards [hqmp.ae hM] with z hz
      rw [ContinuousMultilinearMap.norm_smulRight]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have heval :
      (∫ z : ℝ,
          (iteratedFDeriv ℝ m (TauCeti.heatKernel (t / 2)) z).smulRight (g (x - z)))
          (fun _ ↦ 1) =
        ∫ z : ℝ,
          ((iteratedFDeriv ℝ m (TauCeti.heatKernel (t / 2)) z).smulRight (g (x - z)))
            (fun _ ↦ 1) := by
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) ℝ (fun _ ↦ 1)
    exact (ev.integral_comp_comm hint).symm
  rw [heval]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp [iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul]

/-- The scaled heat PDE `∂ₜ u = (1 / 2) ∂ₓ² u` holds pointwise for all `t > 0` and `x ∈ ℝ`. -/
theorem hasDerivAt_heatSolution {g : ℝ → ℝ} {M : ℝ} (hg : AEStronglyMeasurable g volume)
    (hM : ∀ᵐ y ∂volume, |g y| ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ heatSolution g s x) ((1 / 2 : ℝ) * iteratedDeriv 2 (heatSolution g t) x)
      t := by
  let _ := hg
  have hdt := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le (g := g) (M := M)
    (hM.mono fun y hy ↦ by simpa only [Real.norm_eq_abs] using hy) (half_pos ht) x
  have hcomp :
      HasDerivAt (fun s ↦ TauCeti.heatCauchyPotential g (s / 2) x)
        (Δ (TauCeti.heatCauchyPotential g (t / 2)) x * (1 / 2 : ℝ)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2⁻¹ : ℝ)
    exact hdt.comp t hs
  have hlap : Δ (TauCeti.heatCauchyPotential g (t / 2)) x =
      iteratedDeriv 2 (heatSolution g t) x := by
    rw [laplacian_eq_iteratedDeriv_real]
    rfl
  rw [hlap, mul_comm] at hcomp
  exact hcomp

/-- Under `t = 2τ`, `τ ↦ heatSolution g (2 * τ)` solves the canonical Euclidean heat equation
`InformationTheory.IsHeatEquationSolution`. -/
theorem isHeatEquationSolution_heatSolution_two_mul {g : ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y ∂volume, |g y| ≤ M) :
    InformationTheory.IsHeatEquationSolution (fun τ x ↦ heatSolution g (2 * τ) x) := by
  intro τ hτ x
  dsimp only
  have h2 : HasDerivAt (fun s ↦ heatSolution g (2 * s) x)
      (((1 / 2 : ℝ) * iteratedDeriv 2 (heatSolution g (2 * τ)) x) * 2) τ :=
    (hasDerivAt_heatSolution hg hM (by positivity) x).comp τ
      (by simpa using (hasDerivAt_id τ).const_mul 2)
  have hlap : Δ (fun y : ℝ ↦ heatSolution g (2 * τ) y) x =
      iteratedDeriv 2 (heatSolution g (2 * τ)) x :=
    laplacian_eq_iteratedDeriv_real _
  rw [hlap]
  simpa [mul_assoc, mul_comm] using h2

private lemma second_deriv_nonpos_of_isLocalMax {φ : ℝ → ℝ} {x₀ : ℝ}
    (hdiff : ∀ y : ℝ, DifferentiableAt ℝ φ y)
    (hdiff2 : DifferentiableAt ℝ (deriv φ) x₀)
    (hmax : IsLocalMax φ x₀) :
    deriv (deriv φ) x₀ ≤ 0 := by
  by_contra hlt
  push Not at hlt
  have hfd : deriv φ x₀ = 0 := hmax.hasDerivAt_eq_zero (hdiff x₀).hasDerivAt
  have hslope : Tendsto (fun y : ℝ ↦ deriv φ y / (y - x₀)) (𝓝[>] x₀)
      (𝓝 (deriv (deriv φ) x₀)) := by
    have hts := hdiff2.hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono x₀ (s := Ioi x₀) (fun y (hy : x₀ < y) ↦ hy.ne'))
    refine hts.congr' (eventually_nhdsWithin_of_forall fun y _ ↦ ?_)
    simp [slope_def_field, hfd]
  have hpos_slope : ∀ᶠ y in 𝓝[>] x₀, 0 < deriv φ y / (y - x₀) :=
    hslope.eventually (lt_mem_nhds hlt)
  have hpos_deriv : ∀ᶠ y in 𝓝[>] x₀, 0 < deriv φ y := by
    filter_upwards [hpos_slope, self_mem_nhdsWithin] with y hy1 hy2
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hy2)).mp hy1
  have hmax_ev : ∀ᶠ y in 𝓝[>] x₀, φ y ≤ φ x₀ := hmax.filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hxb, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hpos_deriv.and hmax_ev)
  have hmono : StrictMonoOn φ (Icc x₀ b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc x₀ b)
      (fun y _ ↦ (hdiff y).continuousAt.continuousWithinAt) (fun y hy ↦ ?_)
    rw [interior_Icc] at hy
    exact (hb ⟨hy.1, hy.2.le⟩).1
  have hlt_val : φ x₀ < φ b := hmono ⟨le_rfl, hxb.le⟩ ⟨hxb.le, le_rfl⟩ hxb
  have hle_val : φ b ≤ φ x₀ := (hb ⟨hxb, le_rfl⟩).2
  linarith

private lemma heatSolution_sub_nonpos_of_le {g : ℝ → ℝ} {M Mv : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (v : ℝ → ℝ → ℝ)
    (hv_bd : ∀ t ≥ 0, ∀ x : ℝ, |v t x| ≤ Mv)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Ici (0 : ℝ) ×ˢ univ))
    (hv_zero : ∀ x : ℝ, v 0 x = g x)
    (hv_diff1 : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (v t) x)
    (hv_diff2 : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (deriv (v t)) x)
    (hv_pde : ∀ t > 0, ∀ x : ℝ,
      HasDerivAt (fun s ↦ v s x) ((1 / 2 : ℝ) * deriv (deriv (v t)) x) t) :
    ∀ t ≥ 0, ∀ x : ℝ, v t x - heatSolution g t x ≤ 0 := by
  intro t ht x
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hv_zero x]
  have huc : ContinuousOn (fun p : ℝ × ℝ ↦ heatSolution g p.1 p.2) (Ici (0 : ℝ) ×ˢ univ) :=
    (continuous_heatSolution hgc hM).continuousOn
  have hu_diff1 : ∀ s > 0, ∀ y : ℝ, DifferentiableAt ℝ (heatSolution g s) y := fun s hs y ↦
    ((contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) hs).differentiable
      (by simp)) y
  have hu_diff2 : ∀ s > 0, ∀ y : ℝ, DifferentiableAt ℝ (deriv (heatSolution g s)) y := fun s hs y ↦
    (((contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) hs).of_le
      (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv').differentiable one_ne_zero y
  have hu_pde : ∀ s > 0, ∀ y : ℝ,
      HasDerivAt (fun τ ↦ heatSolution g τ y)
        ((1 / 2 : ℝ) * deriv (deriv (heatSolution g s)) y) s := fun s hs y ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using
      hasDerivAt_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) hs y
  suffices hbound : ∀ ε > 0, ∀ δ > 0, v t x - heatSolution g t x ≤ ε * (x ^ 2 + t) + δ * t by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set ε : ℝ := η / (2 * (x ^ 2 + t + 1))
    set δ : ℝ := η / (2 * (t + 1))
    have hε : 0 < ε := by positivity
    have hδ : 0 < δ := by positivity
    have h1 := hbound ε hε δ hδ
    have h2 : ε * (x ^ 2 + t) + δ * t ≤ η := by
      have ha : ε * (x ^ 2 + t) ≤ η / 2 := by
        calc ε * (x ^ 2 + t) ≤ ε * (x ^ 2 + t + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hε.le
          _ = η / 2 := by simp only [ε]; field_simp
      have hb : δ * t ≤ η / 2 := by
        calc δ * t ≤ δ * (t + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
          _ = η / 2 := by simp only [δ]; field_simp
      linarith
    linarith
  intro ε hε δ hδ
  set B : ℝ := |Mv| + |M| + 1
  set R : ℝ := max (|x| + 1) (Real.sqrt (B / ε) + 1)
  have hR_pos : 0 < R := by positivity
  have hxR : x ∈ Ioo (-R) R := by
    have : |x| < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    exact abs_lt.mp this
  have hR_bd : Mv + M < ε * R ^ 2 := by
    have hsq : Real.sqrt (B / ε) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1 : B / ε < R ^ 2 := by
      calc B / ε = (Real.sqrt (B / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (B / ε)]) hsq
    have h2 : B < ε * R ^ 2 := by
      calc B = (B / ε) * ε := by field_simp [hε.ne']
        _ < R ^ 2 * ε := mul_lt_mul_of_pos_right h1 hε
        _ = ε * R ^ 2 := mul_comm _ _
    have h3 : Mv + M ≤ |Mv| + |M| := add_le_add (le_abs_self _) (le_abs_self _)
    linarith [show B = |Mv| + |M| + 1 from rfl]
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) t ×ˢ Icc (-R) R
  let w : ℝ × ℝ → ℝ := fun p ↦ v p.1 p.2 - heatSolution g p.1 p.2 - ε * (p.2 ^ 2 + p.1) - δ * p.1
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Ici (0 : ℝ) ×ˢ univ := Set.prod_mono Icc_subset_Ici_self (subset_univ _)
  have hw_cont : ContinuousOn w K := by
    refine (((hv_cont.mono hK_sub).sub (huc.mono hK_sub)).sub ?_).sub ?_ <;> fun_prop
  have htx_K : (t, x) ∈ K := ⟨⟨ht_pos.le, le_rfl⟩, ⟨hxR.1.le, hxR.2.le⟩⟩
  obtain ⟨⟨t₀, x₀⟩, hp_mem, hp_max⟩ := hK_cpt.exists_isMaxOn ⟨(t, x), htx_K⟩ hw_cont
  have hw_le : w (t, x) ≤ w (t₀, x₀) := hp_max htx_K
  suffices hw0 : w (t₀, x₀) ≤ 0 by
    dsimp only [w] at hw_le
    linarith
  rcases eq_or_lt_of_le hp_mem.1.1 with ht₀_eq | ht₀_pos
  · dsimp only [w]
    dsimp only at ht₀_eq
    rw [← ht₀_eq, hv_zero x₀, heatSolution_zero]
    nlinarith [sq_nonneg x₀]
  by_cases hx₀_bdy : x₀ = -R ∨ x₀ = R
  · have hx₀_sq : x₀ ^ 2 = R ^ 2 := by
      rcases hx₀_bdy with rfl | rfl <;> ring
    have hd_bd : v t₀ x₀ - heatSolution g t₀ x₀ ≤ Mv + M := by
      have h1 : v t₀ x₀ ≤ Mv := le_trans (le_abs_self _) (hv_bd t₀ ht₀_pos.le x₀)
      have h2 : -heatSolution g t₀ x₀ ≤ M := by
        have := abs_le.mp (abs_heatSolution_le hM t₀ x₀)
        linarith
      linarith
    dsimp only [w]
    rw [hx₀_sq]
    nlinarith [ht₀_pos.le]
  push Not at hx₀_bdy
  have hx₀_int : x₀ ∈ Ioo (-R) R :=
    ⟨lt_of_le_of_ne hp_mem.2.1 hx₀_bdy.1.symm, lt_of_le_of_ne hp_mem.2.2 hx₀_bdy.2⟩
  exfalso
  let φ : ℝ → ℝ := fun y ↦ w (t₀, y)
  have hφ_slice_deriv : ∀ y : ℝ,
      HasDerivAt φ (deriv (v t₀) y - deriv (heatSolution g t₀) y - (2 * ε) * y) y := fun y ↦ by
    have hv1 := (hv_diff1 t₀ ht₀_pos y).hasDerivAt
    have hu1 := (hu_diff1 t₀ ht₀_pos y).hasDerivAt
    have hq : HasDerivAt (fun z : ℝ ↦ ε * (z ^ 2 + t₀)) ((2 * ε) * y) y := by
      have hz2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 + t₀) (2 * y) y := by
        simpa using (hasDerivAt_id y).pow 2 |>.add_const t₀
      exact (hz2.const_mul ε).congr_deriv (by ring)
    exact ((hv1.sub hu1).sub hq).sub_const (δ * t₀)
  have hφ_diff : ∀ y : ℝ, DifferentiableAt ℝ φ y := fun y ↦
    (hφ_slice_deriv y).differentiableAt
  have hφ_deriv_eq : deriv φ =
      fun y ↦ deriv (v t₀) y - deriv (heatSolution g t₀) y - (2 * ε) * y :=
    funext fun y ↦ (hφ_slice_deriv y).deriv
  have hφ_diff2 : DifferentiableAt ℝ (deriv φ) x₀ := by
    rw [hφ_deriv_eq]
    exact ((hv_diff2 t₀ ht₀_pos x₀).sub (hu_diff2 t₀ ht₀_pos x₀)).sub
      (differentiableAt_id.const_mul (2 * ε))
  have hφ_max : IsLocalMax φ x₀ := by
    refine Filter.Eventually.mono (Ioo_mem_nhds hx₀_int.1 hx₀_int.2) fun y hy ↦ ?_
    exact hp_max ⟨hp_mem.1, ⟨hy.1.le, hy.2.le⟩⟩
  have hφ_2nd : deriv (deriv φ) x₀ ≤ 0 := second_deriv_nonpos_of_isLocalMax hφ_diff hφ_diff2 hφ_max
  have hφ_2nd_eq : deriv (deriv φ) x₀ =
      deriv (deriv (v t₀)) x₀ - deriv (deriv (heatSolution g t₀)) x₀ - 2 * ε := by
    rw [hφ_deriv_eq]
    have hv2 := (hv_diff2 t₀ ht₀_pos x₀).hasDerivAt
    have hu2 := (hu_diff2 t₀ ht₀_pos x₀).hasDerivAt
    have hl : HasDerivAt (fun y : ℝ ↦ (2 * ε) * y) (2 * ε) x₀ := by
      simpa using (hasDerivAt_id x₀).const_mul (2 * ε)
    exact ((hv2.sub hu2).sub hl).deriv
  have hxx_le : deriv (deriv (v t₀)) x₀ - deriv (deriv (heatSolution g t₀)) x₀ ≤ 2 * ε := by
    linarith
  let ψ : ℝ → ℝ := fun s ↦ w (s, x₀)
  have hψ_deriv : HasDerivAt ψ
      ((1 / 2 : ℝ) * (deriv (deriv (v t₀)) x₀ - deriv (deriv (heatSolution g t₀)) x₀) - ε - δ)
      t₀ := by
    have hv_t := hv_pde t₀ ht₀_pos x₀
    have hu_t := hu_pde t₀ ht₀_pos x₀
    have hq_t : HasDerivAt (fun s : ℝ ↦ ε * (x₀ ^ 2 + s)) ε t₀ := by
      have hs : HasDerivAt (fun s : ℝ ↦ x₀ ^ 2 + s) 1 t₀ := by
        simpa using (hasDerivAt_id t₀).const_add (x₀ ^ 2)
      simpa using hs.const_mul ε
    have hδ_t : HasDerivAt (fun s : ℝ ↦ δ * s) δ t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul δ
    exact (((hv_t.sub hu_t).sub hq_t).sub hδ_t).congr_deriv (by ring)
  have hψ_slope :
      Tendsto (fun s : ℝ ↦ (ψ s - ψ t₀) / (s - t₀)) (𝓝[<] t₀)
        (𝓝 ((1 / 2 : ℝ) * (deriv (deriv (v t₀)) x₀ - deriv (deriv (heatSolution g t₀)) x₀) -
          ε - δ)) := by
    have hts := hψ_deriv.tendsto_slope.mono_left
      (nhdsWithin_mono t₀ (s := Iio t₀) (fun s (hs : s < t₀) ↦ hs.ne))
    exact hts.congr fun s ↦ by simp [slope_def_field]
  have hψ_ev : ∀ᶠ s in 𝓝[<] t₀, 0 ≤ (ψ s - ψ t₀) / (s - t₀) := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with s hs
    have hs_K : (s, x₀) ∈ K := ⟨⟨hs.1.le, hs.2.le.trans hp_mem.1.2⟩, hp_mem.2⟩
    have hle : ψ s ≤ ψ t₀ := hp_max hs_K
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hs.2.le)
  have hψ_ge : 0 ≤
      (1 / 2 : ℝ) * (deriv (deriv (v t₀)) x₀ - deriv (deriv (heatSolution g t₀)) x₀) - ε - δ :=
    ge_of_tendsto hψ_slope hψ_ev
  linarith

/-- **DiBenedetto's uniqueness theorem**: for bounded continuous initial data `g ∈ C(ℝ) ∩ L^∞(ℝ)`,
the convolution formula `heatSolution g t x` is the unique bounded classical solution to
`u_t = (1 / 2) u_{xx}` on `ℝ × (0, ∞)` satisfying `u(0, x) = g(x)` and continuous on
`[0, ∞) × ℝ`. -/
theorem dibenedetto_heatSolution_unique {g : ℝ → ℝ} {M Mv : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (v : ℝ → ℝ → ℝ)
    (hv_bd : ∀ t ≥ 0, ∀ x : ℝ, |v t x| ≤ Mv)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Ici (0 : ℝ) ×ˢ univ))
    (hv_zero : ∀ x : ℝ, v 0 x = g x)
    (hv_diff1 : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (v t) x)
    (hv_diff2 : ∀ t > 0, ∀ x : ℝ, DifferentiableAt ℝ (deriv (v t)) x)
    (hv_pde : ∀ t > 0, ∀ x : ℝ,
      HasDerivAt (fun s ↦ v s x) ((1 / 2 : ℝ) * deriv (deriv (v t)) x) t) :
    ∀ t ≥ 0, ∀ x : ℝ, v t x = heatSolution g t x := by
  have hupper := heatSolution_sub_nonpos_of_le hgc hM v hv_bd hv_cont hv_zero hv_diff1 hv_diff2
    hv_pde
  have hlower := heatSolution_sub_nonpos_of_le hgc.neg (fun y ↦ by simpa using hM y)
    (fun t x ↦ -v t x) (fun t ht x ↦ by simpa using hv_bd t ht x)
    (hv_cont.neg) (fun x ↦ by simp [hv_zero x])
    (fun t ht x ↦ (hv_diff1 t ht x).neg)
    (fun t ht x ↦ by
      have hdeq : deriv (fun y ↦ -v t y) = fun y ↦ -deriv (v t) y := funext fun y ↦ deriv.neg
      rw [hdeq]
      exact (hv_diff2 t ht x).neg)
    (fun t ht x ↦ by
      have hdeq : deriv (fun y ↦ -v t y) = fun y ↦ -deriv (v t) y := funext fun y ↦ deriv.neg
      have h2eq : deriv (fun y ↦ -deriv (v t) y) x = -deriv (deriv (v t)) x := deriv.neg
      rw [hdeq, h2eq]
      simpa [mul_neg, neg_mul] using (hv_pde t ht x).fun_neg)
  intro t ht x
  have hu1 := hupper t ht x
  have hu2 := hlower t ht x
  have hneg : heatSolution (-g) t x = -heatSolution g t x := by
    simp only [heatSolution_def, TauCeti.heatCauchyPotential_def, Pi.neg_apply, smul_neg,
      integral_neg]
  rw [hneg] at hu2
  linarith

end CauchyHeatSolution

end
end Papers.arxiv_2212_09269
