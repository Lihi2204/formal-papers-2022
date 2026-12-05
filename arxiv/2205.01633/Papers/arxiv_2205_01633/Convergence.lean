/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01633.Algorithm
public import TauCeti.Probability.Independence.CondExp

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Integration

/-!
# Convergence Analysis of Z-ProxSG

`L²` iterate integrability, one-step conditional and total descent inequalities, one-step expected
Moreau-envelope reduction, weighted-sum and product-space stationarity bounds, and constant
step-size convergence rate for Algorithm `Z-ProxSG` in Spyridon Pougkakiotis and
Dionysios S. Kalogerias, *A Zeroth-order Proximal Stochastic Gradient Method for Weakly Convex
Stochastic Optimization* (`arXiv:2205.01633`).

## Main declarations

* **Iterates in `L²` and one-step conditional and total descent**:
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.memLp_zProxSGIterate`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.integral_norm_zProxSGStep_sub_xhat_sq_le`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.condExp_norm_zProxSGIterate_succ_sub_xhat_sq_ae_le`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.integral_norm_zProxSGIterate_succ_sub_xhat_sq_le`.
* **Moreau-envelope descent and convergence rates**:
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.integral_moreauEnvelope_zProxSGIterate_succ_le`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.weighted_sum_integral_norm_grad_moreauEnvelope_le`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.integral_norm_grad_moreauEnvelope_zProxSGReturn_le`,
  `IsZProxSGProcess.integral_norm_grad_moreauEnvelope_return_le_of_isMinOn`,
  `Papers.«arxiv-2205.01633».zProxSGConstStep`,
  `Papers.«arxiv-2205.01633».IsZProxSGProcess.integral_norm_grad_moreauEnvelope_constStep_le`.

## Source correspondence

Anchored to `arXiv:2205.01633`:
* `\label{lemma: descent property of iterates}` (Section 3.1, lines 257–276):
  `IsZProxSGProcess.memLp_zProxSGIterate`,
  `IsZProxSGProcess.integral_norm_zProxSGStep_sub_xhat_sq_le`,
  `IsZProxSGProcess.condExp_norm_zProxSGIterate_succ_sub_xhat_sq_ae_le`,
  `IsZProxSGProcess.integral_norm_zProxSGIterate_succ_sub_xhat_sq_le`.
* `\label{theorem: convergence general case}` (Section 3.1, lines 278–310, including
  `\label{eqn: reduction in terms of Moreau envelope}`,
  `\label{eqn: returned point Moreau gradient magnitude}`,
  `\label{eqn: constant step-size bound}`, and
  `\label{eqn: rate of convergence of Moreau gradient mangitude}`):
  `IsZProxSGProcess.integral_moreauEnvelope_zProxSGIterate_succ_le`,
  `IsZProxSGProcess.weighted_sum_integral_norm_grad_moreauEnvelope_le`,
  `IsZProxSGProcess.integral_norm_grad_moreauEnvelope_zProxSGReturn_le`,
  `IsZProxSGProcess.integral_norm_grad_moreauEnvelope_return_le_of_isMinOn`,
  `zProxSGConstStep`,
  `IsZProxSGProcess.integral_norm_grad_moreauEnvelope_constStep_le`.

## Formalization notes

See `Papers.arxiv-2205.01633.Preliminaries` and `Papers.arxiv-2205.01633.Algorithm` for the
errata on the pathwise Lipschitz second-moment condition (`∫ C(ξ 0)² ≤ L²`) and on the unhatted
gradient typo in the auxiliary proximal identity (repaired in
`xhat_eq_proximalMap_r_gaussianSmoothed`).
-/

@[expose] public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Metric NonsmoothOptimization
  ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

/-! ### 1. `L²` Iterate Integrability and One-Step Conditional Descent -/

section IterateDescent

private lemma integrable_norm_sq_of_memLp {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → E} (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg

private lemma integrable_sub_fun {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma memLp_comp_lipschitz {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : E → E} {K : ℝ≥0} (hg : LipschitzWith K g) {X : Ω → E} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ g (X ω)) 2 P := by
  have hasm := hg.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hasm).2
    (((integrable_const (2 * ‖g 0‖ ^ 2)).fun_add
      ((integrable_norm_sq_of_memLp hX).const_mul (2 * (K : ℝ) ^ 2))).mono'
      (hasm.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_))
  have hd := hg.dist_le_mul (X ω) 0; rw [dist_eq_norm, dist_eq_norm, sub_zero] at hd
  have hnorm : ‖g (X ω)‖ ≤ ‖g 0‖ + (K : ℝ) * ‖X ω‖ :=
    calc ‖g (X ω)‖ = ‖g 0 + (g (X ω) - g 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g 0‖ + ‖g (X ω) - g 0‖ := norm_add_le _ _
      _ ≤ ‖g 0‖ + (K : ℝ) * ‖X ω‖ := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [sq_nonneg (‖g 0‖ - (K : ℝ) * ‖X ω‖)]

private lemma grad_mem_innerFrechetSubdiff_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    ∇ f x ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  intro ε hε
  filter_upwards [hf.hasGradientAt.hasFDerivAt.isLittleO.bound hε] with y hy
  rw [Real.norm_eq_abs] at hy
  have hle := (abs_le.1 hy).1
  simp only [InnerProductSpace.toDual_apply_apply] at hle
  linarith [show ((innerSL ℝ) (∇ f x)) (y - x) = ⟪∇ f x, y - x⟫ from rfl]

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ξ]

private lemma norm_grad_gaussianSmoothed_sq_le_of_sq_le
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ μ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ)
    (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2) (x : E) :
    ‖∇ (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) x‖ ^ 2 ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2 := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hd | hd
  · have : Subsingleton E := Module.finrank_zero_iff.1 hd
    rw [Subsingleton.elim
      (∇ (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) x) 0, norm_zero,
      zero_pow two_ne_zero, hd]; norm_num
  · have hd1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradient_gaussianSmoothedFun_le
        (lipschitzWith_expectedObj_of_sq_le h.isStochasticWeaklyConvex_zero hL) μ x) 2
    nlinarith [sq_nonneg (L : ℝ)]

private lemma exists_dom_est_sq
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ μ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hμ : 0 < μ) (t : ℕ) :
    ∃ D : Ω → ℝ, Integrable D P ∧
      ∀ᵐ ω ∂P, ∀ x : E, ‖zProxSGEst F μ x (U t ω) (ξ t ω)‖ ^ 2 ≤ D ω := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hswc_t := (h.isStochasticWeaklyConvex_at t).2.1
  let Cm : Ξ → ℝ := hswc_t.memLp_lipModulus_map.aestronglyMeasurable.mk C
  have hCm_meas : Measurable Cm :=
    hswc_t.memLp_lipModulus_map.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hCm_ae_P : ∀ᵐ ω ∂P, C (ξ t ω) = Cm (ξ t ω) :=
    ae_of_ae_map (h.measurable_xi t).aemeasurable
      hswc_t.memLp_lipModulus_map.aestronglyMeasurable.ae_eq_mk
  have hCm_sq : Integrable (fun ω ↦ Cm (ξ t ω) ^ 2) P :=
    hswc_t.integrable_lipModulus_sq.congr (hCm_ae_P.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hU4 : Integrable (fun ω ↦ ‖U t ω‖ ^ 4) P := by
    have h1 := integrable_pow_norm_stdGaussian (E := E) 4
    rwa [← (h.hasLaw_U t).map_eq,
      integrable_map_measure (by fun_prop) (h.measurable_U t).aemeasurable] at h1
  refine ⟨fun ω ↦ ‖U t ω‖ ^ 4 * Cm (ξ t ω) ^ 2,
    ((h.indepFun_U_xi t).comp (measurable_norm.pow_const 4)
      (hCm_meas.pow_const 2)).integrable_mul hU4 hCm_sq, ?_⟩
  filter_upwards [hswc_t.ae_lipschitz_comp, hCm_ae_P] with ω hlip hCeq x
  rw [zProxSGEst_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
    abs_of_pos hμ]
  have hd := hlip (x + μ • U t ω) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ, hCeq] at hd
  have h1 : μ⁻¹ * (|F (x + μ • U t ω) (ξ t ω) - F x (ξ t ω)| * ‖U t ω‖) ≤
      |Cm (ξ t ω)| * ‖U t ω‖ ^ 2 :=
    calc μ⁻¹ * (|F (x + μ • U t ω) (ξ t ω) - F x (ξ t ω)| * ‖U t ω‖)
        ≤ μ⁻¹ * ((Cm (ξ t ω) * (μ * ‖U t ω‖)) * ‖U t ω‖) := by gcongr
      _ ≤ μ⁻¹ * ((|Cm (ξ t ω)| * (μ * ‖U t ω‖)) * ‖U t ω‖) := by gcongr; exact le_abs_self _
      _ = |Cm (ξ t ω)| * ‖U t ω‖ ^ 2 := by field_simp [hμ.ne']
  calc (μ⁻¹ * (|F (x + μ • U t ω) (ξ t ω) - F x (ξ t ω)| * ‖U t ω‖)) ^ 2
      ≤ (|Cm (ξ t ω)| * ‖U t ω‖ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = ‖U t ω‖ ^ 4 * Cm (ξ t ω) ^ 2 := by rw [mul_pow, sq_abs]; ring

private lemma memLp_zProxSGEst_at
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ μ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hμ : 0 < μ) (t : ℕ) (x : E) :
    MemLp (fun ω ↦ zProxSGEst F μ x (U t ω) (ξ t ω)) 2 P := by
  obtain ⟨D, hD_int, hD_ae⟩ := exists_dom_est_sq h hμ t
  have hm_est : Measurable (fun ω ↦ zProxSGEst F μ x (U t ω) (ξ t ω)) := by
    have hm1 : Measurable (fun ω ↦ F (x + μ • U t ω) (ξ t ω)) :=
      h.isStochasticWeaklyConvex_zero.measurable_uncurry.comp
        ((measurable_const.add ((h.measurable_U t).const_smul μ)).prodMk (h.measurable_xi t))
    have hm2 : Measurable (fun ω ↦ F x (ξ t ω)) :=
      h.isStochasticWeaklyConvex_zero.measurable_uncurry.comp
        (measurable_const.prodMk (h.measurable_xi t))
    exact ((hm1.sub hm2).smul (h.measurable_U t)).const_smul μ⁻¹
  exact (memLp_two_iff_integrable_sq_norm hm_est.aestronglyMeasurable).2
    (hD_int.mono' (hm_est.norm.pow_const 2).aestronglyMeasurable
      (hD_ae.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω x))

/-- **`L²` membership of the Z-ProxSG iterates**: under `IsZProxSGProcess`, `0 < μ`, and
`∀ k, 0 < α k`, every iterate `zProxSGIterate ... t` belongs to `L²(P)`. -/
theorem IsZProxSGProcess.memLp_zProxSGIterate
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ μ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {α : ℕ → ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hμ : 0 < μ) (hα : ∀ k, 0 < α k) (x₀ : E) (t : ℕ) :
    MemLp (zProxSGIterate F r μ α x₀ U ξ t) 2 P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  induction t with
  | zero => exact memLp_const x₀
  | succ t ih =>
      obtain ⟨D, hD_int, hD_ae⟩ := exists_dom_est_sq h hμ t
      have hlip_r := TauCeti.lipschitzWith_proximalMap h.isClosedConvexProper_r.isProper
        h.isClosedConvexProper_r.convex_epigraph h.isClosedConvexProper_r.lowerSemicontinuous (hα t)
      have hm_xt1 : Measurable (zProxSGIterate F r μ α x₀ U ξ (t + 1)) :=
        (measurable_zProxSGIterate h.isStochasticWeaklyConvex_zero.measurable_uncurry
          h.isClosedConvexProper_r μ hα x₀ U ξ (t + 1)).mono
            (zProxSGFiltration_le h.measurable_U h.measurable_xi (t + 1)) le_rfl
      refine (memLp_two_iff_integrable_sq_norm hm_xt1.aestronglyMeasurable).2 ?_
      set p0 : E := TauCeti.proximalMap r (α t) 0
      refine (((integrable_const (4 * ‖p0‖ ^ 2)).fun_add
        ((integrable_norm_sq_of_memLp ih).const_mul 4)).fun_add
          (hD_int.const_mul (4 * (α t : ℝ) ^ 2))).mono'
        (hm_xt1.norm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hD_ae] with ω hDω
      set xt : E := zProxSGIterate F r μ α x₀ U ξ t ω
      set gt : E := zProxSGEst F μ xt (U t ω) (ξ t ω)
      have hdist := hlip_r.dist_le_mul (xt - (α t : ℝ) • gt) 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero, NNReal.coe_one, one_mul] at hdist
      have hnorm : ‖zProxSGIterate F r μ α x₀ U ξ (t + 1) ω‖ ≤
          ‖p0‖ + ‖xt‖ + (α t : ℝ) * ‖gt‖ :=
        calc ‖TauCeti.proximalMap r (α t) (xt - (α t : ℝ) • gt)‖
            = ‖p0 + (TauCeti.proximalMap r (α t) (xt - (α t : ℝ) • gt) - p0)‖ := by
                rw [add_sub_cancel]
          _ ≤ ‖p0‖ + ‖TauCeti.proximalMap r (α t) (xt - (α t : ℝ) • gt) - p0‖ := norm_add_le _ _
          _ ≤ ‖p0‖ + ‖xt - (α t : ℝ) • gt‖ := by linarith
          _ ≤ ‖p0‖ + (‖xt‖ + ‖(α t : ℝ) • gt‖) := by linarith [norm_sub_le xt ((α t : ℝ) • gt)]
          _ = ‖p0‖ + ‖xt‖ + (α t : ℝ) * ‖gt‖ := by
              rw [norm_smul, Real.norm_of_nonneg (α t).coe_nonneg]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hgt_sq : ‖gt‖ ^ 2 ≤ D ω := hDω xt
      nlinarith [sq_nonneg (‖p0‖ - ‖xt‖), sq_nonneg (‖p0‖ - (α t : ℝ) * ‖gt‖),
        sq_nonneg (‖xt‖ - (α t : ℝ) * ‖gt‖), sq_nonneg (α t : ℝ)]

/-- **Deterministic-start one-step descent inequality**: for any fixed `x : E`, `t : ℕ`, `0 < μ`,
`ρ < barρ ≤ 2 * ρ`, `0 < α ≤ barρ⁻¹`, and `∫ C(ξ_0)² ≤ L²`,
`∫ ω, ‖zProxSGStep F r μ α x (U t ω) (ξ t ω) - xhat‖² ∂P ≤
  ‖x - xhat‖² + 4 * (d² + 2d) * α² * L² - 2 * α * (barρ - ρ) * ‖x - xhat‖²`. -/
theorem IsZProxSGProcess.integral_norm_zProxSGStep_sub_xhat_sq_le
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ barρ μ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L α : ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2) (hμ : 0 < μ)
    (hρ_lt : ρ < barρ) (hbarρ_le : barρ ≤ 2 * ρ) (hα_pos : 0 < α) (hα_le : (α : ℝ) ≤ barρ⁻¹)
    (t : ℕ) (x : E) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 (lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg
      hρ_lt)).le⟩
    let xhat : E := TauCeti.proximalMap
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r) γ x
    ∫ ω, ‖zProxSGStep F r μ α x (U t ω) (ξ t ω) - xhat‖ ^ 2 ∂P ≤
      ‖x - xhat‖ ^ 2 +
        4 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) *
          (α : ℝ) ^ 2 * (L : ℝ) ^ 2 -
        2 * (α : ℝ) * (barρ - ρ) * ‖x - xhat‖ ^ 2 := by
  dsimp only
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hbarρ_pos : 0 < barρ := lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg hρ_lt
  set fμ : E → ℝ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
  set γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 hbarρ_pos).le⟩
  set xhat : E := TauCeti.proximalMap (compositeObj fμ r) γ x
  set δ : ℝ := 1 - (α : ℝ) * barρ
  have hδ_nonneg : 0 ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_right hα_le hbarρ_pos.le
    rw [inv_mul_cancel₀ hbarρ_pos.ne'] at hmul; linarith
  have hrep := xhat_eq_proximalMap_r_gaussianSmoothed h.isStochasticWeaklyConvex_zero
    h.isClosedConvexProper_r hμ hρ_lt hbarρ_pos hα_pos x
  have hlip_r := TauCeti.lipschitzWith_proximalMap h.isClosedConvexProper_r.isProper
    h.isClosedConvexProper_r.convex_epigraph h.isClosedConvexProper_r.lowerSemicontinuous hα_pos
  set G : Ω → E := fun ω ↦ zProxSGEst F μ x (U t ω) (ξ t ω)
  have hG_lp : MemLp G 2 P := memLp_zProxSGEst_at h hμ t x
  have hdiff_lp : MemLp (fun ω ↦ G ω - ∇ fμ xhat) 2 P := hG_lp.sub (memLp_const _)
  have hstep_pt : ∀ ω : Ω, ‖zProxSGStep F r μ α x (U t ω) (ξ t ω) - xhat‖ ^ 2 ≤
      δ ^ 2 * ‖x - xhat‖ ^ 2 - 2 * δ * (α : ℝ) * ⟪x - xhat, G ω - ∇ fμ xhat⟫ +
        (α : ℝ) ^ 2 * ‖G ω - ∇ fμ xhat‖ ^ 2 := fun ω ↦ by
    have hnonexp := hlip_r.dist_le_mul (x - (α : ℝ) • G ω)
      (((α : ℝ) * barρ) • x - (α : ℝ) • ∇ fμ xhat + δ • xhat)
    dsimp only at hrep
    rw [← hrep, dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
      show (x - (α : ℝ) • G ω) - (((α : ℝ) * barρ) • x - (α : ℝ) • ∇ fμ xhat + δ • xhat) =
        δ • (x - xhat) - (α : ℝ) • (G ω - ∇ fμ xhat) by simp only [δ]; module] at hnonexp
    exact (pow_le_pow_left₀ (norm_nonneg _) hnonexp 2).trans_eq (by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hδ_nonneg,
        Real.norm_of_nonneg (α : ℝ≥0).coe_nonneg, real_inner_smul_left, real_inner_smul_right]
      ring)
  have hint_inner : Integrable (fun ω ↦ ⟪x - xhat, G ω - ∇ fμ xhat⟫) P :=
    (InnerProductSpace.toDual ℝ E (x - xhat)).integrable_comp (hdiff_lp.integrable one_le_two)
  have hint_sq : Integrable (fun ω ↦ ‖G ω - ∇ fμ xhat‖ ^ 2) P :=
    integrable_norm_sq_of_memLp hdiff_lp
  have hint_csub : Integrable
      (fun ω ↦ δ ^ 2 * ‖x - xhat‖ ^ 2 - 2 * δ * (α : ℝ) * ⟪x - xhat, G ω - ∇ fμ xhat⟫) P :=
    integrable_sub_fun (integrable_const _) (hint_inner.const_mul _)
  have hint_rhs : Integrable (fun ω ↦ δ ^ 2 * ‖x - xhat‖ ^ 2 -
      2 * δ * (α : ℝ) * ⟪x - xhat, G ω - ∇ fμ xhat⟫ +
      (α : ℝ) ^ 2 * ‖G ω - ∇ fμ xhat‖ ^ 2) P := hint_csub.fun_add (hint_sq.const_mul _)
  have hint_lhs : Integrable (fun ω ↦ ‖zProxSGStep F r μ α x (U t ω) (ξ t ω) - xhat‖ ^ 2) P := by
    have hm1 : Measurable (fun ω ↦ zProxSGStep F r μ α x (U t ω) (ξ t ω)) :=
      (measurable_zProxSGStep_uncurry h.isStochasticWeaklyConvex_zero.measurable_uncurry
        h.isClosedConvexProper_r μ hα_pos).comp
          (measurable_const.prodMk ((h.measurable_U t).prodMk (h.measurable_xi t)))
    exact hint_rhs.mono' ((hm1.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hstep_pt ω)
  have hmono := integral_mono hint_lhs hint_rhs hstep_pt
  rw [integral_add hint_csub (hint_sq.const_mul _),
    integral_sub (integrable_const _) (hint_inner.const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, integral_const_mul] at hmono
  have hswc_t := h.isStochasticWeaklyConvex_at t
  have hG_mean : ∫ ω, G ω ∂P = ∇ fμ x := by
    have h1 := hswc_t.2.1.grad_gaussianSmoothed_expectedObj_eq_bivariate
      (h.hasLaw_U t) (h.indepFun_U_xi t) hμ x
    rw [hswc_t.1] at h1; exact h1.symm
  have hinner_eq : ∫ ω, ⟪x - xhat, G ω - ∇ fμ xhat⟫ ∂P = ⟪x - xhat, ∇ fμ x - ∇ fμ xhat⟫ := by
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (InnerProductSpace.toDual ℝ E (x - xhat)) (hdiff_lp.integrable one_le_two)
    change ∫ ω, InnerProductSpace.toDual ℝ E (x - xhat) (G ω - ∇ fμ xhat) ∂P = _
    rw [hcomm, integral_sub (hG_lp.integrable one_le_two) (integrable_const _), hG_mean,
      integral_const, probReal_univ, one_smul]; rfl
  have hG_sq_le : ∫ ω, ‖G ω‖ ^ 2 ∂P ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2 :=
    hswc_t.2.1.integral_norm_onePointEst_sq_le (hswc_t.2.2.symm ▸ hL)
      (h.hasLaw_U t) (h.indepFun_U_xi t) hμ x
  have hgrad_sq_le := norm_grad_gaussianSmoothed_sq_le_of_sq_le (μ := μ) h hL xhat
  have hdiff_sq_le : ∫ ω, ‖G ω - ∇ fμ xhat‖ ^ 2 ∂P ≤
      4 * (((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2) := by
    have hle2 := integral_mono hint_sq
      (((integrable_norm_sq_of_memLp hG_lp).const_mul 2).fun_add
        (integrable_const (2 * ‖∇ fμ xhat‖ ^ 2))) fun ω ↦ by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (G ω) (∇ fμ xhat)) 2
      nlinarith [sq_nonneg (‖G ω‖ - ‖∇ fμ xhat‖)]
    rw [integral_add ((integrable_norm_sq_of_memLp hG_lp).const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hle2
    exact hle2.trans (by linarith [hG_sq_le, hgrad_sq_le])
  have hfμ_wc := h.isStochasticWeaklyConvex_zero.isWeaklyConvex_gaussianSmoothedFun
    h.isStochasticWeaklyConvex_zero.lipschitzWith_rmsLipModulus μ
  have hfμ_diff := (h.isStochasticWeaklyConvex_zero.contDiff_gaussianSmoothedFun_expectedObj
    hμ).differentiable one_ne_zero
  have hhypo : -ρ * ‖x - xhat‖ ^ 2 ≤ ⟪x - xhat, ∇ fμ x - ∇ fμ xhat⟫ := by
    rw [real_inner_comm]
    exact IsWeaklyConvex.inner_sub_ge_of_mem_innerFrechetSubdiff hfμ_wc
      (grad_mem_innerFrechetSubdiff_coe (hfμ_diff x))
      (grad_mem_innerFrechetSubdiff_coe (hfμ_diff xhat))
  have h1 : -(2 * δ * (α : ℝ)) * ⟪x - xhat, ∇ fμ x - ∇ fμ xhat⟫ ≤
      2 * δ * (α : ℝ) * ρ * ‖x - xhat‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hhypo (by positivity : 0 ≤ 2 * δ * (α : ℝ))
    linarith
  have h2 : (α : ℝ) ^ 2 * ∫ ω, ‖G ω - ∇ fμ xhat‖ ^ 2 ∂P ≤
      4 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) *
        (α : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_sq_le (sq_nonneg (α : ℝ)); linarith
  have hcoef_id : δ ^ 2 + 2 * δ * (α : ℝ) * ρ =
      1 - 2 * (α : ℝ) * (barρ - ρ) - (α : ℝ) ^ 2 * barρ * (2 * ρ - barρ) := by simp only [δ]; ring
  have hdrop : 0 ≤ (α : ℝ) ^ 2 * barρ * (2 * ρ - barρ) * ‖x - xhat‖ ^ 2 := by
    have h2ρ : 0 ≤ 2 * ρ - barρ := sub_nonneg.2 hbarρ_le; positivity
  rw [hinner_eq] at hmono; nlinarith

/-- **Conditional one-step descent property of Z-ProxSG iterates**: under `IsZProxSGProcess`,
`∫ C(ξ_0)² ≤ L²`, `0 < μ`, `ρ < barρ ≤ 2 * ρ`, `∀ k, 0 < α k`, and `∀ t, (α t : ℝ) ≤ barρ⁻¹`,
`P[‖x_{t+1} - xhat_t‖² | ℱ_t] ≤ᵐ[P] ‖x_t - xhat_t‖² + 4(d²+2d) α_t² L² -
  2 α_t (barρ - ρ) ‖x_t - xhat_t‖²`. -/
theorem IsZProxSGProcess.condExp_norm_zProxSGIterate_succ_sub_xhat_sq_ae_le
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ barρ μ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0} {α : ℕ → ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2) (hμ : 0 < μ)
    (hρ_lt : ρ < barρ) (hbarρ_le : barρ ≤ 2 * ρ) (hα_pos : ∀ k, 0 < α k)
    (hα_le : ∀ t, (α t : ℝ) ≤ barρ⁻¹) (x₀ : E) (t : ℕ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 (lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg
      hρ_lt)).le⟩
    let x := zProxSGIterate F r μ α x₀ U ξ
    let xhat : Ω → E := fun ω ↦ TauCeti.proximalMap
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
      γ (x t ω)
    P[fun ω ↦ ‖x (t + 1) ω - xhat ω‖ ^ 2 | zProxSGFiltration U ξ t] ≤ᵐ[P]
      fun ω ↦ ‖x t ω - xhat ω‖ ^ 2 +
        4 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) *
          (α t : ℝ) ^ 2 * (L : ℝ) ^ 2 -
        2 * (α t : ℝ) * (barρ - ρ) * ‖x t ω - xhat ω‖ ^ 2 := by
  dsimp only
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hbarρ_pos : 0 < barρ := lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg hρ_lt
  set fμ : E → ℝ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
  set γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 hbarρ_pos).le⟩
  set x := zProxSGIterate F r μ α x₀ U ξ
  set xhat : Ω → E := fun ω ↦ TauCeti.proximalMap (compositeObj fμ r) γ (x t ω)
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ_pos)
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by
    change 0 < 1 - ρ * barρ⁻¹; rw [sub_pos, ← div_eq_mul_inv, div_lt_one hbarρ_pos]; exact hρ_lt
  have hlip_prox := lipschitzWith_proximalMap_compositeObj
    (h.isStochasticWeaklyConvex_zero.isWeaklyConvex_gaussianSmoothedFun
      h.isStochasticWeaklyConvex_zero.lipschitzWith_rmsLipModulus μ)
    (h.isStochasticWeaklyConvex_zero.contDiff_gaussianSmoothedFun_expectedObj
      hμ).continuous.lowerSemicontinuous h.isClosedConvexProper_r hγ_pos hργ
  have hint_diff : Integrable (fun ω ↦ ‖x (t + 1) ω - xhat ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp ((h.memLp_zProxSGIterate hμ hα_pos x₀ (t + 1)).sub
      (memLp_comp_lipschitz hlip_prox (h.memLp_zProxSGIterate hμ hα_pos x₀ t)))
  let φ : E × (E × Ξ) → ℝ := fun p ↦
    ‖zProxSGStep F r μ (α t) p.1 p.2.1 p.2.2 - TauCeti.proximalMap (compositeObj fμ r) γ p.1‖ ^ 2
  have hφ_meas : StronglyMeasurable φ :=
    (((measurable_zProxSGStep_uncurry h.isStochasticWeaklyConvex_zero.measurable_uncurry
      h.isClosedConvexProper_r μ (hα_pos t)).sub
        (hlip_prox.continuous.measurable.comp measurable_fst)).norm.pow_const 2)
      |>.stronglyMeasurable
  have hce_eq := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (zProxSGFiltration_le h.measurable_U h.measurable_xi t)
    (measurable_zProxSGIterate h.isStochasticWeaklyConvex_zero.measurable_uncurry
      h.isClosedConvexProper_r μ hα_pos x₀ U ξ t)
    ((h.measurable_U t).prodMk (h.measurable_xi t))
    (h.indep_pair_zProxSGFiltration t) hφ_meas hint_diff
  filter_upwards [hce_eq] with ω hω
  change P[fun ω' ↦ φ (x t ω', (U t ω', ξ t ω')) | zProxSGFiltration U ξ t] ω ≤ _
  have hpull : (∫ y : E × Ξ, φ (x t ω, y) ∂P.map (fun ω' ↦ (U t ω', ξ t ω'))) =
      ∫ ω', ‖zProxSGStep F r μ (α t) (x t ω) (U t ω') (ξ t ω') - xhat ω‖ ^ 2 ∂P :=
    integral_map (f := fun y : E × Ξ ↦ φ (x t ω, y))
      ((h.measurable_U t).prodMk (h.measurable_xi t)).aemeasurable
      (hφ_meas.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [hω, hpull]
  exact h.integral_norm_zProxSGStep_sub_xhat_sq_le hL hμ hρ_lt hbarρ_le (hα_pos t) (hα_le t) t
    (x t ω)

/-- **Total-expectation one-step descent property of Z-ProxSG iterates**: taking expectations on
both sides of `condExp_norm_zProxSGIterate_succ_sub_xhat_sq_ae_le`. -/
theorem IsZProxSGProcess.integral_norm_zProxSGIterate_succ_sub_xhat_sq_le
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ barρ μ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0} {α : ℕ → ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2) (hμ : 0 < μ)
    (hρ_lt : ρ < barρ) (hbarρ_le : barρ ≤ 2 * ρ) (hα_pos : ∀ k, 0 < α k)
    (hα_le : ∀ t, (α t : ℝ) ≤ barρ⁻¹) (x₀ : E) (t : ℕ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 (lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg
      hρ_lt)).le⟩
    let x := zProxSGIterate F r μ α x₀ U ξ
    let xhat : Ω → E := fun ω ↦ TauCeti.proximalMap
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
      γ (x t ω)
    ∫ ω, ‖x (t + 1) ω - xhat ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖x t ω - xhat ω‖ ^ 2 ∂P +
        4 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) *
          (α t : ℝ) ^ 2 * (L : ℝ) ^ 2 -
        2 * (α t : ℝ) * (barρ - ρ) * ∫ ω, ‖x t ω - xhat ω‖ ^ 2 ∂P := by
  dsimp only
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hbarρ_pos : 0 < barρ := lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg hρ_lt
  set fμ : E → ℝ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
  set γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 hbarρ_pos).le⟩
  set x := zProxSGIterate F r μ α x₀ U ξ
  set xhat : Ω → E := fun ω ↦ TauCeti.proximalMap (compositeObj fμ r) γ (x t ω)
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ_pos)
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by
    change 0 < 1 - ρ * barρ⁻¹; rw [sub_pos, ← div_eq_mul_inv, div_lt_one hbarρ_pos]; exact hρ_lt
  have hlip_prox := lipschitzWith_proximalMap_compositeObj
    (h.isStochasticWeaklyConvex_zero.isWeaklyConvex_gaussianSmoothedFun
      h.isStochasticWeaklyConvex_zero.lipschitzWith_rmsLipModulus μ)
    (h.isStochasticWeaklyConvex_zero.contDiff_gaussianSmoothedFun_expectedObj
      hμ).continuous.lowerSemicontinuous h.isClosedConvexProper_r hγ_pos hργ
  have hxt_lp := h.memLp_zProxSGIterate hμ hα_pos x₀ t
  have hint_xt_xhat : Integrable (fun ω ↦ ‖x t ω - xhat ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp (hxt_lp.sub (memLp_comp_lipschitz hlip_prox hxt_lp))
  have hce := h.condExp_norm_zProxSGIterate_succ_sub_xhat_sq_ae_le hL hμ hρ_lt hbarρ_le hα_pos
    hα_le x₀ t
  dsimp only at hce
  have hmono := integral_mono_ae integrable_condExp
    (integrable_sub_fun (hint_xt_xhat.fun_add (integrable_const _)) (hint_xt_xhat.const_mul _)) hce
  rw [integral_condExp (zProxSGFiltration_le h.measurable_U h.measurable_xi t),
    integral_sub (hint_xt_xhat.fun_add (integrable_const _)) (hint_xt_xhat.const_mul _),
    integral_add hint_xt_xhat (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_const_mul] at hmono
  exact hmono

end IterateDescent

/-! ### 2. Moreau-Envelope Descent and Convergence Rates -/

section ConvergenceRates

private lemma integrable_moreauEnvelope_comp_of_memLp {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : E → ℝ} {r : E → EReal} {ρ : ℝ} {γ : ℝ≥0}
    (hf_wc : IsWeaklyConvex ρ f) (hf_cont : Continuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) {X : Ω → E} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ TauCeti.moreauEnvelope (compositeObj f r) γ (X ω)) P := by
  let φ : E → ℝ := TauCeti.moreauEnvelope (compositeObj f r) γ
  have hdiff :=
    differentiable_moreauEnvelope_compositeObj hf_wc hf_cont.lowerSemicontinuous hr hγ hργ
  have hlip_grad :=
    lipschitzWith_gradient_moreauEnvelope_compositeObj hf_wc hf_cont.lowerSemicontinuous hr hγ hργ
  set M : ℝ := (Real.toNNReal (max (γ : ℝ)⁻¹ (|ρ| / (1 - ρ * (γ : ℝ)))) : ℝ)
  have hquad : ∀ z : E, |φ z| ≤ |φ 0| + ‖∇ φ 0‖ * ‖z‖ + (M / 2) * ‖z‖ ^ 2 := fun z ↦ by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ (s • z)) ⟪∇ φ (t • z), z⟫ t := fun t ↦ by
      have h1 := (hdiff (t • z)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const z)
      simpa only [Function.comp_def, id_eq, one_smul, InnerProductSpace.toDual_apply_apply] using h1
    have hcont_d : Continuous (fun s : ℝ ↦ ⟪∇ φ (s • z), z⟫) :=
      (hlip_grad.continuous.comp (continuous_id.smul continuous_const)).inner continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ φ (s • z))
      (f' := fun s : ℝ ↦ ⟪∇ φ (s • z), z⟫) (fun t _ ↦ hderiv t) (hcont_d.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul] at hftc
    have hdiff_abs : |φ z - φ 0| ≤ ‖∇ φ 0‖ * ‖z‖ + (M / 2) * ‖z‖ ^ 2 := by
      rw [← hftc, ← Real.norm_eq_abs]
      have hcont_ub : Continuous (fun t : ℝ ↦ ‖∇ φ 0‖ * ‖z‖ + M * t * ‖z‖ ^ 2) := by fun_prop
      have hle_int : ‖∫ t in (0 : ℝ)..1, ⟪∇ φ (t • z), z⟫‖ ≤
          ∫ t in (0 : ℝ)..1, (‖∇ φ 0‖ * ‖z‖ + M * t * ‖z‖ ^ 2) := by
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
          (intervalIntegral.integral_mono_on zero_le_one (hcont_d.norm.intervalIntegrable 0 1)
            (hcont_ub.intervalIntegrable 0 1) fun t ht ↦ ?_)
        rw [Real.norm_eq_abs]
        have hlip_t := hlip_grad.dist_le_mul (t • z) 0
        rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_smul, Real.norm_of_nonneg ht.1] at hlip_t
        have hgrad_le : ‖∇ φ (t • z)‖ ≤ ‖∇ φ 0‖ + M * (t * ‖z‖) :=
          calc ‖∇ φ (t • z)‖ = ‖∇ φ 0 + (∇ φ (t • z) - ∇ φ 0)‖ := by rw [add_sub_cancel]
            _ ≤ ‖∇ φ 0‖ + ‖∇ φ (t • z) - ∇ φ 0‖ := norm_add_le _ _
            _ ≤ ‖∇ φ 0‖ + M * (t * ‖z‖) := by linarith
        calc |⟪∇ φ (t • z), z⟫| ≤ ‖∇ φ (t • z)‖ * ‖z‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖∇ φ 0‖ + M * (t * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _)
          _ = ‖∇ φ 0‖ * ‖z‖ + M * t * ‖z‖ ^ 2 := by ring
      have heval : ∫ t in (0 : ℝ)..1, (‖∇ φ 0‖ * ‖z‖ + M * t * ‖z‖ ^ 2) =
          ‖∇ φ 0‖ * ‖z‖ + (M / 2) * ‖z‖ ^ 2 := by
        have hint_lin : IntervalIntegrable (fun t : ℝ ↦ M * t * ‖z‖ ^ 2) volume 0 1 :=
          (by fun_prop : Continuous fun t : ℝ ↦ M * t * ‖z‖ ^ 2).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add intervalIntegrable_const hint_lin]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
        have hlin : ∫ t in (0 : ℝ)..1, M * t * ‖z‖ ^ 2 = (M * ‖z‖ ^ 2) * ∫ t in (0 : ℝ)..1, t := by
          rw [← intervalIntegral.integral_const_mul]; congr 1 with t; ring
        rw [hlin, integral_id]; ring
      linarith
    calc |φ z| = |φ 0 + (φ z - φ 0)| := by ring_nf
      _ ≤ |φ 0| + |φ z - φ 0| := abs_add_le _ _
      _ ≤ |φ 0| + ‖∇ φ 0‖ * ‖z‖ + (M / 2) * ‖z‖ ^ 2 := by linarith
  refine (((integrable_const _).fun_add ((hX.integrable one_le_two).norm.const_mul _)).fun_add
    ((integrable_norm_sq_of_memLp hX).const_mul _)).mono'
    (hdiff.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hquad (X ω))

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- **One-step expected Moreau-envelope descent**: under `IsZProxSGProcess`, `∫ C(ξ_0)² ≤ L²`,
`0 < μ`, `ρ < barρ ≤ 2 * ρ`, `∀ k, 0 < α k`, and `∀ t, (α t : ℝ) ≤ barρ⁻¹`,
`∫ ω, φ_μ^{1/barρ}(x_{t+1} ω) ∂P ≤ ∫ ω, φ_μ^{1/barρ}(x_t ω) ∂P -
  (α_t * (barρ - ρ) / barρ) * ∫ ω, ‖∇ φ_μ^{1/barρ}(x_t ω)‖² ∂P +
  2 * (d² + 2d) * barρ * α_t² * L²`. -/
theorem IsZProxSGProcess.integral_moreauEnvelope_zProxSGIterate_succ_le
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ barρ μ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0} {α : ℕ → ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2) (hμ : 0 < μ)
    (hρ_lt : ρ < barρ) (hbarρ_le : barρ ≤ 2 * ρ) (hα_pos : ∀ k, 0 < α k)
    (hα_le : ∀ t, (α t : ℝ) ≤ barρ⁻¹) (x₀ : E) (t : ℕ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 (lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg
      hρ_lt)).le⟩
    let φμ := TauCeti.moreauEnvelope
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r) γ
    ∫ ω, φμ (zProxSGIterate F r μ α x₀ U ξ (t + 1) ω) ∂P ≤
      ∫ ω, φμ (zProxSGIterate F r μ α x₀ U ξ t ω) ∂P -
        ((α t : ℝ) * (barρ - ρ) / barρ) *
          ∫ ω, ‖∇ φμ (zProxSGIterate F r μ α x₀ U ξ t ω)‖ ^ 2 ∂P +
        2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) *
          barρ * (α t : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
  dsimp only
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hbarρ_pos : 0 < barρ := lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg hρ_lt
  set fμ : E → ℝ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
  set γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 hbarρ_pos).le⟩
  set φμ : E → ℝ := TauCeti.moreauEnvelope (compositeObj fμ r) γ
  set x := zProxSGIterate F r μ α x₀ U ξ
  set xhat : Ω → E := fun ω ↦ TauCeti.proximalMap (compositeObj fμ r) γ (x t ω)
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ_pos)
  have hγ_coe : (γ : ℝ) = barρ⁻¹ := rfl
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by
    rw [hγ_coe, sub_pos, ← div_eq_mul_inv, div_lt_one hbarρ_pos]; exact hρ_lt
  have hγρ : (γ : ℝ) * ρ < 1 := by linarith
  have hfμ_wc := h.isStochasticWeaklyConvex_zero.isWeaklyConvex_gaussianSmoothedFun
    h.isStochasticWeaklyConvex_zero.lipschitzWith_rmsLipModulus μ
  have hfμ_cont :=
    (h.isStochasticWeaklyConvex_zero.contDiff_gaussianSmoothedFun_expectedObj hμ).continuous
  have hlip_prox := lipschitzWith_proximalMap_compositeObj hfμ_wc hfμ_cont.lowerSemicontinuous
    h.isClosedConvexProper_r hγ_pos hργ
  have hxt_lp := h.memLp_zProxSGIterate hμ hα_pos x₀ t
  have hxt1_lp := h.memLp_zProxSGIterate hμ hα_pos x₀ (t + 1)
  have hxhat_lp : MemLp xhat 2 P := memLp_comp_lipschitz hlip_prox hxt_lp
  have hpt : ∀ ω : Ω, φμ (x (t + 1) ω) ≤
      φμ (x t ω) + (barρ / 2) * ‖x (t + 1) ω - xhat ω‖ ^ 2 -
        (barρ / 2) * ‖x t ω - xhat ω‖ ^ 2 := fun ω ↦ by
    have hle1 := moreauEnvelope_compositeObj_add_le hfμ_wc hfμ_cont.lowerSemicontinuous
      h.isClosedConvexProper_r hγ_pos hργ (x (t + 1) ω)
      (apply_proximalMap_compositeObj_ne_top hfμ_wc hfμ_cont.lowerSemicontinuous
        h.isClosedConvexProper_r hγ_pos hργ (x t ω))
    have hnn : 0 ≤ ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) *
        ‖xhat ω - TauCeti.proximalMap (compositeObj fμ r) γ (x (t + 1) ω)‖ ^ 2 := by
      have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ_pos; positivity
    have hdiv1 : ‖x (t + 1) ω - xhat ω‖ ^ 2 / (2 * (γ : ℝ)) =
        (barρ / 2) * ‖x (t + 1) ω - xhat ω‖ ^ 2 := by rw [hγ_coe]; field_simp [hbarρ_pos.ne']
    have heq_xt := moreauEnvelope_compositeObj_eq_of_mul_lt_one hfμ_wc hfμ_cont
      h.isClosedConvexProper_r hγ_pos hγρ (x t ω)
    have hdiv0 : (2 * (γ : ℝ))⁻¹ * ‖xhat ω - x t ω‖ ^ 2 =
        (barρ / 2) * ‖x t ω - xhat ω‖ ^ 2 := by
      rw [hγ_coe, norm_sub_rev]; field_simp [hbarρ_pos.ne']
    linarith
  have hint_φt := integrable_moreauEnvelope_comp_of_memLp hfμ_wc hfμ_cont
    h.isClosedConvexProper_r hγ_pos hργ hxt_lp
  have hint_φt1 := integrable_moreauEnvelope_comp_of_memLp hfμ_wc hfμ_cont
    h.isClosedConvexProper_r hγ_pos hργ hxt1_lp
  have hint_d1 : Integrable (fun ω ↦ ‖x (t + 1) ω - xhat ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp (hxt1_lp.sub hxhat_lp)
  have hint_d0 : Integrable (fun ω ↦ ‖x t ω - xhat ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp (hxt_lp.sub hxhat_lp)
  have hint_step := integral_mono hint_φt1
    (integrable_sub_fun (hint_φt.fun_add (hint_d1.const_mul (barρ / 2)))
      (hint_d0.const_mul (barρ / 2))) hpt
  rw [integral_sub (hint_φt.fun_add (hint_d1.const_mul (barρ / 2))) (hint_d0.const_mul (barρ / 2)),
    integral_add hint_φt (hint_d1.const_mul (barρ / 2)), integral_const_mul,
    integral_const_mul] at hint_step
  have hdesc := h.integral_norm_zProxSGIterate_succ_sub_xhat_sq_le hL hμ hρ_lt hbarρ_le hα_pos
    hα_le x₀ t
  dsimp only at hdesc
  have hint_grad : ∫ ω, ‖∇ φμ (x t ω)‖ ^ 2 ∂P = barρ ^ 2 * ∫ ω, ‖x t ω - xhat ω‖ ^ 2 ∂P := by
    have hgrad_pt : ∀ ω : Ω, ‖∇ φμ (x t ω)‖ ^ 2 = barρ ^ 2 * ‖x t ω - xhat ω‖ ^ 2 := fun ω ↦ by
      rw [gradient_moreauEnvelope_compositeObj_of_mul_lt_one hfμ_wc hfμ_cont
        h.isClosedConvexProper_r hγ_pos hγρ (x t ω), hγ_coe, inv_inv, norm_smul,
        Real.norm_of_nonneg hbarρ_pos.le, mul_pow]
    simp_rw [hgrad_pt]; exact integral_const_mul _ _
  have hmul_desc := mul_le_mul_of_nonneg_left hdesc (by positivity : 0 ≤ barρ / 2)
  have halg_coef : ((α t : ℝ) * (barρ - ρ) / barρ) * (barρ ^ 2 * ∫ ω, ‖x t ω - xhat ω‖ ^ 2 ∂P) =
      (barρ / 2) * (2 * (α t : ℝ) * (barρ - ρ) * ∫ ω, ‖x t ω - xhat ω‖ ^ 2 ∂P) := by
    field_simp [hbarρ_pos.ne']
  rw [hint_grad, halg_coef]; linarith

/-- **Weighted-sum stationarity bound** for the Moreau envelope gradient along Z-ProxSG iterates
over `t ∈ {0, …, T}` when `compositeObj f_μ r` is globally bounded below by `φ_min : ℝ`. -/
theorem IsZProxSGProcess.weighted_sum_integral_norm_grad_moreauEnvelope_le
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ barρ μ φ_min : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0} {α : ℕ → ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2) (hμ : 0 < μ)
    (hρ_lt : ρ < barρ) (hbarρ_le : barρ ≤ 2 * ρ) (hα_pos : ∀ k, 0 < α k)
    (hα_le : ∀ t, (α t : ℝ) ≤ barρ⁻¹)
    (hmin : ∀ y : E, (φ_min : EReal) ≤
      compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r y)
    (x₀ : E) (T : ℕ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 (lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg
      hρ_lt)).le⟩
    let φμ := TauCeti.moreauEnvelope
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r) γ
    ∑ t ∈ Finset.range (T + 1),
        zProxSGWeight α T t * ∫ ω, ‖∇ φμ (zProxSGIterate F r μ α x₀ U ξ t ω)‖ ^ 2 ∂P ≤
      (barρ / (barρ - ρ)) *
        ((φμ x₀ - φ_min +
          2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) *
            barρ * (L : ℝ) ^ 2 * ∑ t ∈ Finset.range (T + 1), (α t : ℝ) ^ 2) /
          ∑ t ∈ Finset.range (T + 1), (α t : ℝ)) := by
  dsimp only
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hbarρ_pos : 0 < barρ := lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg hρ_lt
  have hdiff_pos : 0 < barρ - ρ := sub_pos.2 hρ_lt
  set fμ : E → ℝ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
  set γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 hbarρ_pos).le⟩
  set φμ : E → ℝ := TauCeti.moreauEnvelope (compositeObj fμ r) γ
  set x := zProxSGIterate F r μ α x₀ U ξ
  set dterm : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ_pos)
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by
    change 0 < 1 - ρ * barρ⁻¹; rw [sub_pos, ← div_eq_mul_inv, div_lt_one hbarρ_pos]; exact hρ_lt
  have hfμ_wc := h.isStochasticWeaklyConvex_zero.isWeaklyConvex_gaussianSmoothedFun
    h.isStochasticWeaklyConvex_zero.lipschitzWith_rmsLipModulus μ
  have hfμ_cont :=
    (h.isStochasticWeaklyConvex_zero.contDiff_gaussianSmoothedFun_expectedObj hμ).continuous
  have hsum_le :
      ∑ t ∈ Finset.range (T + 1),
        ((α t : ℝ) * (barρ - ρ) / barρ) * ∫ ω, ‖∇ φμ (x t ω)‖ ^ 2 ∂P ≤
      ∑ t ∈ Finset.range (T + 1),
        ((∫ ω, φμ (x t ω) ∂P - ∫ ω, φμ (x (t + 1) ω) ∂P) +
          2 * dterm * barρ * (L : ℝ) ^ 2 * (α t : ℝ) ^ 2) :=
    Finset.sum_le_sum fun t _ ↦ by
      have hs := h.integral_moreauEnvelope_zProxSGIterate_succ_le hL hμ hρ_lt hbarρ_le hα_pos
        hα_le x₀ t
      dsimp only at hs
      linarith [show 2 * dterm * barρ * (L : ℝ) ^ 2 * (α t : ℝ) ^ 2 =
        2 * dterm * barρ * (α t : ℝ) ^ 2 * (L : ℝ) ^ 2 by ring]
  have htele :
      ∑ t ∈ Finset.range (T + 1), (∫ ω, φμ (x t ω) ∂P - ∫ ω, φμ (x (t + 1) ω) ∂P) =
        φμ x₀ - ∫ ω, φμ (x (T + 1) ω) ∂P := by
    have htel := Finset.sum_range_sub' (fun k ↦ ∫ ω, φμ (x k ω) ∂P) (T + 1)
    have h0 : ∫ ω, φμ (x 0 ω) ∂P = φμ x₀ := by simp [x, integral_const, probReal_univ]
    linarith
  have hlow_int : φ_min ≤ ∫ ω, φμ (x (T + 1) ω) ∂P := by
    have hlow_pt : ∀ y : E, φ_min ≤ φμ y := fun y ↦ by
      have hmy : (φ_min : EReal) ≤ TauCeti.moreauYosida (compositeObj fμ r) γ y :=
        TauCeti.le_moreauYosida_iff.2 fun z _ ↦
          (hmin z).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
      rwa [← coe_moreauEnvelope_compositeObj_eq_moreauYosida hfμ_wc hfμ_cont.lowerSemicontinuous
        h.isClosedConvexProper_r hγ_pos hργ y, EReal.coe_le_coe_iff] at hmy
    have hle := integral_mono (integrable_const φ_min)
      (integrable_moreauEnvelope_comp_of_memLp hfμ_wc hfμ_cont h.isClosedConvexProper_r hγ_pos hργ
        (h.memLp_zProxSGIterate hμ hα_pos x₀ (T + 1))) (fun ω ↦ hlow_pt (x (T + 1) ω))
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  rw [Finset.sum_add_distrib, htele, ← Finset.mul_sum,
    show ∑ t ∈ Finset.range (T + 1),
        ((α t : ℝ) * (barρ - ρ) / barρ) * ∫ ω, ‖∇ φμ (x t ω)‖ ^ 2 ∂P =
      ((barρ - ρ) / barρ) *
        ∑ t ∈ Finset.range (T + 1), (α t : ℝ) * ∫ ω, ‖∇ φμ (x t ω)‖ ^ 2 ∂P by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring] at hsum_le
  have hsum_α_pos : 0 < ∑ i ∈ Finset.range (T + 1), (α i : ℝ) :=
    lt_of_lt_of_le (NNReal.coe_pos.2 (hα_pos 0))
      (Finset.single_le_sum (fun i _ ↦ (α i).coe_nonneg) (Finset.mem_range.2 (Nat.succ_pos T)))
  have hsum_bound :
      ∑ t ∈ Finset.range (T + 1), (α t : ℝ) * ∫ ω, ‖∇ φμ (x t ω)‖ ^ 2 ∂P ≤
      (barρ / (barρ - ρ)) *
        (φμ x₀ - φ_min +
          2 * dterm * barρ * (L : ℝ) ^ 2 * ∑ t ∈ Finset.range (T + 1), (α t : ℝ) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (show ((barρ - ρ) / barρ) *
        ∑ t ∈ Finset.range (T + 1), (α t : ℝ) * ∫ ω, ‖∇ φμ (x t ω)‖ ^ 2 ∂P ≤
        φμ x₀ - φ_min +
          2 * dterm * barρ * (L : ℝ) ^ 2 * ∑ t ∈ Finset.range (T + 1), (α t : ℝ) ^ 2 by linarith)
      (div_pos hbarρ_pos hdiff_pos).le
    rwa [← mul_assoc, div_mul_div_cancel₀ hdiff_pos.ne', div_self hbarρ_pos.ne', one_mul] at hmul
  rw [show ∑ t ∈ Finset.range (T + 1), zProxSGWeight α T t * ∫ ω, ‖∇ φμ (x t ω)‖ ^ 2 ∂P =
      (∑ t ∈ Finset.range (T + 1), (α t : ℝ) * ∫ ω, ‖∇ φμ (x t ω)‖ ^ 2 ∂P) /
        ∑ i ∈ Finset.range (T + 1), (α i : ℝ) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun t _ ↦ by
        rw [zProxSGWeight_apply, div_mul_eq_mul_div], ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsum_bound hsum_α_pos.le

/-- **Product-space convergence bound for the randomized return point `x_{t*}`**: under
`IsZProxSGProcess`, `∫ C(ξ_0)² ≤ L²`, `0 < μ`, `ρ < barρ ≤ 2 * ρ`, `∀ k, 0 < α k`,
`∀ t, (α t : ℝ) ≤ barρ⁻¹`, and lower bound `φ_min`,
`∫ p, ‖∇ φ_μ^{1/barρ}(x_{p.2} p.1)‖² ∂(P.prod (zProxSGIndexMeasure α T)) ≤
  (barρ / (barρ - ρ)) * ((φ_μ^{1/barρ}(x_0) - φ_min + 2(d² + 2d) barρ L² ∑ α_t²) / ∑ α_t)`. -/
theorem IsZProxSGProcess.integral_norm_grad_moreauEnvelope_zProxSGReturn_le
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ barρ μ φ_min : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0} {α : ℕ → ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2) (hμ : 0 < μ)
    (hρ_lt : ρ < barρ) (hbarρ_le : barρ ≤ 2 * ρ) (hα_pos : ∀ k, 0 < α k)
    (hα_le : ∀ t, (α t : ℝ) ≤ barρ⁻¹)
    (hmin : ∀ y : E, (φ_min : EReal) ≤
      compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r y)
    (x₀ : E) (T : ℕ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 (lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg
      hρ_lt)).le⟩
    let φμ := TauCeti.moreauEnvelope
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r) γ
    ∫ p : Ω × ℕ, ‖∇ φμ (zProxSGIterate F r μ α x₀ U ξ p.2 p.1)‖ ^ 2
        ∂(P.prod (zProxSGIndexMeasure α T)) ≤
      (barρ / (barρ - ρ)) *
        ((φμ x₀ - φ_min +
          2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) *
            barρ * (L : ℝ) ^ 2 * ∑ t ∈ Finset.range (T + 1), (α t : ℝ) ^ 2) /
          ∑ t ∈ Finset.range (T + 1), (α t : ℝ)) := by
  dsimp only
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hbarρ_pos : 0 < barρ := lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg hρ_lt
  set fμ : E → ℝ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
  set γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 hbarρ_pos).le⟩
  set φμ : E → ℝ := TauCeti.moreauEnvelope (compositeObj fμ r) γ
  have hγ_pos : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ_pos)
  have hργ : 0 < 1 - ρ * (γ : ℝ) := by
    change 0 < 1 - ρ * barρ⁻¹; rw [sub_pos, ← div_eq_mul_inv, div_lt_one hbarρ_pos]; exact hρ_lt
  have hlip_grad := lipschitzWith_gradient_moreauEnvelope_compositeObj
    (h.isStochasticWeaklyConvex_zero.isWeaklyConvex_gaussianSmoothedFun
      h.isStochasticWeaklyConvex_zero.lipschitzWith_rmsLipModulus μ)
    (h.isStochasticWeaklyConvex_zero.contDiff_gaussianSmoothedFun_expectedObj
      hμ).continuous.lowerSemicontinuous h.isClosedConvexProper_r hγ_pos hργ
  have hsum_pos : 0 < ∑ i ∈ Finset.range (T + 1), (α i : ℝ) :=
    lt_of_lt_of_le (NNReal.coe_pos.2 (hα_pos 0))
      (Finset.single_le_sum (fun i _ ↦ (α i).coe_nonneg) (Finset.mem_range.2 (Nat.succ_pos T)))
  have hint_grad : ∀ t ∈ Finset.range (T + 1),
      Integrable (fun ω ↦ ‖∇ φμ (zProxSGIterate F r μ α x₀ U ξ t ω)‖ ^ 2) P := fun t _ ↦
    integrable_norm_sq_of_memLp
      (memLp_comp_lipschitz hlip_grad (h.memLp_zProxSGIterate hμ hα_pos x₀ t))
  rw [integral_prod_zProxSGIndexMeasure_eq_sum (ψ := fun y : E ↦ ‖∇ φμ y‖ ^ 2) hsum_pos hint_grad]
  simpa only [smul_eq_mul] using
    h.weighted_sum_integral_norm_grad_moreauEnvelope_le hL hμ hρ_lt hbarρ_le hα_pos hα_le hmin x₀ T

/-- Corollary of `integral_norm_grad_moreauEnvelope_zProxSGReturn_le` when `compositeObj f_μ r`
attains its global minimum at a point `x_star : E` (`IsMinOn _ Set.univ x_star`). -/
theorem IsZProxSGProcess.integral_norm_grad_moreauEnvelope_return_le_of_isMinOn
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ barρ μ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0} {α : ℕ → ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2) (hμ : 0 < μ)
    (hρ_lt : ρ < barρ) (hbarρ_le : barρ ≤ 2 * ρ) (hα_pos : ∀ k, 0 < α k)
    (hα_le : ∀ t, (α t : ℝ) ≤ barρ⁻¹) {x_star : E}
    (hstar : IsMinOn
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
      Set.univ x_star) (x₀ : E) (T : ℕ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, (inv_pos.2 (lt_of_le_of_lt h.isStochasticWeaklyConvex_zero.rho_nonneg
      hρ_lt)).le⟩
    let fμ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
    let φμ := TauCeti.moreauEnvelope (compositeObj fμ r) γ
    ∫ p : Ω × ℕ, ‖∇ φμ (zProxSGIterate F r μ α x₀ U ξ p.2 p.1)‖ ^ 2
        ∂(P.prod (zProxSGIndexMeasure α T)) ≤
      (barρ / (barρ - ρ)) *
        ((φμ x₀ - (compositeObj fμ r x_star).toReal +
          2 * ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) *
            barρ * (L : ℝ) ^ 2 * ∑ t ∈ Finset.range (T + 1), (α t : ℝ) ^ 2) /
          ∑ t ∈ Finset.range (T + 1), (α t : ℝ)) := by
  dsimp only
  set fμ : E → ℝ := gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))
  have hstar_top : compositeObj fμ r x_star ≠ ⊤ := fun htop ↦ by
    obtain ⟨z₀, hz₀⟩ := h.isClosedConvexProper_r.exists_ne_top
    have hle := isMinOn_univ_iff.1 hstar z₀
    rw [htop, top_le_iff] at hle; exact hz₀ (compositeObj_eq_top_iff.1 hle)
  exact h.integral_norm_grad_moreauEnvelope_zProxSGReturn_le hL hμ hρ_lt hbarρ_le hα_pos hα_le
    (fun y ↦ by
      rw [EReal.coe_toReal hstar_top (compositeObj_ne_bot h.isClosedConvexProper_r.ne_bot x_star)]
      exact isMinOn_univ_iff.1 hstar y) x₀ T

/-- Constant step size
`α = (1 / 2) * min (1 / ρ) (√(Δ / ((d² + 2d) * ρ * L² * (T + 1))))` in `ℝ≥0`. -/
def zProxSGConstStep (d : ℕ) (ρ Δ L : ℝ) (T : ℕ) : ℝ≥0 :=
  Real.toNNReal ((1 / 2 : ℝ) *
    min (1 / ρ) (Real.sqrt (Δ / (((d : ℝ) ^ 2 + 2 * (d : ℝ)) * ρ * L ^ 2 * ((T : ℝ) + 1)))))

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».zProxSGConstStep`. -/
theorem zProxSGConstStep_def (d : ℕ) (ρ Δ L : ℝ) (T : ℕ) :
    zProxSGConstStep d ρ Δ L T =
      Real.toNNReal ((1 / 2 : ℝ) *
        min (1 / ρ)
          (Real.sqrt (Δ / (((d : ℝ) ^ 2 + 2 * (d : ℝ)) * ρ * L ^ 2 * ((T : ℝ) + 1))))) := rfl

/-- Real coercion of `zProxSGConstStep` when `0 < ρ`. -/
theorem coe_zProxSGConstStep {d : ℕ} {ρ Δ L : ℝ} (hρ : 0 < ρ) (T : ℕ) :
    (zProxSGConstStep d ρ Δ L T : ℝ) =
      (1 / 2 : ℝ) *
        min (1 / ρ)
          (Real.sqrt (Δ / (((d : ℝ) ^ 2 + 2 * (d : ℝ)) * ρ * L ^ 2 * ((T : ℝ) + 1)))) := by
  rw [zProxSGConstStep_def, Real.coe_toNNReal]
  exact mul_nonneg (by norm_num) (le_min (by positivity) (Real.sqrt_nonneg _))

/-- Positivity of `zProxSGConstStep` when `0 < d`, `0 < ρ`, `0 < Δ`, and `0 < L`. -/
theorem zProxSGConstStep_pos {d : ℕ} {ρ Δ L : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (hL : 0 < L) (T : ℕ) : 0 < zProxSGConstStep d ρ Δ L T := by
  rw [zProxSGConstStep_def, Real.toNNReal_pos]
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  exact mul_pos (by norm_num) (lt_min (by positivity) (Real.sqrt_pos.2 (by positivity)))

/-- Upper bound `(zProxSGConstStep d ρ Δ L T : ℝ) ≤ (2 * ρ)⁻¹` when `0 < ρ`. -/
theorem coe_zProxSGConstStep_le_inv_two_mul {d : ℕ} {ρ Δ L : ℝ} (hρ : 0 < ρ) (T : ℕ) :
    (zProxSGConstStep d ρ Δ L T : ℝ) ≤ (2 * ρ)⁻¹ := by
  rw [coe_zProxSGConstStep hρ T]
  calc (1 / 2 : ℝ) *
        min (1 / ρ)
          (Real.sqrt (Δ / (((d : ℝ) ^ 2 + 2 * (d : ℝ)) * ρ * L ^ 2 * ((T : ℝ) + 1))))
      ≤ (1 / 2 : ℝ) * (1 / ρ) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    _ = (2 * ρ)⁻¹ := by field_simp [hρ.ne']

/-- **Constant step-size convergence rate**: for `barρ = 2 * ρ` (`0 < ρ`), `[Nontrivial E]`,
`0 < Δ`, `0 < (L : ℝ)`, `φ_μ^{1/(2ρ)}(x_0) - φ_min ≤ Δ`, and constant step size
`α = zProxSGConstStep (finrank ℝ E) ρ Δ L T`, the randomized return point `x_{t*}` satisfies
`∫ p, ‖∇ φ_μ^{1/(2ρ)}(x_{p.2} p.1)‖² ∂(P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)) ≤
  8 * max ((Δ * ρ) / (T + 1)) (L * √((Δ * ρ * d * (d + 2)) / (T + 1)))`. -/
theorem IsZProxSGProcess.integral_norm_grad_moreauEnvelope_constStep_le [Nontrivial E]
    {P : Measure Ω} {F : E → Ξ → ℝ} {r : E → EReal} {ρ μ φ_min Δ : ℝ} {C : Ξ → ℝ}
    {U : ℕ → Ω → E} {ξ : ℕ → Ω → Ξ} {L : ℝ≥0}
    (h : IsZProxSGProcess P F r ρ C U ξ) (hL : ∫ ω, C (ξ 0 ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2)
    (hL_pos : 0 < (L : ℝ)) (hμ : 0 < μ) (hρ : 0 < ρ) (hΔ : 0 < Δ)
    (hmin : ∀ y : E, (φ_min : EReal) ≤
      compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r y)
    (x₀ : E) (T : ℕ)
    (hΔ_ge : TauCeti.moreauEnvelope
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r)
        ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩ x₀ - φ_min ≤ Δ) :
    let d : ℕ := Module.finrank ℝ E
    let γ : ℝ≥0 := ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩
    let φμ := TauCeti.moreauEnvelope
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r) γ
    let α : ℝ≥0 := zProxSGConstStep d ρ Δ (L : ℝ) T
    ∫ p : Ω × ℕ, ‖∇ φμ (zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ p.2 p.1)‖ ^ 2
        ∂(P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)) ≤
      8 * max ((Δ * ρ) / ((T : ℝ) + 1))
        ((L : ℝ) * Real.sqrt ((Δ * ρ * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1))) := by
  dsimp only
  set d : ℕ := Module.finrank ℝ E; have hd_pos : 0 < d := Module.finrank_pos
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
  set γ : ℝ≥0 := ⟨(2 * ρ)⁻¹, (inv_pos.2 (by positivity : 0 < 2 * ρ)).le⟩
  set φμ := TauCeti.moreauEnvelope
    (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F (ξ 0))) r) γ
  set α : ℝ≥0 := zProxSGConstStep d ρ Δ (L : ℝ) T
  have hα_pos : 0 < α := zProxSGConstStep_pos hd_pos hρ hΔ hL_pos T
  have hα_real_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.2 hα_pos
  have hgen := h.integral_norm_grad_moreauEnvelope_zProxSGReturn_le hL hμ
    (barρ := 2 * ρ) (by linarith) le_rfl (fun _ ↦ hα_pos)
    (fun _ ↦ coe_zProxSGConstStep_le_inv_two_mul hρ T) hmin x₀ T
  dsimp only at hgen
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  set D : ℝ := (d : ℝ) ^ 2 + 2 * (d : ℝ); have hD_pos : 0 < D := by positivity
  have hD_eq : (d : ℝ) * ((d : ℝ) + 2) = D := by simp only [D]; ring
  have hstep_bd :
      ∫ p : Ω × ℕ, ‖∇ φμ (zProxSGIterate F r μ (fun _ ↦ α) x₀ U ξ p.2 p.1)‖ ^ 2
          ∂(P.prod (zProxSGIndexMeasure (fun _ ↦ α) T)) ≤
        2 * (Δ / (((T : ℝ) + 1) * (α : ℝ)) + 4 * D * ρ * (L : ℝ) ^ 2 * (α : ℝ)) := by
    refine hgen.trans ?_
    have hsum1 : ∑ _ ∈ Finset.range (T + 1), (α : ℝ) = ((T : ℝ) + 1) * (α : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hsum2 : ∑ _ ∈ Finset.range (T + 1), (α : ℝ) ^ 2 = ((T : ℝ) + 1) * (α : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [show 2 * ρ / (2 * ρ - ρ) = 2 by field_simp [hρ.ne']; ring, hsum1, hsum2]
    have hdiv := div_le_div_of_nonneg_right
      (show φμ x₀ - φ_min + 2 * D * (2 * ρ) * (L : ℝ) ^ 2 * (((T : ℝ) + 1) * (α : ℝ) ^ 2) ≤
        Δ + 4 * D * ρ * (L : ℝ) ^ 2 * (((T : ℝ) + 1) * (α : ℝ) ^ 2) by linarith)
      (by positivity : 0 ≤ ((T : ℝ) + 1) * (α : ℝ))
    have hsplit : (Δ + 4 * D * ρ * (L : ℝ) ^ 2 * (((T : ℝ) + 1) * (α : ℝ) ^ 2)) /
        (((T : ℝ) + 1) * (α : ℝ)) =
        Δ / (((T : ℝ) + 1) * (α : ℝ)) + 4 * D * ρ * (L : ℝ) ^ 2 * (α : ℝ) := by
      field_simp [hT_pos.ne', hα_real_pos.ne']
    linarith
  set S : ℝ := Real.sqrt (Δ / (D * ρ * (L : ℝ) ^ 2 * ((T : ℝ) + 1)))
  have hS_pos : 0 < S := Real.sqrt_pos.2 (by positivity)
  have hS_sq : S ^ 2 = Δ / (D * ρ * (L : ℝ) ^ 2 * ((T : ℝ) + 1)) := Real.sq_sqrt (by positivity)
  have hα_eq : (α : ℝ) = (1 / 2 : ℝ) * min (1 / ρ) S := coe_zProxSGConstStep hρ T
  set R : ℝ := (L : ℝ) * Real.sqrt ((Δ * ρ * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1))
  have hR_nonneg : 0 ≤ R := by positivity
  have hprod_S : D * ρ * (L : ℝ) ^ 2 * S = R := by
    have hmul_eq : (D * ρ * (L : ℝ) ^ 2 * S) ^ 2 = R ^ 2 := by
      have hsq1 : (D * ρ * (L : ℝ) ^ 2 * S) ^ 2 = (D * ρ * (L : ℝ) ^ 2) ^ 2 * S ^ 2 := mul_pow _ _ 2
      have hsq2 : R ^ 2 = (L : ℝ) ^ 2 * ((Δ * ρ * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1)) := by
        simp only [R, mul_pow, Real.sq_sqrt (by positivity :
          0 ≤ (Δ * ρ * (d : ℝ) * ((d : ℝ) + 2)) / ((T : ℝ) + 1))]
      rw [hsq1, hsq2, hS_sq,
        show Δ * ρ * (d : ℝ) * ((d : ℝ) + 2) = Δ * ρ * D by rw [← hD_eq]; ring]
      field_simp [hD_pos.ne', hρ.ne', hL_pos.ne', hT_pos.ne']
    have hpos1 : 0 ≤ D * ρ * (L : ℝ) ^ 2 * S := by positivity
    nlinarith [sq_nonneg (D * ρ * (L : ℝ) ^ 2 * S - R)]
  have hdiv_S : Δ / (((T : ℝ) + 1) * S) = D * ρ * (L : ℝ) ^ 2 * S := by
    have hmul : D * ρ * (L : ℝ) ^ 2 * (((T : ℝ) + 1) * S ^ 2) = Δ := by
      rw [hS_sq]; field_simp [hD_pos.ne', hρ.ne', hL_pos.ne', hT_pos.ne']
    rw [div_eq_iff (by positivity : ((T : ℝ) + 1) * S ≠ 0)]
    linarith [show D * ρ * (L : ℝ) ^ 2 * S * (((T : ℝ) + 1) * S) =
      D * ρ * (L : ℝ) ^ 2 * (((T : ℝ) + 1) * S ^ 2) by ring]
  refine hstep_bd.trans ?_
  rcases le_total (1 / ρ) S with hcase | hcase
  · have hα_val : (α : ℝ) = 1 / (2 * ρ) := by rw [hα_eq, min_eq_left hcase]; ring
    have h1_sq : (1 / ρ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hcase 2
    rw [hS_sq] at h1_sq
    have hterm2_le : D * (L : ℝ) ^ 2 ≤ Δ * ρ / ((T : ℝ) + 1) := by
      have hmul := mul_le_mul_of_nonneg_left h1_sq (by positivity : 0 ≤ D * ρ ^ 2 * (L : ℝ) ^ 2)
      have hlhs : D * ρ ^ 2 * (L : ℝ) ^ 2 * (1 / ρ) ^ 2 = D * (L : ℝ) ^ 2 := by field_simp [hρ.ne']
      have hrhs : D * ρ ^ 2 * (L : ℝ) ^ 2 * (Δ / (D * ρ * (L : ℝ) ^ 2 * ((T : ℝ) + 1))) =
          Δ * ρ / ((T : ℝ) + 1) := by field_simp [hD_pos.ne', hρ.ne', hL_pos.ne', hT_pos.ne']
      linarith
    have hterm1 : Δ / (((T : ℝ) + 1) * (α : ℝ)) = 2 * (Δ * ρ / ((T : ℝ) + 1)) := by
      rw [hα_val]; field_simp [hT_pos.ne', hρ.ne']
    have hterm2 : 4 * D * ρ * (L : ℝ) ^ 2 * (α : ℝ) = 2 * (D * (L : ℝ) ^ 2) := by
      rw [hα_val]; field_simp [hρ.ne']; ring
    have hmax := le_max_left ((Δ * ρ) / ((T : ℝ) + 1)) R
    rw [hterm1, hterm2]; linarith
  · have hα_val : (α : ℝ) = S / 2 := by rw [hα_eq, min_eq_right hcase]; ring
    have hterm1 : Δ / (((T : ℝ) + 1) * (α : ℝ)) = 2 * (D * ρ * (L : ℝ) ^ 2 * S) := by
      rw [hα_val, ← hdiv_S]; field_simp [hT_pos.ne', hS_pos.ne']
    have hterm2 : 4 * D * ρ * (L : ℝ) ^ 2 * (α : ℝ) = 2 * (D * ρ * (L : ℝ) ^ 2 * S) := by
      rw [hα_val]; ring
    have hmax := le_max_right ((Δ * ρ) / ((T : ℝ) + 1)) R
    rw [hterm1, hterm2, hprod_S]; linarith

end ConvergenceRates

end Papers.arxiv_2205_01633
