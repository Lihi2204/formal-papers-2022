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

public import Papers.arxiv_2205_01633.GaussianSmoothingBridge

/-!
# Moreau-Envelope Near-Stationarity and Surrogate-to-Original Transfer Bounds

Moreau-envelope near-stationarity properties, closedness of composite Fréchet subdifferentials and
$\delta$-stationarity attainment, coupling between the original composite Moreau envelope and the
Gaussian-smoothed composite surrogate, deterministic transfer bounds, repaired $L^2$-to-$L^2$ and
$L^1$-to-$L^1$ expectation transfer bounds, and the counterexample refuting the $L^1$-to-$L^2$
expectation transfer claim for Spyridon Pougkakiotis and Dionysios S. Kalogerias, *A Zeroth-order
Proximal Stochastic Gradient Method for Weakly Convex Stochastic Optimization* (`arXiv:2205.01633`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2205.01633»`:

* **Moreau-envelope near-stationarity trio**:
  `norm_proximalMap_compositeObj_sub_eq`, `compositeObj_proximalMap_le`,
  `infDist_zero_innerFrechetSubdiff_proximalMap_le_norm_gradient`,
  `moreauEnvelope_near_stationarity_compositeObj`,
  `IsStochasticWeaklyConvex.moreauEnvelope_near_stationarity_gaussianSmoothed`.
* **Composite subdifferential closedness and $\delta$-stationarity equivalence**:
  `isClosed_innerFrechetSubdiff_compositeObj`,
  `exists_mem_innerFrechetSubdiff_compositeObj_norm_eq_infDist`,
  `exists_mem_innerFrechetSubdiff_compositeObj_norm_le_iff_infDist_le`.
* **Surrogate-to-original Moreau-envelope coupling**:
  `inner_sub_proximalMap_ge_of_mem_innerFrechetSubdiff_gaussianSmoothed`,
  `IsStochasticWeaklyConvex.inner_sub_proximalMap_ge_of_mem_innerFrechetSubdiff`,
  `mul_infDist_ge_of_nonempty_innerFrechetSubdiff_gaussianSmoothed`.
* **Deterministic transfer bounds for $\delta$-stationary points**:
  `norm_gradient_moreauEnvelope_le_of_mem_innerFrechetSubdiff_gaussianSmoothed`,
  `norm_gradient_moreauEnvelope_sq_le_of_mem_innerFrechetSubdiff_gaussianSmoothed`,
  `norm_gradient_moreauEnvelope_le_of_nonempty_innerFrechetSubdiff`,
  `norm_gradient_moreauEnvelope_sq_le_of_nonempty_innerFrechetSubdiff`,
  `norm_gradient_moreauEnvelope_sq_le_of_infDist_le`,
  `IsStochasticWeaklyConvex.abs_sub_and_norm_gradient_moreauEnvelope_sq_le`,
  `IsStochasticWeaklyConvex.abs_sub_and_norm_gradient_moreauEnvelope_sq_le_of_sq_le`.
* **Repaired expectation transfer bounds and source erratum counterexample**:
  `integrable_norm_gradient_moreauEnvelope_sq_of_sq_infDist`,
  `integral_norm_gradient_moreauEnvelope_sq_le_of_sq_infDist_le`,
  `integrable_norm_gradient_moreauEnvelope_of_infDist`,
  `integral_norm_gradient_moreauEnvelope_le_of_infDist_le`,
  `IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_sq_le`,
  `IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_le`,
  `IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_sq_le_of_sq_le`,
  `IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_le_of_sq_le`,
  `exists_surrogate_expectation_L1_counterexample`.

## Source correspondence

Anchored to `arXiv:2205.01633`:
* Section 3.1 Moreau-envelope near-stationarity trio (lines 311–312):
  `norm_proximalMap_compositeObj_sub_eq`, `compositeObj_proximalMap_le`,
  `infDist_zero_innerFrechetSubdiff_proximalMap_le_norm_gradient`,
  `moreauEnvelope_near_stationarity_compositeObj`,
  `IsStochasticWeaklyConvex.moreauEnvelope_near_stationarity_gaussianSmoothed`.
* Section 3.1 $\delta$-stationarity attainment equivalence (line 324):
  `isClosed_innerFrechetSubdiff_compositeObj`,
  `exists_mem_innerFrechetSubdiff_compositeObj_norm_eq_infDist`,
  `exists_mem_innerFrechetSubdiff_compositeObj_norm_le_iff_infDist_le`.
* `\label{lemma: connection of Moreau envelope and surrogate function}` (lines 315–322) and
  Appendix `\label{Appendix: proof of lemma connecting Moreau envelope and surrogate function}`
  (lines 567–602):
  `inner_sub_proximalMap_ge_of_mem_innerFrechetSubdiff_gaussianSmoothed`,
  `IsStochasticWeaklyConvex.inner_sub_proximalMap_ge_of_mem_innerFrechetSubdiff`,
  `mul_infDist_ge_of_nonempty_innerFrechetSubdiff_gaussianSmoothed`.
* `\label{theorem: bound on Moreau envelope gradient of original problem}` (lines 323–345):
  deterministic part in
  `norm_gradient_moreauEnvelope_le_of_mem_innerFrechetSubdiff_gaussianSmoothed`,
  `norm_gradient_moreauEnvelope_sq_le_of_mem_innerFrechetSubdiff_gaussianSmoothed`,
  `norm_gradient_moreauEnvelope_sq_le_of_infDist_le`,
  `IsStochasticWeaklyConvex.abs_sub_and_norm_gradient_moreauEnvelope_sq_le`, and
  `IsStochasticWeaklyConvex.abs_sub_and_norm_gradient_moreauEnvelope_sq_le_of_sq_le`; repaired
  expectation versions in `integral_norm_gradient_moreauEnvelope_sq_le_of_sq_infDist_le`,
  `integral_norm_gradient_moreauEnvelope_le_of_infDist_le`,
  `IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_sq_le`,
  `IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_le`,
  `IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_sq_le_of_sq_le`, and
  `IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_le_of_sq_le`.

## Formalization notes

* **Erratum #4 ($L^1$-to-$L^2$ expectation transfer in
  `\label{theorem: bound on Moreau envelope gradient of original problem}`, lines 326–327 & 344)**:
  The second displayed bound assumes only the first-moment stationarity hypothesis
  $\mathbb{E}[\mathrm{dist}(0, \partial \phi_\mu(X))] \le \delta$ yet concludes the second-moment
  bound $\mathbb{E}[\|\nabla \phi^{1/\bar{\rho}}(X)\|_2^2] \le
  \frac{\bar{\rho}^2}{\bar{\rho} - \rho}(\frac{\delta^2}{\bar{\rho} - \rho} +
  4 \mu L_{f,0} n^{1/2})$. Taking expectations of
  `\label{lemma: connection of Moreau envelope and surrogate function}` yields the cross-moment
  $\mathbb{E}[\|\nabla \phi^{1/\bar{\rho}}(X)\|_2 \cdot \mathrm{dist}(0, \partial \phi_\mu(X))]$,
  which cannot be bounded by $\mathbb{E}[\|\nabla \phi^{1/\bar{\rho}}(X)\|_2] \cdot \delta$ when
  the two factors are positively correlated. On $\mathbb{R}$ with $F \equiv 0$, $C \equiv 1$,
  $L_{f,0} = 1$, $r(x) = \frac{1}{2} x^2$, $\rho = 1$, $\bar{\rho} = 2$, $\mu = 1/100$,
  $\delta = 1$, and $X \in \{0, 100\}$ taking value $100$ with probability $1/100$, every hypothesis
  of `\label{Assumption: final assumption}` and the $L^1$ hypothesis
  $\mathbb{E}[\mathrm{dist}(0, \partial \phi_\mu(X))] = 1 = \delta$ hold, yet
  $\mathbb{E}[\|\nabla \phi^{1/\bar{\rho}}(X)\|_2^2] = 400 / 9 > 104 / 25 =
  \frac{\bar{\rho}^2}{\bar{\rho} - \rho}(\frac{\delta^2}{\bar{\rho} - \rho} +
  4 \mu L_{f,0} n^{1/2})$, as certified in `exists_surrogate_expectation_L1_counterexample`.
  Two sharp repairs hold without additional assumptions: strengthening the input to the $L^2$
  bound $\mathbb{E}[\mathrm{dist}(0, \partial \phi_\mu(X))^2] \le \delta^2$ yields the exact
  quadratic upper bound (`integral_norm_gradient_moreauEnvelope_sq_le_of_sq_infDist_le`), while
  retaining the $L^1$ input $\mathbb{E}[\mathrm{dist}(0, \partial \phi_\mu(X))] \le \delta$ yields
  the sharp $L^1$ conclusion
  $\mathbb{E}[\|\nabla \phi^{1/\bar{\rho}}(X)\|_2] \le \frac{\bar{\rho}}{\bar{\rho} - \rho} \delta
  + \bar{\rho} \sqrt{\frac{2 \mu L_{f,0} n^{1/2}}{\bar{\rho} - \rho}}$
  (`integral_norm_gradient_moreauEnvelope_le_of_infDist_le`).
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric NonsmoothOptimization ProbabilityTheory Real Set
  Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

/-! ### 1. Moreau-Envelope Near-Stationarity Properties -/

section NearStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Proximal displacement identity**: for a lower semicontinuous `ρ`-weakly convex function
`f : E → ℝ`, closed convex proper regularizer `r : E → EReal`, and `0 < γ` with `(γ : ℝ) * ρ < 1`,
the proximal step length `‖prox_{γ (f + r)}(x) - x‖` equals `γ * ‖∇ (moreauEnvelope (f + r) γ) x‖`.
-/
theorem norm_proximalMap_compositeObj_sub_eq
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hγρ : (γ : ℝ) * ρ < 1) (x : E) :
    ‖TauCeti.proximalMap (compositeObj f r) γ x - x‖ =
      (γ : ℝ) * ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  rw [gradient_moreauEnvelope_compositeObj hf hf_lsc hr hγ (by linarith) x,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le), norm_sub_rev,
    ← mul_assoc, mul_inv_cancel₀ hγ'.ne', one_mul]

/-- **Proximal objective descent**: for a lower semicontinuous `ρ`-weakly convex function
`f : E → ℝ`, closed convex proper regularizer `r : E → EReal`, and `0 < γ` with `(γ : ℝ) * ρ < 1`,
the composite objective never increases at the proximal point `prox_{γ (f + r)}(x)`. -/
theorem compositeObj_proximalMap_le
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hγρ : (γ : ℝ) * ρ < 1) (x : E) :
    compositeObj f r (TauCeti.proximalMap (compositeObj f r) γ x) ≤ compositeObj f r x := by
  rcases eq_or_ne (r x) ⊤ with hrx | hrx
  · rw [compositeObj_eq_top_iff.2 hrx]; exact le_top
  · have hργ : 0 < 1 - ρ * (γ : ℝ) := by linarith
    have hp_top := apply_proximalMap_compositeObj_ne_top hf hf_lsc hr hγ hργ x
    have hme := moreauEnvelope_compositeObj_eq_add_div hf hf_lsc hr hγ hργ x
    have hle := moreauEnvelope_compositeObj_add_le_self hf hf_lsc hr hγ hργ hrx
    have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
    rw [← coe_add_toReal_eq_compositeObj (hr.ne_bot _) hp_top,
      ← coe_add_toReal_eq_compositeObj (hr.ne_bot x) hrx, EReal.coe_le_coe_iff]
    have h1 : 0 ≤ ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ ^ 2 / (2 * (γ : ℝ)) := by
      positivity
    have h2 : 0 ≤ ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) *
        ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ ^ 2 := by positivity
    linarith

/-- **Subdifferential stationarity at the proximal point**: for a lower semicontinuous `ρ`-weakly
convex function `f : E → ℝ`, closed convex proper regularizer `r : E → EReal`, and `0 < γ` with
`(γ : ℝ) * ρ < 1`, the distance from `0` to the Fréchet subdifferential of `compositeObj f r` at
`prox_{γ (f + r)}(x)` is bounded by `‖∇ (moreauEnvelope (compositeObj f r) γ) x‖`. -/
theorem infDist_zero_innerFrechetSubdiff_proximalMap_le_norm_gradient
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hγρ : (γ : ℝ) * ρ < 1) (x : E) :
    Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r)
          (TauCeti.proximalMap (compositeObj f r) γ x)) ≤
      ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ := by
  have hmem := smul_sub_proximalMap_mem_innerFrechetSubdiff_compositeObj hf hf_lsc hr hγ
    (by linarith) x
  rw [← gradient_moreauEnvelope_compositeObj hf hf_lsc hr hγ (by linarith) x] at hmem
  simpa only [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : E)) hmem

/-- **Moreau-envelope near-stationarity trio for weakly convex composites**: for any lower
semicontinuous `ρ`-weakly convex function `f : E → ℝ`, closed convex proper regularizer
`r : E → EReal`, `0 < γ` with `(γ : ℝ) * ρ < 1`, and `x : E`, the proximal point
`xhat = prox_{γ (f + r)}(x)` satisfies the displacement identity, objective descent, and
subdifferential distance bound simultaneously. -/
theorem moreauEnvelope_near_stationarity_compositeObj
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal} {γ : ℝ≥0}
    (hf : IsWeaklyConvex ρ f) (hf_lsc : LowerSemicontinuous f) (hr : IsClosedConvexProper r)
    (hγ : 0 < γ) (hγρ : (γ : ℝ) * ρ < 1) (x : E) :
    let xhat := TauCeti.proximalMap (compositeObj f r) γ x
    ‖xhat - x‖ = (γ : ℝ) * ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ∧
      compositeObj f r xhat ≤ compositeObj f r x ∧
      Metric.infDist (0 : E) (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) xhat) ≤
        ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ :=
  ⟨norm_proximalMap_compositeObj_sub_eq hf hf_lsc hr hγ hγρ x,
    compositeObj_proximalMap_le hf hf_lsc hr hγ hγρ x,
    infDist_zero_innerFrechetSubdiff_proximalMap_le_norm_gradient hf hf_lsc hr hγ hγρ x⟩

end NearStationarity

section NearStationaritySurrogate

variable {E Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- **Moreau-envelope near-stationarity trio for the Gaussian-smoothed stochastic surrogate**:
under `IsStochasticWeaklyConvex P F ξ ρ C` on a probability space `P`, `IsClosedConvexProper r`,
any smoothing parameter `μ : ℝ`, and `0 < γ` with `(γ : ℝ) * ρ < 1`, the proximal point
`xhat = prox_{γ (f_μ + r)}(x)` of the smoothed composite objective satisfies the displacement
identity, objective descent, and subdifferential distance bound simultaneously. -/
theorem IsStochasticWeaklyConvex.moreauEnvelope_near_stationarity_gaussianSmoothed
    {P : Measure Ω} [IsProbabilityMeasure P] {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ : ℝ} {C : Ξ → ℝ}
    (h : IsStochasticWeaklyConvex P F ξ ρ C) {r : E → EReal} (hr : IsClosedConvexProper r)
    (μ : ℝ) {γ : ℝ≥0} (hγ : 0 < γ) (hγρ : (γ : ℝ) * ρ < 1) (x : E) :
    let fμ := gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)
    let xhat := TauCeti.proximalMap (compositeObj fμ r) γ x
    ‖xhat - x‖ = (γ : ℝ) * ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) x‖ ∧
      compositeObj fμ r xhat ≤ compositeObj fμ r x ∧
      Metric.infDist (0 : E) (VariationalAnalysis.innerFrechetSubdiff (compositeObj fμ r) xhat) ≤
        ‖∇ (TauCeti.moreauEnvelope (compositeObj fμ r) γ) x‖ := by
  have hf_lip := h.lipschitzWith_rmsLipModulus
  exact moreauEnvelope_near_stationarity_compositeObj
    (h.isWeaklyConvex_gaussianSmoothedFun hf_lip μ)
    (lipschitzWith_gaussianSmoothedFun hf_lip μ).continuous.lowerSemicontinuous hr hγ hγρ x

end NearStationaritySurrogate

/-! ### 2. Composite Subdifferential Closedness and $\delta$-Stationarity Equivalence -/

section SubdiffClosedness

/-- For any `ρ`-weakly convex function `f : E → ℝ` and closed convex proper regularizer
`r : E → EReal` on a real inner product space `E`, the Fréchet subdifferential
`VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x` is a closed subset of `E`. -/
theorem isClosed_innerFrechetSubdiff_compositeObj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) (x : E) :
    IsClosed (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x) := by
  rcases eq_or_ne (r x) ⊤ with hrx | hrx
  · rw [innerFrechetSubdiff_eq_empty_of_eq_top_or_eq_bot (.inl (compositeObj_eq_top_iff.2 hrx))]
    exact isClosed_empty
  · have heq : VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x =
        ⋂ y : E, {v : E |
          compositeObj f r x + ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
            compositeObj f r y} := by
      ext v
      simp only [mem_iInter, mem_ofPred_eq,
        mem_innerFrechetSubdiff_compositeObj_iff_quadratic_support hf hr, hrx, ne_eq,
        not_false_eq_true, true_and]
    rw [heq]
    refine isClosed_iInter fun y ↦ ?_
    rcases eq_or_ne (r y) ⊤ with hry | hry
    · have huniv : {v : E | compositeObj f r x +
          ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ compositeObj f r y} = Set.univ := by
        ext v; simp [hry]
      rw [huniv]; exact isClosed_univ
    · have hhalf : {v : E | compositeObj f r x +
          ((⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ compositeObj f r y} =
          {v : E | ⟪v, y - x⟫ ≤
            (f y + (r y).toReal) - (f x + (r x).toReal) + (ρ / 2) * ‖y - x‖ ^ 2} := by
        ext v; simp only [mem_ofPred_eq]
        rw [← coe_add_toReal_eq_compositeObj (hr.ne_bot x) hrx,
          ← coe_add_toReal_eq_compositeObj (hr.ne_bot y) hry, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hhalf]; exact isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- **Minimum-norm subgradient attainment**: on a real Hilbert space `E`, whenever the Fréchet
subdifferential `VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x` is nonempty for
`ρ`-weakly convex `f` and closed convex proper `r`, it contains an element `v` attaining
`‖v‖ = Metric.infDist (0 : E) (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x)`. -/
theorem exists_mem_innerFrechetSubdiff_compositeObj_norm_eq_infDist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) {x : E}
    (hne : (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x).Nonempty) :
    ∃ v ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x,
      ‖v‖ = Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x) := by
  set S : Set E := VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x
  have hcl : IsClosed S := isClosed_innerFrechetSubdiff_compositeObj hf hr x
  have hcvx : Convex ℝ S := VariationalAnalysis.convex_innerFrechetSubdiff (compositeObj f r) x
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcvx 0
  refine ⟨v, hv, ?_⟩
  rw [Metric.infDist_eq_iInf]
  simpa only [zero_sub, norm_neg, dist_zero_left] using hmin

/-- **$\delta$-stationarity attainment equivalence**: on a real Hilbert space `E` (in particular
any finite-dimensional real inner product space), for `ρ`-weakly convex `f : E → ℝ`, closed convex
proper `r : E → EReal`, `x : E`, and `δ : ℝ`, there exists a Fréchet subgradient `v ∈ ∂(f + r)(x)`
with `‖v‖ ≤ δ` if and only if `∂(f + r)(x)` is nonempty and its distance to `0` is at most `δ`. -/
theorem exists_mem_innerFrechetSubdiff_compositeObj_norm_le_iff_infDist_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ : ℝ} {f : E → ℝ} {r : E → EReal}
    (hf : IsWeaklyConvex ρ f) (hr : IsClosedConvexProper r) (x : E) (δ : ℝ) :
    (∃ v ∈ VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x, ‖v‖ ≤ δ) ↔
      (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x).Nonempty ∧
        Metric.infDist (0 : E)
          (VariationalAnalysis.innerFrechetSubdiff (compositeObj f r) x) ≤ δ := by
  refine ⟨fun ⟨v, hv, hle⟩ ↦ ⟨⟨v, hv⟩, ?_⟩, fun ⟨hne, hle⟩ ↦ ?_⟩
  · exact (Metric.infDist_le_dist_of_mem (x := (0 : E)) hv).trans
      (by simpa only [dist_zero_left] using hle)
  · obtain ⟨v, hv, hnorm⟩ :=
      exists_mem_innerFrechetSubdiff_compositeObj_norm_eq_infDist hf hr hne
    exact ⟨v, hv, hnorm.le.trans hle⟩

end SubdiffClosedness

/-! ### 3. Coupling the Original Moreau Envelope and the Gaussian-Smoothed Surrogate -/

section SurrogateCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma one_sub_mul_inv_pos {ρ barρ : ℝ} (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) :
    0 < 1 - ρ * barρ⁻¹ := by
  rw [show 1 - ρ * barρ⁻¹ = (barρ - ρ) / barρ by field_simp [hbarρ.ne']]
  exact div_pos (sub_pos.2 hρ_lt) hbarρ

/-- **Surrogate-to-original Moreau-envelope coupling**: on a finite-dimensional Borel real inner
product space `E`, for `ρ`-weakly convex `L`-Lipschitz `f : E → ℝ`, closed convex proper
`r : E → EReal`, `ρ < barρ` with `0 < barρ`, `0 ≤ μ`, `x : E`, and any Fréchet subgradient `vμ`
of the Gaussian-smoothed composite surrogate at `x`, letting `γ = barρ⁻¹` and
`xtilde = prox_{γ (f + r)}(x)`,
`((barρ - ρ) / barρ ^ 2) * ‖∇ φ^{1/barρ}(x)‖ ^ 2 - 2 * μ * L * √(finrank ℝ E) ≤ ⟪x - xtilde, vμ⟫`.
-/
theorem inner_sub_proximalMap_ge_of_mem_innerFrechetSubdiff_gaussianSmoothed
    {ρ barρ μ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ) {x vμ : E}
    (hv : vμ ∈ VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) x) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ((barρ - ρ) / barρ ^ 2) * ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ^ 2 -
        2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E) ≤
      ⟪x - TauCeti.proximalMap (compositeObj f r) γ x, vμ⟫ := by
  dsimp only
  set γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
  set xtilde : E := TauCeti.proximalMap (compositeObj f r) γ x
  have hγ : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ)
  have hγ_coe : (γ : ℝ) = barρ⁻¹ := rfl
  have hργ : 0 < 1 - ρ * (γ : ℝ) := one_sub_mul_inv_pos hρ_lt hbarρ
  have hf_lsc : LowerSemicontinuous f := hf_lip.continuous.lowerSemicontinuous
  have hfμ_wc : IsWeaklyConvex ρ (gaussianSmoothedFun μ f) := hf_wc.gaussianSmoothedFun hf_lip μ
  have hx_top : r x ≠ ⊤ :=
    ((mem_innerFrechetSubdiff_compositeObj_iff_quadratic_support hfμ_wc hr).1 hv).1
  have hxt_top : r xtilde ≠ ⊤ :=
    apply_proximalMap_compositeObj_ne_top hf_wc hf_lsc hr hγ hργ x
  have hsub := toReal_compositeObj_add_le_of_mem_innerLimitingSubdiff hfμ_wc hr
    (VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ hv) hxt_top
  have happrox_x := abs_gaussianSmoothedFun_sub_le_of_nonneg hf_lip hμ x
  have happrox_xt := abs_gaussianSmoothedFun_sub_le_of_nonneg hf_lip hμ xtilde
  have hme_eq := moreauEnvelope_compositeObj_eq_add_div hf_wc hf_lsc hr hγ hργ x
  have hme_le := moreauEnvelope_compositeObj_add_le_self hf_wc hf_lsc hr hγ hργ hx_top
  have hgrad := gradient_moreauEnvelope_compositeObj hf_wc hf_lsc hr hγ hργ x
  have hgrad_norm : ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ = barρ * ‖x - xtilde‖ := by
    rw [hgrad, hγ_coe, inv_inv, norm_smul, Real.norm_of_nonneg hbarρ.le]
  have hcoef1 : ‖x - xtilde‖ ^ 2 / (2 * (γ : ℝ)) = (barρ / 2) * ‖x - xtilde‖ ^ 2 := by
    rw [hγ_coe]; field_simp [hbarρ.ne']
  have hcoef2 : ((1 - ρ * (γ : ℝ)) / (2 * (γ : ℝ))) * ‖x - xtilde‖ ^ 2 =
      ((barρ - ρ) / 2) * ‖x - xtilde‖ ^ 2 := by
    rw [hγ_coe]; field_simp [hbarρ.ne']
  have hgrad_sq : ((barρ - ρ) / barρ ^ 2) *
      ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ^ 2 = (barρ - ρ) * ‖x - xtilde‖ ^ 2 := by
    rw [hgrad_norm, mul_pow]; field_simp [hbarρ.ne']
  have hinner : ⟪vμ, xtilde - x⟫ = -⟪x - xtilde, vμ⟫ := by
    rw [show xtilde - x = -(x - xtilde) by abel, inner_neg_right, real_inner_comm]
  rw [norm_sub_rev xtilde x, hinner] at hsub
  rw [hcoef1] at hme_eq; rw [hcoef2] at hme_le; rw [hgrad_sq]
  linarith [(abs_le.1 happrox_x).1, (abs_le.1 happrox_xt).2]

/-- **Stochastic weakly convex specialization of the surrogate-to-original Moreau-envelope
coupling**: on a finite-dimensional Borel real inner product space `E`, under
`IsStochasticWeaklyConvex P F ξ ρ C`, `LipschitzWith L (Optimization.expectedObjective P F ξ)`,
`IsClosedConvexProper r`, `ρ < barρ`, and `0 ≤ μ`, any Fréchet subgradient `vμ` of the
Gaussian-smoothed composite surrogate at `x` satisfies the coupling inequality with `γ = barρ⁻¹`.
-/
theorem IsStochasticWeaklyConvex.inner_sub_proximalMap_ge_of_mem_innerFrechetSubdiff
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ barρ μ : ℝ} {C : Ξ → ℝ} {L : ℝ≥0}
    (h : IsStochasticWeaklyConvex P F ξ ρ C)
    (hf_lip : LipschitzWith L (Optimization.expectedObjective P F ξ))
    {r : E → EReal} (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hμ : 0 ≤ μ) {x vμ : E}
    (hv : vμ ∈ VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r) x) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 (lt_of_le_of_lt h.rho_nonneg hρ_lt).le⟩
    ((barρ - ρ) / barρ ^ 2) *
          ‖∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F ξ) r) γ)
            x‖ ^ 2 -
        2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E) ≤
      ⟪x - TauCeti.proximalMap (compositeObj (Optimization.expectedObjective P F ξ) r) γ x,
        vμ⟫ :=
  inner_sub_proximalMap_ge_of_mem_innerFrechetSubdiff_gaussianSmoothed
    h.isWeaklyConvex_expectedObj hf_lip hr hρ_lt (lt_of_le_of_lt h.rho_nonneg hρ_lt) hμ hv

/-- **Distance-to-subdifferential form of the surrogate-to-original coupling**: on a
finite-dimensional Borel real inner product space `E`, whenever the Fréchet subdifferential of
the Gaussian-smoothed composite surrogate at `x` is nonempty, the coupling inequality holds with
upper bound `barρ⁻¹ * ‖∇ φ^{1/barρ}(x)‖ * Metric.infDist 0 (∂φ_μ(x))`. -/
theorem mul_infDist_ge_of_nonempty_innerFrechetSubdiff_gaussianSmoothed
    {ρ barρ μ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ) {x : E}
    (hne : (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) x).Nonempty) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ((barρ - ρ) / barρ ^ 2) * ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ^ 2 -
        2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E) ≤
      barρ⁻¹ * ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ *
        Metric.infDist (0 : E)
          (VariationalAnalysis.innerFrechetSubdiff
            (compositeObj (gaussianSmoothedFun μ f) r) x) := by
  dsimp only
  set γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ)
  have hγρ : (γ : ℝ) * ρ < 1 := by
    change barρ⁻¹ * ρ < 1; linarith [one_sub_mul_inv_pos hρ_lt hbarρ]
  obtain ⟨vμ, hvμ, hv_norm⟩ := exists_mem_innerFrechetSubdiff_compositeObj_norm_eq_infDist
    (hf_wc.gaussianSmoothedFun hf_lip μ) hr hne
  have hcoup := inner_sub_proximalMap_ge_of_mem_innerFrechetSubdiff_gaussianSmoothed
    hf_wc hf_lip hr hρ_lt hbarρ hμ hvμ
  have hcs : ⟪x - TauCeti.proximalMap (compositeObj f r) γ x, vμ⟫ ≤
      ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ * ‖vμ‖ := real_inner_le_norm _ _
  have hstep : ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ =
      barρ⁻¹ * ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ := by
    rw [norm_sub_rev]
    exact norm_proximalMap_compositeObj_sub_eq hf_wc hf_lip.continuous.lowerSemicontinuous
      hr hγ hγρ x
  rw [hstep, hv_norm] at hcs
  exact hcoup.trans hcs

end SurrogateCoupling

/-! ### 4. Deterministic Transfer Bounds for $\delta$-Stationary Points -/

section DeterministicTransfer

private lemma le_add_sqrt_of_sq_le_mul_add {u B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hquad : u ^ 2 ≤ B * u + C) :
    u ≤ B + Real.sqrt C := by
  by_contra hgt
  push Not at hgt
  have hsqrt_nn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hsq : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC
  have hu_pos : 0 < u + Real.sqrt C := by linarith
  have hprod : 0 < (u - (B + Real.sqrt C)) * (u + Real.sqrt C) :=
    mul_pos (sub_pos.2 hgt) hu_pos
  have hid : u ^ 2 - B * u - C =
      (u - (B + Real.sqrt C)) * (u + Real.sqrt C) + B * Real.sqrt C := by
    nlinarith [hsq]
  nlinarith [mul_nonneg hB hsqrt_nn]

private lemma sq_le_sq_add_two_mul_of_sq_le_mul_add {u B C : ℝ}
    (hquad : u ^ 2 ≤ B * u + C) :
    u ^ 2 ≤ B ^ 2 + 2 * C := by
  nlinarith [sq_nonneg (B - u)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma quad_ineq_of_mem_innerFrechetSubdiff_gaussianSmoothed
    {ρ barρ μ δ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ) {x vμ : E}
    (hv : vμ ∈ VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) x)
    (hδ : ‖vμ‖ ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ^ 2 ≤
      ((δ * barρ) / (barρ - ρ)) * ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ +
        (2 * barρ ^ 2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ) := by
  dsimp only
  set γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
  set u : ℝ := ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖
  have hγ : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ)
  have hγρ : (γ : ℝ) * ρ < 1 := by
    change barρ⁻¹ * ρ < 1; linarith [one_sub_mul_inv_pos hρ_lt hbarρ]
  have hgap : 0 < barρ - ρ := sub_pos.2 hρ_lt
  have hcoup := inner_sub_proximalMap_ge_of_mem_innerFrechetSubdiff_gaussianSmoothed
    hf_wc hf_lip hr hρ_lt hbarρ hμ hv
  have hstep : ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ = barρ⁻¹ * u := by
    rw [norm_sub_rev]
    exact norm_proximalMap_compositeObj_sub_eq hf_wc hf_lip.continuous.lowerSemicontinuous
      hr hγ hγρ x
  have hcs : ⟪x - TauCeti.proximalMap (compositeObj f r) γ x, vμ⟫ ≤ barρ⁻¹ * u * δ := by
    calc ⟪x - TauCeti.proximalMap (compositeObj f r) γ x, vμ⟫
        ≤ ‖x - TauCeti.proximalMap (compositeObj f r) γ x‖ * ‖vμ‖ := real_inner_le_norm _ _
      _ = (barρ⁻¹ * u) * ‖vμ‖ := by rw [hstep]
      _ ≤ (barρ⁻¹ * u) * δ :=
          mul_le_mul_of_nonneg_left hδ (mul_nonneg (inv_nonneg.2 hbarρ.le) (norm_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left (hcoup.trans hcs) (div_pos (sq_pos_of_pos hbarρ) hgap).le
  have hlhs : (barρ ^ 2 / (barρ - ρ)) *
      (((barρ - ρ) / barρ ^ 2) * u ^ 2 - 2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) =
      u ^ 2 - (2 * barρ ^ 2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ) := by
    field_simp [hbarρ.ne', hgap.ne']
  have hrhs : (barρ ^ 2 / (barρ - ρ)) * (barρ⁻¹ * u * δ) = ((δ * barρ) / (barρ - ρ)) * u := by
    field_simp [hbarρ.ne', hgap.ne']
  rw [hlhs, hrhs] at hmul; linarith

/-- **Sharp linear Moreau-envelope gradient transfer bound** at a deterministic `δ`-stationary
point of the Gaussian-smoothed composite surrogate. -/
theorem norm_gradient_moreauEnvelope_le_of_mem_innerFrechetSubdiff_gaussianSmoothed
    {ρ barρ μ δ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ) {x vμ : E}
    (hv : vμ ∈ VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) x)
    (hδ : ‖vμ‖ ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ≤
      (δ * barρ) / (barρ - ρ) +
        barρ * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) := by
  dsimp only
  have hδ_nn : 0 ≤ δ := (norm_nonneg vμ).trans hδ
  have hgap : 0 < barρ - ρ := sub_pos.2 hρ_lt
  have hquad := quad_ineq_of_mem_innerFrechetSubdiff_gaussianSmoothed
    hf_wc hf_lip hr hρ_lt hbarρ hμ hv hδ
  have hroot := le_add_sqrt_of_sq_le_mul_add (by positivity) (by positivity) hquad
  have hsqrt_eq : Real.sqrt ((2 * barρ ^ 2 * μ * (L : ℝ) *
      Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) =
      barρ * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) := by
    rw [show (2 * barρ ^ 2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ) =
        barρ ^ 2 * ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) by ring,
      Real.sqrt_mul (sq_nonneg barρ), Real.sqrt_sq hbarρ.le]
  rwa [hsqrt_eq] at hroot

/-- **Quadratic Moreau-envelope gradient transfer bound** at a deterministic `δ`-stationary point
of the Gaussian-smoothed composite surrogate. -/
theorem norm_gradient_moreauEnvelope_sq_le_of_mem_innerFrechetSubdiff_gaussianSmoothed
    {ρ barρ μ δ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ) {x vμ : E}
    (hv : vμ ∈ VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) x)
    (hδ : ‖vμ‖ ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ^ 2 ≤
      (barρ ^ 2 / (barρ - ρ)) *
        (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) := by
  dsimp only
  have hgap : 0 < barρ - ρ := sub_pos.2 hρ_lt
  have hquad := quad_ineq_of_mem_innerFrechetSubdiff_gaussianSmoothed
    hf_wc hf_lip hr hρ_lt hbarρ hμ hv hδ
  have hsq := sq_le_sq_add_two_mul_of_sq_le_mul_add hquad
  have halg : ((δ * barρ) / (barρ - ρ)) ^ 2 +
      2 * ((2 * barρ ^ 2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) =
      (barρ ^ 2 / (barρ - ρ)) *
        (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) := by
    field_simp [hgap.ne']
    ring
  rwa [halg] at hsq

/-- **Pointwise linear Moreau-envelope transfer bound in terms of `infDist`**: whenever the Fréchet
subdifferential of the Gaussian-smoothed composite surrogate at `x` is nonempty,
`‖∇ φ^{1/barρ}(x)‖` is linearly controlled by `Metric.infDist 0 (∂φ_μ(x))` plus the smoothing error
term. -/
theorem norm_gradient_moreauEnvelope_le_of_nonempty_innerFrechetSubdiff
    {ρ barρ μ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ) {x : E}
    (hne : (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) x).Nonempty) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ≤
      (barρ / (barρ - ρ)) *
          Metric.infDist (0 : E)
            (VariationalAnalysis.innerFrechetSubdiff
              (compositeObj (gaussianSmoothedFun μ f) r) x) +
        barρ * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) := by
  dsimp only
  have hfμ_wc : IsWeaklyConvex ρ (gaussianSmoothedFun μ f) := hf_wc.gaussianSmoothedFun hf_lip μ
  obtain ⟨vμ, hvμ, hv_norm⟩ :=
    exists_mem_innerFrechetSubdiff_compositeObj_norm_eq_infDist hfμ_wc hr hne
  have hlin := norm_gradient_moreauEnvelope_le_of_mem_innerFrechetSubdiff_gaussianSmoothed
    hf_wc hf_lip hr hρ_lt hbarρ hμ hvμ hv_norm.le
  linarith [show (Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ f) r) x) * barρ) / (barρ - ρ) =
      (barρ / (barρ - ρ)) * Metric.infDist (0 : E)
        (VariationalAnalysis.innerFrechetSubdiff
          (compositeObj (gaussianSmoothedFun μ f) r) x) by ring]

/-- **Pointwise quadratic Moreau-envelope transfer bound in terms of `infDist`**: whenever the
Fréchet subdifferential of the Gaussian-smoothed composite surrogate at `x` is nonempty,
`‖∇ φ^{1/barρ}(x)‖ ^ 2` is controlled by `Metric.infDist 0 (∂φ_μ(x)) ^ 2` plus the smoothing
error term. -/
theorem norm_gradient_moreauEnvelope_sq_le_of_nonempty_innerFrechetSubdiff
    {ρ barρ μ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ) {x : E}
    (hne : (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) x).Nonempty) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ^ 2 ≤
      (barρ ^ 2 / (barρ - ρ)) *
        (Metric.infDist (0 : E)
              (VariationalAnalysis.innerFrechetSubdiff
                (compositeObj (gaussianSmoothedFun μ f) r) x) ^ 2 / (barρ - ρ) +
          4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) := by
  dsimp only
  have hfμ_wc : IsWeaklyConvex ρ (gaussianSmoothedFun μ f) := hf_wc.gaussianSmoothedFun hf_lip μ
  obtain ⟨vμ, hvμ, hv_norm⟩ :=
    exists_mem_innerFrechetSubdiff_compositeObj_norm_eq_infDist hfμ_wc hr hne
  exact norm_gradient_moreauEnvelope_sq_le_of_mem_innerFrechetSubdiff_gaussianSmoothed
    hf_wc hf_lip hr hρ_lt hbarρ hμ hvμ hv_norm.le

/-- **Distance-form quadratic Moreau-envelope transfer bound**: if `∂φ_μ(x)` is nonempty with
`Metric.infDist 0 (∂φ_μ(x)) ≤ δ`, then `‖∇ φ^{1/barρ}(x)‖ ^ 2` satisfies the surrogate transfer
bound. -/
theorem norm_gradient_moreauEnvelope_sq_le_of_infDist_le
    {ρ barρ μ δ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ) {x : E}
    (hne : (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) x).Nonempty)
    (hinf : Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ f) r) x) ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖ ^ 2 ≤
      (barρ ^ 2 / (barρ - ρ)) *
        (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) := by
  have hfμ_wc : IsWeaklyConvex ρ (gaussianSmoothedFun μ f) := hf_wc.gaussianSmoothedFun hf_lip μ
  obtain ⟨vμ, hvμ, hle⟩ :=
    (exists_mem_innerFrechetSubdiff_compositeObj_norm_le_iff_infDist_le hfμ_wc hr x δ).2
      ⟨hne, hinf⟩
  exact norm_gradient_moreauEnvelope_sq_le_of_mem_innerFrechetSubdiff_gaussianSmoothed
    hf_wc hf_lip hr hρ_lt hbarρ hμ hvμ hle

/-- **Deterministic surrogate-to-original transfer for stochastic weakly convex objectives**: at
any `δ`-stationary point `x` of the Gaussian-smoothed composite surrogate (witnessed by
`vμ ∈ ∂φ_μ(x)` with `‖vμ‖ ≤ δ`), `r x` is finite, the composite objective error is bounded by
`μ * L * √(finrank ℝ E)`, and `‖∇ φ^{1/barρ}(x)‖ ^ 2` satisfies the surrogate transfer bound. -/
theorem IsStochasticWeaklyConvex.abs_sub_and_norm_gradient_moreauEnvelope_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ barρ μ δ : ℝ} {C : Ξ → ℝ} {L : ℝ≥0}
    (h : IsStochasticWeaklyConvex P F ξ ρ C)
    (hf_lip : LipschitzWith L (Optimization.expectedObjective P F ξ))
    {r : E → EReal} (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hμ : 0 ≤ μ) {x vμ : E}
    (hv : vμ ∈ VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r) x)
    (hδ : ‖vμ‖ ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 (lt_of_le_of_lt h.rho_nonneg hρ_lt).le⟩
    (r x ≠ ⊥ ∧ r x ≠ ⊤ ∧
      |(compositeObj (Optimization.expectedObjective P F ξ) r x).toReal -
          (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ))
            r x).toReal| ≤
        μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) ∧
    ‖∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F ξ) r) γ)
        x‖ ^ 2 ≤
      (barρ ^ 2 / (barρ - ρ)) *
        (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) := by
  dsimp only
  have hbarρ : 0 < barρ := lt_of_le_of_lt h.rho_nonneg hρ_lt
  have hfμ_wc := h.isWeaklyConvex_gaussianSmoothedFun hf_lip μ
  have hx_bot : r x ≠ ⊥ := hr.ne_bot x
  have hx_top : r x ≠ ⊤ :=
    ((mem_innerFrechetSubdiff_compositeObj_iff_quadratic_support hfμ_wc hr).1 hv).1
  refine ⟨⟨hx_bot, hx_top, ?_⟩,
    norm_gradient_moreauEnvelope_sq_le_of_mem_innerFrechetSubdiff_gaussianSmoothed
      h.isWeaklyConvex_expectedObj hf_lip hr hρ_lt hbarρ hμ hv hδ⟩
  rw [abs_sub_comm]
  exact abs_toReal_compositeObj_gaussianSmoothedFun_sub_le hf_lip hμ hx_bot hx_top

/-- **Deterministic surrogate-to-original transfer under second-moment Lipschitz control**: on a
probability space `P`, if `∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2` (Assumption `(C3)`), then at any
`δ`-stationary point `x` of the Gaussian-smoothed composite surrogate (witnessed by
`vμ ∈ ∂φ_μ(x)` with `‖vμ‖ ≤ δ`), `r x` is finite, the composite objective error is bounded by
`μ * L * √(finrank ℝ E)`, and `‖∇ φ^{1/barρ}(x)‖ ^ 2` satisfies the surrogate transfer bound. -/
theorem IsStochasticWeaklyConvex.abs_sub_and_norm_gradient_moreauEnvelope_sq_le_of_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ barρ μ δ : ℝ} {C : Ξ → ℝ} {L : ℝ≥0}
    (h : IsStochasticWeaklyConvex P F ξ ρ C)
    (hL : ∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2)
    {r : E → EReal} (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hμ : 0 ≤ μ) {x vμ : E}
    (hv : vμ ∈ VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r) x)
    (hδ : ‖vμ‖ ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 (lt_of_le_of_lt h.rho_nonneg hρ_lt).le⟩
    (r x ≠ ⊥ ∧ r x ≠ ⊤ ∧
      |(compositeObj (Optimization.expectedObjective P F ξ) r x).toReal -
          (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ))
            r x).toReal| ≤
        μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) ∧
    ‖∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F ξ) r) γ)
        x‖ ^ 2 ≤
      (barρ ^ 2 / (barρ - ρ)) *
        (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) :=
  h.abs_sub_and_norm_gradient_moreauEnvelope_sq_le
    (lipschitzWith_expectedObj_of_sq_le h hL) hr hρ_lt hμ hv hδ

end DeterministicTransfer

/-! ### 5. Repaired Expectation Transfer Bounds and Erratum #4 Counterexample -/

section ExpectationTransfer

variable {E Ω' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω']

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_norm_gradient_moreauEnvelope
    {ρ barρ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    Continuous (fun x : E ↦ ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) x‖) := by
  dsimp only
  set γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 (inv_pos.2 hbarρ)
  exact (lipschitzWith_gradient_moreauEnvelope_compositeObj hf_wc
    hf_lip.continuous.lowerSemicontinuous hr hγ
    (one_sub_mul_inv_pos hρ_lt hbarρ)).continuous.norm

/-- **Automatic $L^2$ integrability of the original Moreau-envelope gradient**: on a probability
space `P` into a finite-dimensional Borel real inner product space `E`, if `X : Ω' → E` is a.e.
strongly measurable, `∂φ_μ(X ω)` is a.e. nonempty, and `ω ↦ Metric.infDist 0 (∂φ_μ(X ω)) ^ 2` is
`P`-integrable, then `ω ↦ ‖∇ φ^{1/barρ}(X ω)‖ ^ 2` is automatically `P`-integrable. -/
theorem integrable_norm_gradient_moreauEnvelope_sq_of_sq_infDist
    {P : Measure Ω'} [IsProbabilityMeasure P] {X : Ω' → E}
    {ρ barρ μ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ)
    (hX : AEStronglyMeasurable X P)
    (hne : ∀ᵐ ω ∂P, (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) (X ω)).Nonempty)
    (hint : Integrable (fun ω ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ f) r) (X ω)) ^ 2) P) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    Integrable (fun ω ↦ ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) (X ω)‖ ^ 2) P := by
  dsimp only
  have hcont := (continuous_norm_gradient_moreauEnvelope hf_wc hf_lip hr hρ_lt hbarρ).pow 2
  have hdom := ((hint.div_const (barρ - ρ)).add
    (integrable_const (4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)))).const_mul
    (barρ ^ 2 / (barρ - ρ))
  refine hdom.mono' (hcont.comp_aestronglyMeasurable hX) ?_
  filter_upwards [hne] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_gradient_moreauEnvelope_sq_le_of_nonempty_innerFrechetSubdiff
    hf_wc hf_lip hr hρ_lt hbarρ hμ hω

/-- **Repaired $L^2$-to-$L^2$ expectation transfer bound**: on a probability space `P` into a
finite-dimensional Borel real inner product space `E`, if `X : Ω' → E` is a.e. strongly
measurable, `∂φ_μ(X ω)` is a.e. nonempty, and `ω ↦ Metric.infDist 0 (∂φ_μ(X ω)) ^ 2` is
`P`-integrable with integral at most `δ ^ 2`, then
`∫ ω, ‖∇ φ^{1/barρ}(X ω)‖ ^ 2 ∂P ≤ (barρ ^ 2 / (barρ - ρ)) * (δ ^ 2 / (barρ - ρ) +
4 * μ * L * √(finrank ℝ E))`. -/
theorem integral_norm_gradient_moreauEnvelope_sq_le_of_sq_infDist_le
    {P : Measure Ω'} [IsProbabilityMeasure P] {X : Ω' → E}
    {ρ barρ μ δ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ)
    (hX : AEStronglyMeasurable X P)
    (hne : ∀ᵐ ω ∂P, (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) (X ω)).Nonempty)
    (hint : Integrable (fun ω ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ f) r) (X ω)) ^ 2) P)
    (hδ : ∫ ω, Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ f) r) (X ω)) ^ 2 ∂P ≤ δ ^ 2) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ∫ ω, ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) (X ω)‖ ^ 2 ∂P ≤
      (barρ ^ 2 / (barρ - ρ)) *
        (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) := by
  dsimp only
  set γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
  have hgap : 0 < barρ - ρ := sub_pos.2 hρ_lt
  have hint_lhs := integrable_norm_gradient_moreauEnvelope_sq_of_sq_infDist
    hf_wc hf_lip hr hρ_lt hbarρ hμ hX hne hint
  have hint_rhs := ((hint.div_const (barρ - ρ)).fun_add
    (integrable_const (4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)))).const_mul
    (barρ ^ 2 / (barρ - ρ))
  have hmono := integral_mono_ae hint_lhs hint_rhs (by
    filter_upwards [hne] with ω hω
    exact norm_gradient_moreauEnvelope_sq_le_of_nonempty_innerFrechetSubdiff
      hf_wc hf_lip hr hρ_lt hbarρ hμ hω)
  rw [integral_const_mul, integral_add (hint.div_const (barρ - ρ)) (integrable_const _),
    integral_div, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  refine hmono.trans ?_; gcongr

/-- **Automatic $L^1$ integrability of the original Moreau-envelope gradient**: on a probability
space `P` into a finite-dimensional Borel real inner product space `E`, if `X : Ω' → E` is a.e.
strongly measurable, `∂φ_μ(X ω)` is a.e. nonempty, and `ω ↦ Metric.infDist 0 (∂φ_μ(X ω))` is
`P`-integrable, then `ω ↦ ‖∇ φ^{1/barρ}(X ω)‖` is automatically `P`-integrable. -/
theorem integrable_norm_gradient_moreauEnvelope_of_infDist
    {P : Measure Ω'} [IsProbabilityMeasure P] {X : Ω' → E}
    {ρ barρ μ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ)
    (hX : AEStronglyMeasurable X P)
    (hne : ∀ᵐ ω ∂P, (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) (X ω)).Nonempty)
    (hint : Integrable (fun ω ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ f) r) (X ω))) P) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    Integrable (fun ω ↦ ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) (X ω)‖) P := by
  dsimp only
  have hcont := continuous_norm_gradient_moreauEnvelope hf_wc hf_lip hr hρ_lt hbarρ
  have hdom := (hint.const_mul (barρ / (barρ - ρ))).fun_add (integrable_const
    (barρ * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ))))
  refine hdom.mono' (hcont.comp_aestronglyMeasurable hX) ?_
  filter_upwards [hne] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact norm_gradient_moreauEnvelope_le_of_nonempty_innerFrechetSubdiff
    hf_wc hf_lip hr hρ_lt hbarρ hμ hω

/-- **Repaired $L^1$-to-$L^1$ expectation transfer bound**: on a probability space `P` into a
finite-dimensional Borel real inner product space `E`, if `X : Ω' → E` is a.e. strongly
measurable, `∂φ_μ(X ω)` is a.e. nonempty, and `ω ↦ Metric.infDist 0 (∂φ_μ(X ω))` is
`P`-integrable with integral at most `δ`, then
`∫ ω, ‖∇ φ^{1/barρ}(X ω)‖ ∂P ≤ (barρ / (barρ - ρ)) * δ +
barρ * √((2 * μ * L * √(finrank ℝ E)) / (barρ - ρ))`. -/
theorem integral_norm_gradient_moreauEnvelope_le_of_infDist_le
    {P : Measure Ω'} [IsProbabilityMeasure P] {X : Ω' → E}
    {ρ barρ μ δ : ℝ} {L : ℝ≥0} {f : E → ℝ} {r : E → EReal}
    (hf_wc : IsWeaklyConvex ρ f) (hf_lip : LipschitzWith L f) (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hbarρ : 0 < barρ) (hμ : 0 ≤ μ)
    (hX : AEStronglyMeasurable X P)
    (hne : ∀ᵐ ω ∂P, (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ f) r) (X ω)).Nonempty)
    (hint : Integrable (fun ω ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ f) r) (X ω))) P)
    (hδ : ∫ ω, Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ f) r) (X ω)) ∂P ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
    ∫ ω, ‖∇ (TauCeti.moreauEnvelope (compositeObj f r) γ) (X ω)‖ ∂P ≤
      (barρ / (barρ - ρ)) * δ +
        barρ * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) := by
  dsimp only
  set γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 hbarρ.le⟩
  have hgap : 0 < barρ - ρ := sub_pos.2 hρ_lt
  have hint_lhs := integrable_norm_gradient_moreauEnvelope_of_infDist
    hf_wc hf_lip hr hρ_lt hbarρ hμ hX hne hint
  have hint_rhs := (hint.const_mul (barρ / (barρ - ρ))).fun_add (integrable_const
    (barρ * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ))))
  have hmono := integral_mono_ae hint_lhs hint_rhs (by
    filter_upwards [hne] with ω hω
    exact norm_gradient_moreauEnvelope_le_of_nonempty_innerFrechetSubdiff
      hf_wc hf_lip hr hρ_lt hbarρ hμ hω)
  rw [integral_add (hint.const_mul (barρ / (barρ - ρ))) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  refine hmono.trans ?_; gcongr

/-- **Stochastic weakly convex specialization of the repaired $L^2$-to-$L^2$ expectation transfer
bound**: for a random iterate `X : Ω' → E` on an arbitrary probability space `P'`, an $L^2$
surrogate stationarity bound transfers directly to the exact squared Moreau-envelope gradient
expectation bound for the original expected objective `Optimization.expectedObjective P F ξ`. -/
theorem IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω' → E}
    {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ barρ μ δ : ℝ} {C : Ξ → ℝ} {L : ℝ≥0}
    (h : IsStochasticWeaklyConvex P F ξ ρ C)
    (hf_lip : LipschitzWith L (Optimization.expectedObjective P F ξ))
    {r : E → EReal} (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hμ : 0 ≤ μ)
    (hX : AEStronglyMeasurable X P')
    (hne : ∀ᵐ ω ∂P', (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
      (X ω)).Nonempty)
    (hint : Integrable (fun ω ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω)) ^ 2) P')
    (hδ : ∫ ω, Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω)) ^ 2 ∂P' ≤ δ ^ 2) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 (lt_of_le_of_lt h.rho_nonneg hρ_lt).le⟩
    ∫ ω, ‖∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F ξ) r) γ)
        (X ω)‖ ^ 2 ∂P' ≤
      (barρ ^ 2 / (barρ - ρ)) *
        (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) :=
  integral_norm_gradient_moreauEnvelope_sq_le_of_sq_infDist_le
    h.isWeaklyConvex_expectedObj hf_lip hr hρ_lt (lt_of_le_of_lt h.rho_nonneg hρ_lt) hμ
    hX hne hint hδ

/-- **Stochastic weakly convex specialization of the repaired $L^1$-to-$L^1$ expectation transfer
bound**: for a random iterate `X : Ω' → E` on an arbitrary probability space `P'`, an $L^1$
surrogate stationarity bound transfers directly to the sharp $L^1$ Moreau-envelope gradient
expectation bound for the original expected objective `Optimization.expectedObjective P F ξ`. -/
theorem IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω' → E}
    {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ barρ μ δ : ℝ} {C : Ξ → ℝ} {L : ℝ≥0}
    (h : IsStochasticWeaklyConvex P F ξ ρ C)
    (hf_lip : LipschitzWith L (Optimization.expectedObjective P F ξ))
    {r : E → EReal} (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hμ : 0 ≤ μ)
    (hX : AEStronglyMeasurable X P')
    (hne : ∀ᵐ ω ∂P', (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
      (X ω)).Nonempty)
    (hint : Integrable (fun ω ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω))) P')
    (hδ : ∫ ω, Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω)) ∂P' ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 (lt_of_le_of_lt h.rho_nonneg hρ_lt).le⟩
    ∫ ω, ‖∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F ξ) r) γ)
        (X ω)‖ ∂P' ≤
      (barρ / (barρ - ρ)) * δ +
        barρ * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) :=
  integral_norm_gradient_moreauEnvelope_le_of_infDist_le
    h.isWeaklyConvex_expectedObj hf_lip hr hρ_lt (lt_of_le_of_lt h.rho_nonneg hρ_lt) hμ
    hX hne hint hδ

/-- **Stochastic weakly convex specialization of the repaired $L^2$-to-$L^2$ expectation transfer
bound under second-moment Lipschitz control**: on probability spaces `P` and `P'`, if
`∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2`, then an $L^2$ surrogate stationarity bound for a random
iterate `X : Ω' → E` transfers directly to the exact squared Moreau-envelope gradient expectation
bound for `Optimization.expectedObjective P F ξ`. -/
theorem IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_sq_le_of_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Ω' → E} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ barρ μ δ : ℝ} {C : Ξ → ℝ} {L : ℝ≥0}
    (h : IsStochasticWeaklyConvex P F ξ ρ C)
    (hL : ∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2)
    {r : E → EReal} (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hμ : 0 ≤ μ)
    (hX : AEStronglyMeasurable X P')
    (hne : ∀ᵐ ω ∂P', (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
      (X ω)).Nonempty)
    (hint : Integrable (fun ω ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω)) ^ 2) P')
    (hδ : ∫ ω, Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω)) ^ 2 ∂P' ≤ δ ^ 2) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 (lt_of_le_of_lt h.rho_nonneg hρ_lt).le⟩
    ∫ ω, ‖∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F ξ) r) γ)
        (X ω)‖ ^ 2 ∂P' ≤
      (barρ ^ 2 / (barρ - ρ)) *
        (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) :=
  h.integral_norm_gradient_moreauEnvelope_sq_le
    (lipschitzWith_expectedObj_of_sq_le h hL) hr hρ_lt hμ hX hne hint hδ

/-- **Stochastic weakly convex specialization of the repaired $L^1$-to-$L^1$ expectation transfer
bound under second-moment Lipschitz control**: on probability spaces `P` and `P'`, if
`∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2`, then an $L^1$ surrogate stationarity bound for a random
iterate `X : Ω' → E` transfers directly to the sharp $L^1$ Moreau-envelope gradient expectation
bound for `Optimization.expectedObjective P F ξ`. -/
theorem IsStochasticWeaklyConvex.integral_norm_gradient_moreauEnvelope_le_of_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Ω' → E} {F : E → Ξ → ℝ} {ξ : Ω → Ξ} {ρ barρ μ δ : ℝ} {C : Ξ → ℝ} {L : ℝ≥0}
    (h : IsStochasticWeaklyConvex P F ξ ρ C)
    (hL : ∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2)
    {r : E → EReal} (hr : IsClosedConvexProper r)
    (hρ_lt : ρ < barρ) (hμ : 0 ≤ μ)
    (hX : AEStronglyMeasurable X P')
    (hne : ∀ᵐ ω ∂P', (VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
      (X ω)).Nonempty)
    (hint : Integrable (fun ω ↦ Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω))) P')
    (hδ : ∫ ω, Metric.infDist (0 : E)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω)) ∂P' ≤ δ) :
    let γ : ℝ≥0 := ⟨barρ⁻¹, inv_nonneg.2 (lt_of_le_of_lt h.rho_nonneg hρ_lt).le⟩
    ∫ ω, ‖∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F ξ) r) γ)
        (X ω)‖ ∂P' ≤
      (barρ / (barρ - ρ)) * δ +
        barρ * Real.sqrt ((2 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ E)) / (barρ - ρ)) :=
  h.integral_norm_gradient_moreauEnvelope_le
    (lipschitzWith_expectedObj_of_sq_le h hL) hr hρ_lt hμ hX hne hint hδ

end ExpectationTransfer

section Erratum4Counterexample

private lemma isClosedConvexProper_half_sq_real :
    IsClosedConvexProper (fun x : ℝ ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)) := by
  have h0_wc : IsWeaklyConvex 1 (fun _ : ℝ ↦ (0 : ℝ)) :=
    (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))).isWeaklyConvexOn
      zero_le_one
  have h0_ccp : IsClosedConvexProper (fun _ : ℝ ↦ (0 : EReal)) := by
    have h := isClosedConvexProper_charIndicator (Set.univ_nonempty (α := ℝ)) isClosed_univ
      convex_univ
    rwa [show VariationalAnalysis.charIndicator (Set.univ : Set ℝ) = fun _ ↦ (0 : EReal) by
      ext x; simp] at h
  have h := isClosedConvexProper_compositeObj_add_quad h0_wc continuous_const.lowerSemicontinuous
    h0_ccp
  convert h using 1
  ext x
  simp [compositeObj_apply, Real.norm_eq_abs, sq_abs]

private lemma innerFrechetSubdiff_half_sq_real (x : ℝ) :
    VariationalAnalysis.innerFrechetSubdiff
        (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) x = {x} := by
  have h0_wc : IsWeaklyConvex 1 (fun _ : ℝ ↦ (0 : ℝ)) :=
    (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))).isWeaklyConvexOn
      zero_le_one
  have hcvx : IsWeaklyConvex 0 (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) := by
    have hc : ConvexOn ℝ Set.univ (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using isWeaklyConvex_iff.1 h0_wc
    simpa [isWeaklyConvex_iff] using hc
  ext v
  rw [mem_innerFrechetSubdiff_coe_iff_quadratic_support_of_isWeaklyConvex hcvx, mem_singleton_iff]
  simp only [zero_div, zero_mul, sub_zero, RCLike.inner_apply, conj_trivial]
  refine ⟨fun h ↦ ?_, fun hv y ↦ ?_⟩
  · have hstep := h v
    nlinarith [sq_nonneg (v - x)]
  · rw [hv]
    nlinarith [sq_nonneg (y - x)]

private lemma proximalMap_half_sq_real_half (x : ℝ) :
    TauCeti.proximalMap (fun y : ℝ ↦ (((1 / 2 : ℝ) * y ^ 2 : ℝ) : EReal)) (1 / 2) x =
      (2 / 3 : ℝ) * x := by
  have hr := isClosedConvexProper_half_sq_real
  have hγ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hr.isProper hr.convex_epigraph
    hr.lowerSemicontinuous hγ, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  intro z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcoe]
  nlinarith [sq_nonneg (z - (2 / 3 : ℝ) * x)]

private lemma integral_bernoulli_counterexample_measure (g : ℝ → ℝ) :
    let P : Measure ℝ :=
      (1 / 100 : ℝ≥0∞) • Measure.dirac (100 : ℝ) + (99 / 100 : ℝ≥0∞) • Measure.dirac (0 : ℝ)
    Integrable g P ∧ ∫ ω, g ω ∂P = (1 / 100 : ℝ) * g 100 + (99 / 100 : ℝ) * g 0 := by
  dsimp only
  have hc1 : (1 / 100 : ℝ≥0∞) ≠ ⊤ := by simp
  have hc2 : (99 / 100 : ℝ≥0∞) ≠ ⊤ := by
    exact ENNReal.div_ne_top (by simp) (by simp)
  have h1 : Integrable g ((1 / 100 : ℝ≥0∞) • Measure.dirac (100 : ℝ)) :=
    (integrable_dirac (a := (100 : ℝ)) (f := g) (by simp)).smul_measure hc1
  have h2 : Integrable g ((99 / 100 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (a := (0 : ℝ)) (f := g) (by simp)).smul_measure hc2
  refine ⟨h1.add_measure h2, ?_⟩
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
  have hr1 : (1 / 100 : ℝ≥0∞).toReal = 1 / 100 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hr2 : (99 / 100 : ℝ≥0∞).toReal = 99 / 100 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  rw [hr1, hr2]

/-- **Counterexample refuting $L^1$-to-$L^2$ surrogate expectation transfer**: on `ℝ`
(`finrank ℝ ℝ = 1`) with `F ≡ 0`, `C ≡ 1`, `L = 1`, `r(x) = (1 / 2) * x ^ 2`, `ρ = 1`,
`barρ = 2 ∈ (ρ, 2ρ]`, `γ = 1 / 2`, `μ = 1 / 100`, `δ = 1`, and `X = id` under the two-point
probability measure `P = (1 / 100) • δ₁₀₀ + (99 / 100) • δ₀`:
1. `IsProbabilityMeasure P`, `IsStochasticWeaklyConvex P F ξ ρ C`, `∀ z, 0 < C z`, `0 < L`,
   `0 < ρ`, `∫ C(ξ)^2 ≤ L^2`, `LipschitzWith L (Optimization.expectedObjective P F ξ)`, and
   `IsClosedConvexProper r` all hold;
2. `∂φ_μ(X ω)` is nonempty everywhere with `L^1` expectation `∫ infDist 0 (∂φ_μ(X ω)) ∂P = 1 = δ`;
3. Yet the `L^2` Moreau-envelope gradient expectation equals `400 / 9`, strictly exceeding the
   claimed upper bound `(barρ ^ 2 / (barρ - ρ)) * (δ ^ 2 / (barρ - ρ) + 4 * μ * L * √1) =
   104 / 25`. -/
theorem exists_surrogate_expectation_L1_counterexample :
    let P : Measure ℝ :=
      (1 / 100 : ℝ≥0∞) • Measure.dirac (100 : ℝ) + (99 / 100 : ℝ≥0∞) • Measure.dirac (0 : ℝ)
    let F : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ξ : ℝ → ℝ := id
    let C : ℝ → ℝ := fun _ ↦ 1
    let r : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
    let X : ℝ → ℝ := id
    let ρ : ℝ := 1
    let barρ : ℝ := 2
    let γ : ℝ≥0 := ⟨barρ⁻¹, by norm_num⟩
    let L : ℝ≥0 := 1
    let μ : ℝ := 1 / 100
    let δ : ℝ := 1
    IsProbabilityMeasure P ∧
      IsStochasticWeaklyConvex P F ξ ρ C ∧
      (∀ z : ℝ, 0 < C z) ∧
      0 < (L : ℝ) ∧
      0 < ρ ∧
      ∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2 ∧
      LipschitzWith L (Optimization.expectedObjective P F ξ) ∧
      IsClosedConvexProper r ∧
      barρ ∈ Set.Ioc ρ (2 * ρ) ∧
      0 < μ ∧
      0 < δ ∧
      AEStronglyMeasurable X P ∧
      (∀ ω, (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω)).Nonempty) ∧
      Integrable (fun ω ↦ Metric.infDist (0 : ℝ)
        (VariationalAnalysis.innerFrechetSubdiff
          (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
          (X ω))) P ∧
      ∫ ω, Metric.infDist (0 : ℝ)
        (VariationalAnalysis.innerFrechetSubdiff
          (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
          (X ω)) ∂P = δ ∧
      Integrable (fun ω ↦ ‖∇ (TauCeti.moreauEnvelope
        (compositeObj (Optimization.expectedObjective P F ξ) r) γ) (X ω)‖ ^ 2) P ∧
      (barρ ^ 2 / (barρ - ρ)) *
          (δ ^ 2 / (barρ - ρ) + 4 * μ * (L : ℝ) * Real.sqrt (Module.finrank ℝ ℝ)) <
        ∫ ω, ‖∇ (TauCeti.moreauEnvelope
          (compositeObj (Optimization.expectedObjective P F ξ) r) γ) (X ω)‖ ^ 2 ∂P := by
  dsimp only
  set P : Measure ℝ :=
    (1 / 100 : ℝ≥0∞) • Measure.dirac (100 : ℝ) + (99 / 100 : ℝ≥0∞) • Measure.dirac (0 : ℝ)
  set F : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  set ξ : ℝ → ℝ := id
  set C : ℝ → ℝ := fun _ ↦ 1
  set r : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal)
  set X : ℝ → ℝ := id
  set ρ : ℝ := 1
  set barρ : ℝ := 2
  set γ : ℝ≥0 := ⟨barρ⁻¹, by norm_num⟩
  set L : ℝ≥0 := 1
  set μ : ℝ := 1 / 100
  set δ : ℝ := 1
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 99 = 100 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hexp : Optimization.expectedObjective P F ξ = fun _ : ℝ ↦ (0 : ℝ) := by
    ext x
    simp [Optimization.expectedObjective_apply, F]
  have hwc : IsWeaklyConvex ρ (Optimization.expectedObjective P F ξ) := by
    rw [hexp]
    exact (convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))).isWeaklyConvexOn
      (by norm_num [ρ])
  have hswc : IsStochasticWeaklyConvex P F ξ ρ C := by
    refine ⟨measurable_const, measurable_id.aemeasurable, fun _ ↦ memLp_const 0,
      by norm_num [ρ], hwc, ?_, ?_⟩
    · rw [show P.map ξ = P from Measure.map_id]
      exact memLp_const 1
    · exact Eventually.of_forall fun _ x₁ x₂ ↦ by simp [F, C]
  have hC_sq : ∫ ω, C (ξ ω) ^ 2 ∂P ≤ (L : ℝ) ^ 2 := by
    simp [C, L]
  have hf_lip : LipschitzWith L (Optimization.expectedObjective P F ξ) := by
    rw [hexp]
    exact LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp only [dist_self]; positivity
  have hr_ccp : IsClosedConvexProper r := isClosedConvexProper_half_sq_real
  have hsmooth :
      gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext x
    rw [hexp, gaussianSmoothedFun_const]
  have hcomp_eq : compositeObj (Optimization.expectedObjective P F ξ) r = r := by
    ext x
    simp [compositeObj_apply, hexp]
  have hcomp_smooth_eq :
      compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r = r := by
    ext x
    simp [compositeObj_apply, hsmooth]
  have hsubdiff : ∀ x : ℝ, VariationalAnalysis.innerFrechetSubdiff
      (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r) x = {x} :=
    fun x ↦ by
      rw [hcomp_smooth_eq]
      exact innerFrechetSubdiff_half_sq_real x
  have hinfDist : ∀ x : ℝ, Metric.infDist (0 : ℝ)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r) x) =
      |x| := fun x ↦ by
    rw [hsubdiff x, Metric.infDist_singleton, Real.dist_eq, zero_sub, abs_neg]
  have hgrad_eval : ∀ x : ℝ,
      ∇ (TauCeti.moreauEnvelope (compositeObj (Optimization.expectedObjective P F ξ) r) γ) x =
        (2 / 3 : ℝ) * x := by
    intro x
    have hγ_pos : 0 < γ := NNReal.coe_pos.1 (by change (0 : ℝ) < (2 : ℝ)⁻¹; norm_num)
    have hργ : 0 < 1 - ρ * (γ : ℝ) := by change 0 < 1 - 1 * (2 : ℝ)⁻¹; norm_num
    rw [gradient_moreauEnvelope_compositeObj hwc hf_lip.continuous.lowerSemicontinuous hr_ccp
      hγ_pos hργ x, hcomp_eq]
    have hγ_eq : γ = (1 / 2 : ℝ≥0) :=
      NNReal.eq (by change (2 : ℝ)⁻¹ = ((1 / 2 : ℝ≥0) : ℝ); norm_num)
    rw [hγ_eq, proximalMap_half_sq_real_half x]
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe, smul_eq_mul]; ring
  have hinf_int := integral_bernoulli_counterexample_measure (fun ω : ℝ ↦ |ω|)
  have hgrad_int := integral_bernoulli_counterexample_measure (fun ω : ℝ ↦ ((2 / 3 : ℝ) * ω) ^ 2)
  have hfun_inf : (fun ω : ℝ ↦ Metric.infDist (0 : ℝ)
      (VariationalAnalysis.innerFrechetSubdiff
        (compositeObj (gaussianSmoothedFun μ (Optimization.expectedObjective P F ξ)) r)
        (X ω))) =
      fun ω : ℝ ↦ |ω| := funext hinfDist
  have hfun_grad : (fun ω : ℝ ↦ ‖∇ (TauCeti.moreauEnvelope
      (compositeObj (Optimization.expectedObjective P F ξ) r) γ) (X ω)‖ ^ 2) =
      fun ω : ℝ ↦ ((2 / 3 : ℝ) * ω) ^ 2 := funext fun ω ↦ by
    change ‖∇ (TauCeti.moreauEnvelope
      (compositeObj (Optimization.expectedObjective P F ξ) r) γ) ω‖ ^ 2 = _
    rw [hgrad_eval ω, Real.norm_eq_abs, sq_abs]
  refine ⟨hprob, hswc, fun _ ↦ by norm_num [C], by norm_num [L], by norm_num [ρ], hC_sq,
    hf_lip, hr_ccp, ⟨by norm_num [ρ, barρ], by norm_num [ρ, barρ]⟩,
    by norm_num [μ], by norm_num [δ], measurable_id.aestronglyMeasurable,
    fun ω ↦ by rw [hsubdiff (X ω)]; exact singleton_nonempty _,
    hfun_inf ▸ hinf_int.1, ?_, hfun_grad ▸ hgrad_int.1, ?_⟩
  · rw [hfun_inf, hinf_int.2]; norm_num [δ]
  · rw [hfun_grad, hgrad_int.2, Module.finrank_self]; norm_num [ρ, barρ, L, μ, δ]

end Erratum4Counterexample

end Papers.arxiv_2205_01633
