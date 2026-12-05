module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Basar Akbay, Cihan
   Tepedelenlioglu, "Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic
   Agents", arXiv:2212.02049 (v1), https://arxiv.org/abs/2212.02049. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Distributed SGD System Model with Cost-Sensitive Strategic Agents

This module formalizes the system model, differentiability and cost-function assumptions,
agent stochastic gradient reports, and server SGD aggregation rule in distributed stochastic
gradient descent (SGD) with cost-sensitive, strategic agents.

## Main declarations

* `Papers.arxiv_2212_02049.sampleGrad`, `Papers.arxiv_2212_02049.populationLoss`,
  `Papers.arxiv_2212_02049.populationGrad`, `Papers.arxiv_2212_02049.singleSampleGradVar`:
  single-sample gradient, population objective, population gradient, and single-sample gradient
  variance.
* `Papers.arxiv_2212_02049.IsDifferentiableLoss`: continuous differentiability of the sample
  loss together with integrability and gradient-expectation interchange.
* `Papers.arxiv_2212_02049.IsCostFunction`: convexity on `(0, ∞)`, strict monotonicity on
  `[0, ∞)`, normalization `h 0 = 0`, and second-order differentiability on `(0, ∞)` for agent
  minibatch cost functions, together with positivity of the first derivative and tangent bounds.
* `Papers.arxiv_2212_02049.agentStochGradVec`, `Papers.arxiv_2212_02049.agentGradReport`,
  `Papers.arxiv_2212_02049.participatingAgents`, `Papers.arxiv_2212_02049.aggGradEstimate`,
  `Papers.arxiv_2212_02049.sgdStep`: minibatch stochastic gradient computation, optional
  participation reports, participating agent set, server gradient average, and SGD parameter
  update.

## Source correspondence

Formalized from `01_Introduction.tex`,
`02_System_Model.tex`, and
`03_ProblemFormulation.tex` (`arXiv:2212.02049v1`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2212_02049

section Objectives

/-- The single-sample gradient `∇_θ ℓ(θ; z)` evaluated at model parameter `θ` and sample `z`. -/
noncomputable def sampleGrad {d : ℕ} {𝒵 : Type*} (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (z : 𝒵) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun θ' ↦ loss θ' z) θ

/-- Definitional unfolding of `sampleGrad`. -/
theorem sampleGrad_def {d : ℕ} {𝒵 : Type*} (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (z : 𝒵) :
    sampleGrad loss θ z = gradient (fun θ' ↦ loss θ' z) θ :=
  rfl

variable {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- The population loss `L(θ) = 𝔼[ℓ(θ; z)]` with respect to the data distribution `𝒟`. -/
noncomputable def populationLoss (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, loss θ z ∂𝒟

/-- Definitional unfolding of `populationLoss`. -/
theorem populationLoss_def (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) (θ : EuclideanSpace ℝ (Fin d)) :
    populationLoss loss 𝒟 θ = ∫ z, loss θ z ∂𝒟 :=
  rfl

/-- The population gradient `∇ L(θ)` evaluated at model parameter `θ`. -/
noncomputable def populationGrad (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradient (populationLoss loss 𝒟) θ

/-- Definitional unfolding of `populationGrad`. -/
theorem populationGrad_def (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) (θ : EuclideanSpace ℝ (Fin d)) :
    populationGrad loss 𝒟 θ = gradient (populationLoss loss 𝒟) θ :=
  rfl

/-- The single-sample stochastic gradient variance `𝔼[‖∇_θ ℓ(θ; z) - ∇ L(θ)‖²]`. -/
noncomputable def singleSampleGradVar (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ‖sampleGrad loss θ z - populationGrad loss 𝒟 θ‖ ^ 2 ∂𝒟

/-- Definitional unfolding of `singleSampleGradVar`. -/
theorem singleSampleGradVar_def (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) (θ : EuclideanSpace ℝ (Fin d)) :
    singleSampleGradVar loss 𝒟 θ =
      ∫ z, ‖sampleGrad loss θ z - populationGrad loss 𝒟 θ‖ ^ 2 ∂𝒟 :=
  rfl

/-- The single-sample stochastic gradient variance is nonnegative. -/
theorem singleSampleGradVar_nonneg (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ singleSampleGradVar loss 𝒟 θ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Regularity assumption on a loss function: `ℓ(θ; z)` is `C¹` in `θ` for every sample `z`,
both `ℓ(θ; ·)` and `∇_θ ℓ(θ; ·)` are `𝒟`-integrable for every `θ`, and differentiation commutes
with expectation so that `∇ L(θ) = 𝔼[∇_θ ℓ(θ; z)]`. -/
def IsDifferentiableLoss (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) : Prop :=
  (∀ z, ContDiff ℝ 1 (fun θ ↦ loss θ z)) ∧
    (∀ θ, Integrable (fun z ↦ loss θ z) 𝒟) ∧
    (∀ θ, Integrable (sampleGrad loss θ) 𝒟) ∧
    (∀ θ, HasGradientAt (populationLoss loss 𝒟) (∫ z, sampleGrad loss θ z ∂𝒟) θ)

/-- Definitional characterization of `IsDifferentiableLoss`. -/
theorem isDifferentiableLoss_def (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) :
    IsDifferentiableLoss loss 𝒟 ↔
      (∀ z, ContDiff ℝ 1 (fun θ ↦ loss θ z)) ∧
        (∀ θ, Integrable (fun z ↦ loss θ z) 𝒟) ∧
        (∀ θ, Integrable (sampleGrad loss θ) 𝒟) ∧
        (∀ θ, HasGradientAt (populationLoss loss 𝒟) (∫ z, sampleGrad loss θ z ∂𝒟) θ) :=
  Iff.rfl

/-- Equivalence characterization of `IsDifferentiableLoss`. -/
@[simp, grind =]
theorem isDifferentiableLoss_iff (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (𝒟 : Measure 𝒵) :
    IsDifferentiableLoss loss 𝒟 ↔
      (∀ z, ContDiff ℝ 1 (fun θ ↦ loss θ z)) ∧
        (∀ θ, Integrable (fun z ↦ loss θ z) 𝒟) ∧
        (∀ θ, Integrable (sampleGrad loss θ) 𝒟) ∧
        (∀ θ, HasGradientAt (populationLoss loss 𝒟) (∫ z, sampleGrad loss θ z ∂𝒟) θ) :=
  Iff.rfl

/-- Under `IsDifferentiableLoss`, the population gradient equals the expectation of the
single-sample gradient. -/
theorem IsDifferentiableLoss.populationGrad_eq {loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {𝒟 : Measure 𝒵} (hloss : IsDifferentiableLoss loss 𝒟) (θ : EuclideanSpace ℝ (Fin d)) :
    populationGrad loss 𝒟 θ = ∫ z, sampleGrad loss θ z ∂𝒟 :=
  (hloss.2.2.2 θ).gradient

/-- Centered second-moment identity `σ² = 𝔼[‖∇_θ ℓ(θ; z)‖²] - ‖∇ L(θ)‖²`. -/
theorem singleSampleGradVar_eq_integral_norm_sq_sub
    {loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {𝒟 : Measure 𝒵} [IsProbabilityMeasure 𝒟]
    (hloss : IsDifferentiableLoss loss 𝒟) (θ : EuclideanSpace ℝ (Fin d))
    (hg : MemLp (sampleGrad loss θ) 2 𝒟) :
    singleSampleGradVar loss 𝒟 θ =
      (∫ z, ‖sampleGrad loss θ z‖ ^ 2 ∂𝒟) - ‖populationGrad loss 𝒟 θ‖ ^ 2 := by
  set g := sampleGrad loss θ
  set m := populationGrad loss 𝒟 θ
  have hm : m = ∫ z, g z ∂𝒟 := hloss.populationGrad_eq θ
  have hpt : ∀ z, ‖g z - m‖ ^ 2 = ‖g z‖ ^ 2 - 2 * ⟪g z, m⟫ + ‖m‖ ^ 2 := by
    intro z
    rw [norm_sub_sq_real]
  have hint1 : Integrable (fun z ↦ ‖g z‖ ^ 2) 𝒟 :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hint2 : Integrable (fun z ↦ 2 * ⟪g z, m⟫) 𝒟 := by
    have hinner : Integrable (fun z ↦ ⟪g z, m⟫) 𝒟 := by
      have hcomm : (fun z ↦ ⟪g z, m⟫) = fun z ↦ (innerSL ℝ m) (g z) := by
        ext z
        simp [innerSL_apply_apply, real_inner_comm]
      rw [hcomm]
      exact (innerSL ℝ m).integrable_comp (hloss.2.2.1 θ)
    exact hinner.const_mul 2
  have hint3 : Integrable (fun _ : 𝒵 ↦ ‖m‖ ^ 2) 𝒟 := integrable_const _
  rw [singleSampleGradVar_def, integral_congr_ae (Filter.Eventually.of_forall hpt)]
  erw [integral_add (hint1.sub hint2) hint3, integral_sub hint1 hint2]
  rw [integral_const_mul]
  have hinner_int : ∫ z, ⟪g z, m⟫ ∂𝒟 = ‖m‖ ^ 2 := by
    have hcomm : (fun z ↦ ⟪g z, m⟫) = fun z ↦ (innerSL ℝ m) (g z) := by
      ext z
      simp [innerSL_apply_apply, real_inner_comm]
    rw [hcomm, (innerSL ℝ m).integral_comp_comm (hloss.2.2.1 θ)]
    rw [innerSL_apply_apply]
    change ⟪m, ∫ z, g z ∂𝒟⟫ = ‖m‖ ^ 2
    rw [← hm, real_inner_self_eq_norm_sq]
  have hconst_int : ∫ _ : 𝒵, ‖m‖ ^ 2 ∂𝒟 = ‖m‖ ^ 2 := by
    simp [measureReal_def]
  rw [hinner_int, hconst_int]
  ring

end Objectives

section CostFunction

/-- Agent minibatch cost function assumptions: `h` is strictly increasing on `[0, ∞)` with
`h 0 = 0`, twice differentiable on `(0, ∞)`, and convex on `(0, ∞)`. -/
def IsCostFunction (h : ℝ → ℝ) : Prop :=
  StrictMonoOn h (Set.Ici 0) ∧
    h 0 = 0 ∧
    DifferentiableOn ℝ h (Set.Ioi 0) ∧
    DifferentiableOn ℝ (deriv h) (Set.Ioi 0) ∧
    ConvexOn ℝ (Set.Ioi 0) h

/-- Definitional characterization of `IsCostFunction`. -/
theorem isCostFunction_def (h : ℝ → ℝ) :
    IsCostFunction h ↔
      StrictMonoOn h (Set.Ici 0) ∧
        h 0 = 0 ∧
        DifferentiableOn ℝ h (Set.Ioi 0) ∧
        DifferentiableOn ℝ (deriv h) (Set.Ioi 0) ∧
        ConvexOn ℝ (Set.Ioi 0) h :=
  Iff.rfl

/-- Equivalence characterization of `IsCostFunction`. -/
@[simp, grind =]
theorem isCostFunction_iff (h : ℝ → ℝ) :
    IsCostFunction h ↔
      StrictMonoOn h (Set.Ici 0) ∧
        h 0 = 0 ∧
        DifferentiableOn ℝ h (Set.Ioi 0) ∧
        DifferentiableOn ℝ (deriv h) (Set.Ioi 0) ∧
        ConvexOn ℝ (Set.Ioi 0) h :=
  Iff.rfl

/-- A cost function vanishes at zero minibatch size. -/
theorem IsCostFunction.map_zero {h : ℝ → ℝ} (hh : IsCostFunction h) : h 0 = 0 :=
  hh.2.1

/-- A cost function is nonnegative on `[0, ∞)`. -/
theorem IsCostFunction.nonneg_of_nonneg {h : ℝ → ℝ} (hh : IsCostFunction h) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ h x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · rw [hh.map_zero]
  · rw [← hh.map_zero]
    exact le_of_lt (hh.1 (by simp) (le_of_lt hx) hx)

/-- A cost function is strictly positive on `(0, ∞)`. -/
theorem IsCostFunction.pos_of_pos {h : ℝ → ℝ} (hh : IsCostFunction h) {x : ℝ}
    (hx : 0 < x) : 0 < h x := by
  rw [← hh.map_zero]
  exact hh.1 (by simp) (le_of_lt hx) hx

/-- A cost function is differentiable at every positive point. -/
theorem IsCostFunction.differentiableAt {h : ℝ → ℝ} (hh : IsCostFunction h) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ h x :=
  hh.2.2.1.differentiableAt (Ioi_mem_nhds hx)

/-- The first derivative of a cost function is differentiable at every positive point. -/
theorem IsCostFunction.differentiableAt_deriv {h : ℝ → ℝ} (hh : IsCostFunction h) {x : ℝ}
    (hx : 0 < x) : DifferentiableAt ℝ (deriv h) x :=
  hh.2.2.2.1.differentiableAt (Ioi_mem_nhds hx)

/-- The first derivative of a cost function is strictly positive at every positive point. -/
theorem IsCostFunction.deriv_pos {h : ℝ → ℝ} (hh : IsCostFunction h) {ν : ℝ}
    (hν : 0 < ν) : 0 < deriv h ν := by
  set a := ν / 2
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < ν := half_lt_self hν
  have hcont : ContinuousOn h (Set.Icc a ν) := fun x hx ↦
    (hh.differentiableAt (lt_of_lt_of_le ha_pos hx.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a ν, HasDerivAt h (deriv h x) x := fun x hx ↦
    (hh.differentiableAt (lt_trans ha_pos hx.1)).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (deriv h) ha_lt hcont hderiv
  have hc_pos : 0 < deriv h c := by
    rw [hslope]
    exact div_pos (sub_pos.2 (hh.1 (le_of_lt ha_pos) (le_of_lt hν) ha_lt)) (sub_pos.2 ha_lt)
  have hmono : MonotoneOn (deriv h) (Set.Ioi 0) :=
    hh.2.2.2.2.monotoneOn_deriv fun x hx ↦ hh.differentiableAt hx
  exact lt_of_lt_of_le hc_pos (hmono (lt_trans ha_pos hc.1) hν (le_of_lt hc.2))

/-- The second derivative of a cost function is nonnegative at every positive point. -/
theorem IsCostFunction.deriv2_nonneg {h : ℝ → ℝ} (hh : IsCostFunction h) {s : ℝ}
    (hs : 0 < s) : 0 ≤ deriv (deriv h) s := by
  have hmono : MonotoneOn (deriv h) (Set.Ioi 0) :=
    hh.2.2.2.2.monotoneOn_deriv fun x hx ↦ hh.differentiableAt hx
  rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hs)]
  exact hmono.derivWithin_nonneg

/-- First-order convexity tangent lower bound for a cost function on `(0, ∞)`. -/
theorem IsCostFunction.tangent_le {h : ℝ → ℝ} (hh : IsCostFunction h) {ν s : ℝ}
    (hν : 0 < ν) (hs : 0 < s) : h ν + deriv h ν * (s - ν) ≤ h s := by
  have hmono : MonotoneOn (deriv h) (Set.Ioi 0) :=
    hh.2.2.2.2.monotoneOn_deriv fun x hx ↦ hh.differentiableAt hx
  rcases lt_trichotomy s ν with hsn | rfl | hns
  · have hcont : ContinuousOn h (Set.Icc s ν) := fun x hx ↦
      (hh.differentiableAt (lt_of_lt_of_le hs hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo s ν, HasDerivAt h (deriv h x) x := fun x hx ↦
      (hh.differentiableAt (lt_trans hs hx.1)).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (deriv h) hsn hcont hderiv
    have hle : (h ν - h s) / (ν - s) ≤ deriv h ν := by
      rw [← hslope]
      exact hmono (lt_trans hs hc.1) hν (le_of_lt hc.2)
    have hmul : h ν - h s ≤ deriv h ν * (ν - s) := (div_le_iff₀ (sub_pos.2 hsn)).1 hle
    linarith
  · simp
  · have hcont : ContinuousOn h (Set.Icc ν s) := fun x hx ↦
      (hh.differentiableAt (lt_of_lt_of_le hν hx.1)).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo ν s, HasDerivAt h (deriv h x) x := fun x hx ↦
      (hh.differentiableAt (lt_trans hν hx.1)).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (deriv h) hns hcont hderiv
    have hle : deriv h ν ≤ (h s - h ν) / (s - ν) := by
      rw [← hslope]
      exact hmono hν (lt_trans hν hc.1) (le_of_lt hc.1)
    have hmul : deriv h ν * (s - ν) ≤ h s - h ν := (le_div_iff₀ (sub_pos.2 hns)).1 hle
    linarith

end CostFunction

section ReportsAndAggregation

/-- Empirical minibatch stochastic gradient computed by agent `k` using `s` samples. -/
noncomputable def agentStochGradVec {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (k : Fin K) (s : ℕ) (hs : s ≤ n) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  (s : ℝ)⁻¹ • ∑ i : Fin s, sampleGrad loss θ (Z k (Fin.castLE hs i) ω)

/-- Definitional unfolding of `agentStochGradVec`. -/
theorem agentStochGradVec_def {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (k : Fin K) (s : ℕ) (hs : s ≤ n) (ω : Ω) :
    agentStochGradVec loss θ Z k s hs ω =
      (s : ℝ)⁻¹ • ∑ i : Fin s, sampleGrad loss θ (Z k (Fin.castLE hs i) ω) :=
  rfl

/-- Optional gradient report sent by agent `k` to the server: `none` denotes nonparticipation
(`s = 0`), while `some g` denotes participation with minibatch stochastic gradient `g`. -/
noncomputable def agentGradReport {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (k : Fin K) (s : ℕ) (hs : s ≤ n) (ω : Ω) :
    Option (EuclideanSpace ℝ (Fin d)) :=
  if s = 0 then none else some (agentStochGradVec loss θ Z k s hs ω)

/-- Definitional unfolding of `agentGradReport`. -/
theorem agentGradReport_def {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (k : Fin K) (s : ℕ) (hs : s ≤ n) (ω : Ω) :
    agentGradReport loss θ Z k s hs ω =
      if s = 0 then none else some (agentStochGradVec loss θ Z k s hs ω) :=
  rfl

/-- Selecting minibatch size `0` produces a nonparticipation report `none`. -/
@[simp, grind =]
theorem agentGradReport_zero {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (k : Fin K) (hs : 0 ≤ n) (ω : Ω) :
    agentGradReport loss θ Z k 0 hs ω = none := by
  simp [agentGradReport_def]

/-- Selecting a nonzero minibatch size produces `some` of the empirical stochastic gradient. -/
@[simp, grind =]
theorem agentGradReport_of_ne_zero {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (k : Fin K) (s : ℕ) (hs0 : s ≠ 0) (hs : s ≤ n) (ω : Ω) :
    agentGradReport loss θ Z k s hs ω = some (agentStochGradVec loss θ Z k s hs ω) := by
  simp [agentGradReport_def, hs0]

/-- An agent's report is `some` if and only if the chosen minibatch size is nonzero. -/
@[simp, grind =]
theorem isSome_agentGradReport_iff {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (k : Fin K) (s : ℕ) (hs : s ≤ n) (ω : Ω) :
    (agentGradReport loss θ Z k s hs ω).isSome ↔ s ≠ 0 := by
  by_cases hs0 : s = 0 <;> simp [agentGradReport_def, hs0]

/-- Finset of participating agents in a round, i.e., agents whose report is not `none`. -/
def participatingAgents {K d : ℕ} (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) :
    Finset (Fin K) :=
  Finset.univ.filter fun k ↦ (X k).isSome

/-- Definitional unfolding of `participatingAgents`. -/
theorem participatingAgents_def {K d : ℕ}
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) :
    participatingAgents X = Finset.univ.filter fun k ↦ (X k).isSome :=
  rfl

/-- Membership characterization for `participatingAgents`. -/
@[simp, grind =]
theorem mem_participatingAgents_iff {K d : ℕ}
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) (k : Fin K) :
    k ∈ participatingAgents X ↔ (X k).isSome := by
  simp [participatingAgents_def]

/-- For agent minibatch reports determined by `S : Fin K → Fin (n + 1)`, the set of
participating agents consists precisely of those `k` with `S k ≠ 0`. -/
theorem participatingAgents_agentGradReport {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (S : Fin K → Fin (n + 1)) (ω : Ω) :
    participatingAgents
        (fun k ↦ agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) =
      Finset.univ.filter fun k ↦ S k ≠ 0 := by
  ext k
  simp [Fin.val_eq_zero_iff]

/-- Server aggregate gradient estimate formed by averaging the gradients of participating
agents. -/
noncomputable def aggGradEstimate {K d : ℕ}
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  ((participatingAgents X).card : ℝ)⁻¹ • ∑ k ∈ participatingAgents X, (X k).getD 0

/-- Definitional unfolding of `aggGradEstimate`. -/
theorem aggGradEstimate_def {K d : ℕ}
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) :
    aggGradEstimate X =
      ((participatingAgents X).card : ℝ)⁻¹ • ∑ k ∈ participatingAgents X, (X k).getD 0 :=
  rfl

/-- When no agent participates, the aggregate gradient estimate is zero. -/
theorem aggGradEstimate_eq_of_empty {K d : ℕ}
    {X : Fin K → Option (EuclideanSpace ℝ (Fin d))} (h : participatingAgents X = ∅) :
    aggGradEstimate X = 0 := by
  simp [aggGradEstimate_def, h]

/-- Distributed SGD parameter update: `θ - η • aggGradEstimate X` if at least one agent
participates, and `θ` otherwise. -/
noncomputable def sgdStep {K d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  if (participatingAgents X).Nonempty then θ - η • aggGradEstimate X else θ

/-- Definitional unfolding of `sgdStep`. -/
theorem sgdStep_def {K d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (X : Fin K → Option (EuclideanSpace ℝ (Fin d))) :
    sgdStep θ η X =
      if (participatingAgents X).Nonempty then θ - η • aggGradEstimate X else θ :=
  rfl

/-- When no agent participates, `sgdStep` leaves the parameter iterate unchanged. -/
theorem sgdStep_eq_self_of_empty {K d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    {X : Fin K → Option (EuclideanSpace ℝ (Fin d))} (h : participatingAgents X = ∅) :
    sgdStep θ η X = θ := by
  simp [sgdStep_def, h]

end ReportsAndAggregation

end Papers.arxiv_2212_02049
