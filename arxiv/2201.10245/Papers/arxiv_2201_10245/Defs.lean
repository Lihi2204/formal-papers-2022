/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Wang, Mikael Johansson, "On Uniform
   Boundedness Properties of SGD and its Momentum Variants", arXiv:2201.10245 (v1),
   https://arxiv.org/abs/2201.10245. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Dissipativity
public import PaperLib.Probability.StochasticApproximation.StochasticGradient
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared Definitions, Schedules, and Momentum Potentials for `arXiv:2201.10245v1`

Core definitions, step-size schedules, shifted momentum sequences, and Lyapunov potentials for
Xiaoyu Wang and Mikael Johansson, *On Uniform Boundedness Properties of SGD and its Momentum
Variants* (`arXiv:2201.10245v1`).

## Indexing convention

One-based paper iteration $k \in \{1, 2, \dots\}$ corresponds to zero-based `n : ℕ` via $k = n + 1$.
For momentum SGD, `x 0` represents $x_1 = x_0^{\mathrm{paper}}$ and `v 0 = 0`, so the shifted
iterate `momPrevIterate` satisfies `x_{-1} = x_0` and `x_{n} = x_{n-1}^{\mathrm{paper}}` for
$n \ge 1$.

## Source correspondence

From `main_extension.tex`:

*  (L275): `IsStochasticOracle`.
*  (L288): `IsLSmooth`, `isLSmooth_quadratic_sandwich`.
*  (L308): `IsRDissipative`.
*  (L319): `rem_dissipative`.
* – (L478–479): `momVelocity`, `momIterate`.
*  (L504): `polyStep`, `linearStep`, `cosineStep`, `expStep`.
*  (L519): `stageStart`, `IsStageBandwidthStep`.
*  (L530): `IsGeneralizedRDissipative`.
*  (L544): `HasTauGrowthGrad`, `HasTauGrowthGradOutside`.
*  (L816): `momPrevIterate`, `momPrevStep`, `momStepRatio`,
  `momTildeIterate`.

## Formalization Notes

None in this definitions module; see `Papers/arxiv_2201_10245/README.md` (`## Formalization Notes`
and `## Refuted Key Results`) for statement discrepancies and refuted claims in downstream sections.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2201_10245

/-! ### Core assumptions and algorithm recursions -/

/-- Assumption 1 (`assump:gradient`, `main_extension.tex:275`): filtered stochastic gradient oracle
with affine conditional variance bound `ρ * ‖gradf (x n)‖ ^ 2 + σ ^ 2`. -/
public abbrev IsStochasticOracle {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (gradf : E → E) (x g : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (ρ σ : ℝ) : Prop :=
  ProbabilityTheory.IsStochasticGradOracle gradf x g ℱ μ ρ σ

/-- Definition 1 (`assump:smooth`, `main_extension.tex:288`): coordinate-free `L`-smoothness. -/
public abbrev IsLSmooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (gradf : E → E) : Prop :=
  TauCeti.HasLipschitzGrad L f gradf

/-- Quadratic sandwich inequality in Definition 1 (`assump:smooth`, `main_extension.tex:291`):
`|f x - f y - ⟪gradf y, x - y⟫_ℝ| ≤ (L / 2) * ‖x - y‖ ^ 2`. -/
public theorem isLSmooth_quadratic_sandwich {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {gradf : E → E}
    (hf : IsLSmooth L f gradf) (x y : E) :
    |f x - f y - ⟪gradf y, x - y⟫_ℝ| ≤ L / 2 * ‖x - y‖ ^ 2 :=
  hf.abs_sub_sub_inner_le y x

/-- Definition 2 (`dissipative:assump`, `main_extension.tex:308`):
`R`-dissipativity around `xStar`. -/
public abbrev IsRDissipative {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradf : E → E) (xStar : E) (θ₁ θ₂ R : ℝ) : Prop :=
  Optimization.IsRDissipative gradf xStar θ₁ θ₂ R

/-- Remark 1 (`rem:dissipative`, `main_extension.tex:319`): origin-centered dissipativity transfers
to `R`-dissipativity around `xStar` under `L`-smoothness. -/
public theorem rem_dissipative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {gradf : E → E} {xStar : E} {L θ₁' θ₂' R : ℝ}
    (hsmooth : IsLSmooth L f gradf) (hstat : gradf xStar = 0)
    (hθ₁ : 0 < θ₁') (hθ₂ : 0 ≤ θ₂') (hR : 0 ≤ R)
    (horig : ∀ x : E, R ≤ ‖x - xStar‖ → θ₁' * ‖x‖ ^ 2 - θ₂' ≤ ⟪x, gradf x⟫_ℝ) :
    IsRDissipative gradf xStar (θ₁' / 2)
      ((θ₁' + 2 * L + L ^ 2 / (2 * θ₁')) * ‖xStar‖ ^ 2 + θ₂') R :=
  Optimization.IsRDissipative.of_origin hsmooth hstat hθ₁ hθ₂ hR horig

/-- Definition 3 (`assump:dissipative:general`, `main_extension.tex:530`): generalized
`R`-dissipativity with exponent `p ∈ [0, 2)`. -/
public abbrev IsGeneralizedRDissipative {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradf : E → E) (xStar : E) (p θ₁ θ₂ R : ℝ) : Prop :=
  Optimization.IsGeneralizedRDissipative gradf xStar p θ₁ θ₂ R

/-- Definition 4 (`assump:grad:growth`, `main_extension.tex:544`): global `τ`-growth gradient. -/
public abbrev HasTauGrowthGrad {E : Type*} [SeminormedAddCommGroup E]
    (gradf : E → E) (xStar : E) (τ θ₃ : ℝ) : Prop :=
  Optimization.HasTauGrowthGrad gradf xStar τ θ₃

/-- Exterior `τ`-growth gradient outside radius `R` (`main_extension.tex:624, 638`). -/
public abbrev HasTauGrowthGradOutside {E : Type*} [SeminormedAddCommGroup E]
    (gradf : E → E) (xStar : E) (τ θ₃ R : ℝ) : Prop :=
  Optimization.HasTauGrowthGradOutside gradf xStar τ θ₃ R

/-- SGD iterate sequence (`main_extension.tex:271`). -/
public abbrev sgdIterate {Ω E : Type*} [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) : ℕ → Ω → E :=
  ProbabilityTheory.sgdIter x₀ g η

theorem sgdIterate_def {Ω E : Type*} [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (n : ℕ) :
    sgdIterate x₀ g η n = match n with
      | 0 => x₀
      | k + 1 => fun ω ↦ sgdIterate x₀ g η k ω - η k • g k ω :=
  ProbabilityTheory.sgdIter_def x₀ g η n

@[simp, grind =]
theorem sgdIterate_zero {Ω E : Type*} [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (ω : Ω) :
    sgdIterate x₀ g η 0 ω = x₀ ω := rfl

@[simp, grind =]
theorem sgdIterate_succ {Ω E : Type*} [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    sgdIterate x₀ g η (n + 1) ω = sgdIterate x₀ g η n ω - η n • g n ω := rfl

/-- Momentum velocity buffer (`equ:mom:v`, `main_extension.tex:478`). -/
public abbrev momVelocity {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (g : ℕ → Ω → E) (β : ℝ) : ℕ → Ω → E :=
  ProbabilityTheory.sgdMomentumVel g β

theorem momVelocity_def {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (g : ℕ → Ω → E) (β : ℝ) (n : ℕ) :
    momVelocity g β n = match n with
      | 0 => fun _ ↦ 0
      | k + 1 => fun ω ↦ β • momVelocity g β k ω + (1 - β) • g k ω :=
  ProbabilityTheory.sgdMomentumVel_def g β n

@[simp, grind =]
theorem momVelocity_zero {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (g : ℕ → Ω → E) (β : ℝ) (ω : Ω) :
    momVelocity g β 0 ω = 0 := rfl

@[simp, grind =]
theorem momVelocity_succ {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (g : ℕ → Ω → E) (β : ℝ) (n : ℕ) (ω : Ω) :
    momVelocity g β (n + 1) ω = β • momVelocity g β n ω + (1 - β) • g n ω := rfl

/-- Momentum SGD iterate sequence (`equ:mom:x`, `main_extension.tex:479`). -/
public abbrev momIterate {Ω E : Type*} [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) : ℕ → Ω → E :=
  ProbabilityTheory.sgdMomentumIter x₀ g η β

theorem momIterate_def {Ω E : Type*} [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    momIterate x₀ g η β n = match n with
      | 0 => x₀
      | k + 1 => fun ω ↦ momIterate x₀ g η β k ω - η k • momVelocity g β (k + 1) ω :=
  ProbabilityTheory.sgdMomentumIter_def x₀ g η β n

@[simp, grind =]
theorem momIterate_zero {Ω E : Type*} [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (ω : Ω) :
    momIterate x₀ g η β 0 ω = x₀ ω := rfl

@[simp, grind =]
theorem momIterate_succ {Ω E : Type*} [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    momIterate x₀ g η β (n + 1) ω =
      momIterate x₀ g η β n ω - η n • momVelocity g β (n + 1) ω := rfl

/-! ### Shifted momentum iterates and auxiliary sequence $\tilde{x}_k$ -/

/-- Shifted momentum iterate `x_{n-1}` with `x_{-1} = x_0` (`main_extension.tex:482`). -/
@[expose] def momPrevIterate {Ω E : Type*} [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) : ℕ → Ω → E
  | 0 => x₀
  | n + 1 => momIterate x₀ g η β n

theorem momPrevIterate_def {Ω E : Type*} [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    momPrevIterate x₀ g η β n = match n with
      | 0 => x₀
      | k + 1 => momIterate x₀ g η β k := by
  cases n <;> rfl

@[simp, grind =]
theorem momPrevIterate_zero {Ω E : Type*} [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (ω : Ω) :
    momPrevIterate x₀ g η β 0 ω = x₀ ω := rfl

@[simp, grind =]
theorem momPrevIterate_succ {Ω E : Type*} [Zero E] [Add E] [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    momPrevIterate x₀ g η β (n + 1) ω = momIterate x₀ g η β n ω := rfl

/-- Shifted step-size `η_{n-1}` with `η_{-1} = η_0`. -/
@[expose] def momPrevStep (η : ℕ → ℝ) : ℕ → ℝ
  | 0 => η 0
  | n + 1 => η n

theorem momPrevStep_def (η : ℕ → ℝ) (n : ℕ) :
    momPrevStep η n = match n with
      | 0 => η 0
      | k + 1 => η k := by
  cases n <;> rfl

@[simp, grind =]
theorem momPrevStep_zero (η : ℕ → ℝ) : momPrevStep η 0 = η 0 := rfl

@[simp, grind =]
theorem momPrevStep_succ (η : ℕ → ℝ) (n : ℕ) : momPrevStep η (n + 1) = η n := rfl

/-- Step-size ratio `τ_n = η_n / momPrevStep η n` (`main_extension.tex:817`). -/
@[expose] def momStepRatio (η : ℕ → ℝ) (n : ℕ) : ℝ := η n / momPrevStep η n

theorem momStepRatio_def (η : ℕ → ℝ) (n : ℕ) :
    momStepRatio η n = η n / momPrevStep η n := rfl

@[simp, grind =]
theorem momStepRatio_zero {η : ℕ → ℝ} (h0 : η 0 ≠ 0) : momStepRatio η 0 = 1 := by
  simp only [momStepRatio_def, momPrevStep_zero, div_self h0]

@[simp, grind =]
theorem momStepRatio_succ (η : ℕ → ℝ) (n : ℕ) : momStepRatio η (n + 1) = η (n + 1) / η n := rfl

/-- Auxiliary momentum sequence `x̃_n = (1 - β)⁻¹ • (x_n - β • x_{n-1})`
(`lem:mom:2`, `main_extension.tex:817`). -/
@[expose] def momTildeIterate {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) : E :=
  (1 - β)⁻¹ • (momIterate x₀ g η β n ω - β • momPrevIterate x₀ g η β n ω)

theorem momTildeIterate_def {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    momTildeIterate x₀ g η β n ω =
      (1 - β)⁻¹ • (momIterate x₀ g η β n ω - β • momPrevIterate x₀ g η β n ω) := rfl

@[simp, grind =]
theorem momTildeIterate_zero {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) {β : ℝ} (hβ : β ≠ 1) (ω : Ω) :
    momTildeIterate x₀ g η β 0 ω = x₀ ω := by
  rw [momTildeIterate_def, momIterate, ProbabilityTheory.sgdMomentumIter_zero,
    momPrevIterate_zero]
  nth_rw 1 [← one_smul ℝ (x₀ ω)]
  rw [← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hβ.symm), one_smul]

@[simp, grind =]
theorem momTildeIterate_succ {Ω E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : Ω → E) (g : ℕ → Ω → E) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) (ω : Ω) :
    momTildeIterate x₀ g η β (n + 1) ω =
      (1 - β)⁻¹ • (momIterate x₀ g η β (n + 1) ω - β • momIterate x₀ g η β n ω) := rfl

/-! ### Step-size schedules (`thm:mom:decay`, `thm:mom:band`, `mom:general:decaying`) -/

/-- Polynomial decaying step-size `η_n = η₁ / (n + 1) ^ r` (`main_extension.tex:507`). -/
@[expose] def polyStep (η₁ r : ℝ) (n : ℕ) : ℝ := η₁ / ((n : ℝ) + 1) ^ r

theorem polyStep_def (η₁ r : ℝ) (n : ℕ) : polyStep η₁ r n = η₁ / ((n : ℝ) + 1) ^ r := rfl

@[simp, grind =]
theorem polyStep_apply (η₁ r : ℝ) (n : ℕ) : polyStep η₁ r n = η₁ / ((n : ℝ) + 1) ^ r := rfl

/-- Linearly decaying step-size `η_n = A - B * (n + 1)` with `η_min = c / √T`,
`A = (T * ηMax - η_min) / (T - 1)`, and `B = (ηMax - η_min) / (T - 1)`
(`main_extension.tex:508, 1076`). -/
@[expose] def linearStep (ηMax c : ℝ) (T n : ℕ) : ℝ :=
  let ηMin := c / Real.sqrt T
  ((T : ℝ) * ηMax - ηMin) / ((T : ℝ) - 1) - ((ηMax - ηMin) / ((T : ℝ) - 1)) * ((n : ℝ) + 1)

theorem linearStep_def (ηMax c : ℝ) (T n : ℕ) :
    linearStep ηMax c T n =
      ((T : ℝ) * ηMax - c / Real.sqrt T) / ((T : ℝ) - 1) -
        ((ηMax - c / Real.sqrt T) / ((T : ℝ) - 1)) * ((n : ℝ) + 1) := rfl

@[simp, grind =]
theorem linearStep_apply (ηMax c : ℝ) (T n : ℕ) :
    linearStep ηMax c T n =
      ((T : ℝ) * ηMax - c / Real.sqrt T) / ((T : ℝ) - 1) -
        ((ηMax - c / Real.sqrt T) / ((T : ℝ) - 1)) * ((n : ℝ) + 1) := rfl

/-- Cosine decaying step-size `η_n = A + B * cos ((n + 1) * π / T)` (`main_extension.tex:509`). -/
@[expose] def cosineStep (A B : ℝ) (T n : ℕ) : ℝ :=
  A + B * Real.cos (((n : ℝ) + 1) * Real.pi / T)

theorem cosineStep_def (A B : ℝ) (T n : ℕ) :
    cosineStep A B T n = A + B * Real.cos (((n : ℝ) + 1) * Real.pi / T) := rfl

@[simp, grind =]
theorem cosineStep_apply (A B : ℝ) (T n : ℕ) :
    cosineStep A B T n = A + B * Real.cos (((n : ℝ) + 1) * Real.pi / T) := rfl

/-- Exponentially decaying step-size `η_n = η₁ / α ^ n` with `α = (ν / T) ^ (-1 / T)`
(`main_extension.tex:510`). -/
@[expose] def expStep (η₁ ν : ℝ) (T n : ℕ) : ℝ :=
  η₁ / ((ν / (T : ℝ)) ^ (-(1 : ℝ) / (T : ℝ))) ^ n

theorem expStep_def (η₁ ν : ℝ) (T n : ℕ) :
    expStep η₁ ν T n = η₁ / ((ν / (T : ℝ)) ^ (-(1 : ℝ) / (T : ℝ))) ^ n := rfl

@[simp, grind =]
theorem expStep_apply (η₁ ν : ℝ) (T n : ℕ) :
    expStep η₁ ν T n = η₁ / ((ν / (T : ℝ)) ^ (-(1 : ℝ) / (T : ℝ))) ^ n := rfl

/-- Cumulative stage start index `∑_{i < t} S i` (`main_extension.tex:520`). -/
@[expose] def stageStart (S : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => stageStart S t + S t

theorem stageStart_def (S : ℕ → ℕ) (t : ℕ) :
    stageStart S t = match t with
      | 0 => 0
      | k + 1 => stageStart S k + S k := by
  cases t <;> rfl

@[simp, grind =]
theorem stageStart_zero (S : ℕ → ℕ) : stageStart S 0 = 0 := rfl

@[simp, grind =]
theorem stageStart_succ (S : ℕ → ℕ) (t : ℕ) : stageStart S (t + 1) = stageStart S t + S t := rfl

/-- Stage-wise bandwidth-based step-size condition (`thm:mom:band`, `main_extension.tex:520`):
`N` stages of positive lengths `S t`, decreasing stage bounds `ηMin t ≤ η k ≤ ηMax t` within
each stage, monotone decrease `η (k + 1) ≤ η k` inside each stage, and uniformly bounded
bandwidth ratio `ηMax t ≤ s * ηMin t`. -/
@[expose] def IsStageBandwidthStep (η : ℕ → ℝ) (S : ℕ → ℕ) (ηMin ηMax : ℕ → ℝ) (N : ℕ) : Prop :=
  0 < N ∧
    (∀ t < N, 0 < S t) ∧
    (∀ t < N, 0 < ηMin t) ∧
    (∀ t < N, ∀ k, stageStart S t ≤ k → k < stageStart S (t + 1) →
      ηMin t ≤ η k ∧ η k ≤ ηMax t) ∧
    (∀ t < N, ∀ k, stageStart S t ≤ k → k + 1 < stageStart S (t + 1) → η (k + 1) ≤ η k) ∧
    (∀ t, t + 1 < N → ηMin (t + 1) ≤ ηMin t ∧ ηMax (t + 1) ≤ ηMax t) ∧
    ∃ s : ℝ, 0 < s ∧ ∀ t < N, ηMax t ≤ s * ηMin t

theorem isStageBandwidthStep_def (η : ℕ → ℝ) (S : ℕ → ℕ) (ηMin ηMax : ℕ → ℝ) (N : ℕ) :
    IsStageBandwidthStep η S ηMin ηMax N =
      (0 < N ∧
        (∀ t < N, 0 < S t) ∧
        (∀ t < N, 0 < ηMin t) ∧
        (∀ t < N, ∀ k, stageStart S t ≤ k → k < stageStart S (t + 1) →
          ηMin t ≤ η k ∧ η k ≤ ηMax t) ∧
        (∀ t < N, ∀ k, stageStart S t ≤ k → k + 1 < stageStart S (t + 1) → η (k + 1) ≤ η k) ∧
        (∀ t, t + 1 < N → ηMin (t + 1) ≤ ηMin t ∧ ηMax (t + 1) ≤ ηMax t) ∧
        ∃ s : ℝ, 0 < s ∧ ∀ t < N, ηMax t ≤ s * ηMin t) := rfl

@[simp, grind =]
theorem isStageBandwidthStep_iff {η : ℕ → ℝ} {S : ℕ → ℕ} {ηMin ηMax : ℕ → ℝ} {N : ℕ} :
    IsStageBandwidthStep η S ηMin ηMax N ↔
      0 < N ∧
        (∀ t < N, 0 < S t) ∧
        (∀ t < N, 0 < ηMin t) ∧
        (∀ t < N, ∀ k, stageStart S t ≤ k → k < stageStart S (t + 1) →
          ηMin t ≤ η k ∧ η k ≤ ηMax t) ∧
        (∀ t < N, ∀ k, stageStart S t ≤ k → k + 1 < stageStart S (t + 1) → η (k + 1) ≤ η k) ∧
        (∀ t, t + 1 < N → ηMin (t + 1) ≤ ηMin t ∧ ηMax (t + 1) ≤ ηMax t) ∧
        ∃ s : ℝ, 0 < s ∧ ∀ t < N, ηMax t ≤ s * ηMin t := Iff.rfl

end Papers.arxiv_2201_10245
