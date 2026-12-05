module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyuan Jerry Lin, Raul Astudillo, Peter I.
   Frazier, Eytan Bakshy, "Preference Exploration for Efficient Bayesian Optimization with
   Multiple Outcomes", arXiv:2203.11382 (v1), https://arxiv.org/abs/2203.11382. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Statistics.Bayesian.ExpectedImprovement
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Bayesian Optimization with Preference Exploration

This module defines the mathematical objects of Bayesian Optimization with Preference Exploration
(BOPE) from Lin, Astudillo, Frazier, and Bakshy (`arXiv:2203.11382v1`):
- the probit comparison noise constant `C = exp (-1 / 2) / √2`,
- the probit pairwise preference response model `r_λ(y₁, y₂)` on `Ω × ℝ`,
- the Expected Utility of the Best Option (`EUBO_λ`),
- the posterior conditional expected utility, one-step lookahead value `W_λ`, and value of
  information `V_λ`,
- the set-valued maximizer `argmaxSet` and the closed-form Gaussian `analyticEUBO`.

## Main declarations

- `Papers.arxiv_2203_11382.probitNoiseConstant`: constant `exp (-1 / 2) / √2`.
- `Papers.arxiv_2203_11382.probitChoiceProb`: probit probability of preferring option 1.
- `Papers.arxiv_2203_11382.probitResponse`: latent-variable probit pairwise comparison outcome.
- `Papers.arxiv_2203_11382.selectedUtility`: utility of the outcome chosen by the decision-maker.
- `Papers.arxiv_2203_11382.eubo`: Expected Utility of the Best Option `EUBO_λ(y₁, y₂)`.
- `Papers.arxiv_2203_11382.condExpectedUtility`: posterior expected utility given a comparison.
- `Papers.arxiv_2203_11382.lookaheadValue`: one-step lookahead expected maximum utility `W_λ`.
- `Papers.arxiv_2203_11382.valueOfInfo`: one-step value of information `V_λ`.
- `Papers.arxiv_2203_11382.argmaxSet`: set of maximizers of a real-valued function on a set.
- `Papers.arxiv_2203_11382.analyticEUBO`: closed-form Gaussian EUBO expression.

## Source correspondence

- `paper.tex` Section 3.2: probit pairwise comparison likelihood.
- `paper.tex` Section 4.1: acquisition functions `V`, `W`, and `EUBO`.
- `sm.tex` Section 2.2 (Definition and `\eqref{eq:EUBO-analytic}`): noisy extensions `EUBO_λ`,
  `V_λ`, `W_λ`, and closed-form Gaussian EUBO.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11382

open MeasureTheory ProbabilityTheory Set

/-- The probit regret constant `C = exp (-1 / 2) / √2` appearing in Theorem 2 and Lemma 1. -/
noncomputable def probitNoiseConstant : ℝ :=
  Real.exp (-1 / 2) / Real.sqrt 2

theorem probitNoiseConstant_def :
    probitNoiseConstant = Real.exp (-1 / 2) / Real.sqrt 2 := by
  unfold probitNoiseConstant
  rfl

theorem probitNoiseConstant_pos : 0 < probitNoiseConstant := by
  rw [probitNoiseConstant_def]
  exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr zero_lt_two)

/-- Probability `Φ((r₁ - r₂) / (√2 * λ))` that a decision-maker with probit noise parameter `λ > 0`
prefers utility `r₁` over `r₂` (and `1_{r₂ ≤ r₁}` when `λ = 0`). -/
noncomputable def probitChoiceProb (lam r₁ r₂ : ℝ) : ℝ :=
  if 0 < lam then
    cdf (gaussianReal 0 1) ((r₁ - r₂) / (Real.sqrt 2 * lam))
  else
    if r₂ ≤ r₁ then 1 else 0

theorem probitChoiceProb_of_pos {lam : ℝ} (hlam : 0 < lam) (r₁ r₂ : ℝ) :
    probitChoiceProb lam r₁ r₂ = cdf (gaussianReal 0 1) ((r₁ - r₂) / (Real.sqrt 2 * lam)) := by
  simp [probitChoiceProb, hlam]

theorem probitChoiceProb_zero (r₁ r₂ : ℝ) :
    probitChoiceProb 0 r₁ r₂ = if r₂ ≤ r₁ then 1 else 0 := by
  simp [probitChoiceProb]

section Responses

variable {Ω Y : Type*}

/-- Latent-variable representation of the decision-maker's binary pairwise comparison response
`r_λ(y₁, y₂) ∈ {true, false}` on `Ω × ℝ`, where `true` denotes preferring `y₁` over `y₂` and
`false` denotes preferring `y₂` over `y₁`. -/
noncomputable def probitResponse (g : Y → Ω → ℝ) (lam : ℝ) (y₁ y₂ : Y) (ωz : Ω × ℝ) : Bool :=
  decide (Real.sqrt 2 * lam * ωz.2 ≤ g y₁ ωz.1 - g y₂ ωz.1)

theorem probitResponse_def (g : Y → Ω → ℝ) (lam : ℝ) (y₁ y₂ : Y) (ωz : Ω × ℝ) :
    probitResponse g lam y₁ y₂ ωz = decide (Real.sqrt 2 * lam * ωz.2 ≤ g y₁ ωz.1 - g y₂ ωz.1) := by
  unfold probitResponse
  rfl

@[simp]
theorem probitResponse_eq_true_iff (g : Y → Ω → ℝ) (lam : ℝ) (y₁ y₂ : Y) (ωz : Ω × ℝ) :
    probitResponse g lam y₁ y₂ ωz = true ↔ Real.sqrt 2 * lam * ωz.2 ≤ g y₁ ωz.1 - g y₂ ωz.1 := by
  simp [probitResponse_def]

@[simp]
theorem probitResponse_eq_false_iff (g : Y → Ω → ℝ) (lam : ℝ) (y₁ y₂ : Y) (ωz : Ω × ℝ) :
    probitResponse g lam y₁ y₂ ωz = false ↔ g y₁ ωz.1 - g y₂ ωz.1 < Real.sqrt 2 * lam * ωz.2 := by
  simp [probitResponse_def]

/-- The utility `g(y_{r_λ(y₁, y₂)})` of the outcome vector chosen by the decision-maker. -/
noncomputable def selectedUtility (g : Y → Ω → ℝ) (lam : ℝ) (y₁ y₂ : Y) (ωz : Ω × ℝ) : ℝ :=
  if probitResponse g lam y₁ y₂ ωz then g y₁ ωz.1 else g y₂ ωz.1

theorem selectedUtility_def (g : Y → Ω → ℝ) (lam : ℝ) (y₁ y₂ : Y) (ωz : Ω × ℝ) :
    selectedUtility g lam y₁ y₂ ωz =
      if probitResponse g lam y₁ y₂ ωz then g y₁ ωz.1 else g y₂ ωz.1 := by
  unfold selectedUtility
  rfl

@[simp]
theorem selectedUtility_zero (g : Y → Ω → ℝ) (y₁ y₂ : Y) (ωz : Ω × ℝ) :
    selectedUtility g 0 y₁ y₂ ωz = max (g y₁ ωz.1) (g y₂ ωz.1) := by
  rw [selectedUtility_def]
  by_cases h : g y₂ ωz.1 ≤ g y₁ ωz.1
  · have hr : probitResponse g 0 y₁ y₂ ωz = true := by
      rw [probitResponse_eq_true_iff]
      linarith
    simp [hr, max_eq_left h]
  · push Not at h
    have hr : probitResponse g 0 y₁ y₂ ωz = false := by
      rw [probitResponse_eq_false_iff]
      linarith
    simp [hr, max_eq_right h.le]

end Responses

section Processes

variable {Ω Y : Type*} [MeasurableSpace Ω]

/-- Expected Utility of the Best Option `EUBO_λ(y₁, y₂) = E[g(y_{r_λ(y₁, y₂)})]` under posterior
utility law `P` and probit comparison noise `λ`. -/
noncomputable def eubo (P : Measure Ω) (g : Y → Ω → ℝ) (lam : ℝ) (y₁ y₂ : Y) : ℝ :=
  ∫ ωz, selectedUtility g lam y₁ y₂ ωz ∂(P.prod (gaussianReal 0 1))

theorem eubo_def (P : Measure Ω) (g : Y → Ω → ℝ) (lam : ℝ) (y₁ y₂ : Y) :
    eubo P g lam y₁ y₂ =
      ∫ ωz, selectedUtility g lam y₁ y₂ ωz ∂(P.prod (gaussianReal 0 1)) := by
  unfold eubo
  rfl

/-- Under noiseless comparisons (`λ = 0`), `EUBO_0(y₁, y₂) = E[max {g(y₁), g(y₂)}]`. -/
theorem eubo_zero_eq (P : Measure Ω) {g : Y → Ω → ℝ} {y₁ y₂ : Y}
    (hg₁ : AEStronglyMeasurable (g y₁) P) (hg₂ : AEStronglyMeasurable (g y₂) P) :
    eubo P g 0 y₁ y₂ = ∫ ω, max (g y₁ ω) (g y₂ ω) ∂P := by
  rw [eubo_def]
  simp_rw [selectedUtility_zero]
  have hmap : ((P.prod (gaussianReal 0 1)).map Prod.fst) = P := by
    rw [← Measure.fst, Measure.fst_prod]
  have hmeas : AEStronglyMeasurable (fun ω ↦ max (g y₁ ω) (g y₂ ω))
      ((P.prod (gaussianReal 0 1)).map Prod.fst) := by
    rw [hmap]
    exact hg₁.sup hg₂
  have h1 : ∫ ωz, max (g y₁ ωz.1) (g y₂ ωz.1) ∂(P.prod (gaussianReal 0 1)) =
      ∫ ω, max (g y₁ ω) (g y₂ ω) ∂((P.prod (gaussianReal 0 1)).map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable hmeas).symm
  rwa [hmap] at h1

/-- Conditional expected posterior utility `E[g(y) | r_λ(y₁, y₂) = b]` given the binary comparison
outcome `b ∈ {true, false}` for query `(y₁, y₂)`. -/
noncomputable def condExpectedUtility (P : Measure Ω) (g : Y → Ω → ℝ) (lam : ℝ)
    (y₁ y₂ : Y) (b : Bool) (y : Y) : ℝ :=
  ((P.prod (gaussianReal 0 1)).real {ωz | probitResponse g lam y₁ y₂ ωz = b})⁻¹ *
    ∫ ωz in {ωz | probitResponse g lam y₁ y₂ ωz = b},
      g y ωz.1 ∂(P.prod (gaussianReal 0 1))

theorem condExpectedUtility_def (P : Measure Ω) (g : Y → Ω → ℝ) (lam : ℝ)
    (y₁ y₂ : Y) (b : Bool) (y : Y) :
    condExpectedUtility P g lam y₁ y₂ b y =
      ((P.prod (gaussianReal 0 1)).real {ωz | probitResponse g lam y₁ y₂ ωz = b})⁻¹ *
        ∫ ωz in {ωz | probitResponse g lam y₁ y₂ ωz = b},
          g y ωz.1 ∂(P.prod (gaussianReal 0 1)) := by
  unfold condExpectedUtility
  rfl

/-- One-step lookahead expected maximum utility
`W_λ(y₁, y₂) = E[sup_{y ∈ S} E[g(y) | (y₁, y₂, r_λ(y₁, y₂))]]`. -/
noncomputable def lookaheadValue (P : Measure Ω) (g : Y → Ω → ℝ) (lam : ℝ)
    (𝒮 : Set Y) (y₁ y₂ : Y) : ℝ :=
  ∑ b : Bool,
    (P.prod (gaussianReal 0 1)).real {ωz | probitResponse g lam y₁ y₂ ωz = b} *
      sSup ((condExpectedUtility P g lam y₁ y₂ b) '' 𝒮)

theorem lookaheadValue_def (P : Measure Ω) (g : Y → Ω → ℝ) (lam : ℝ)
    (𝒮 : Set Y) (y₁ y₂ : Y) :
    lookaheadValue P g lam 𝒮 y₁ y₂ =
      ∑ b : Bool,
        (P.prod (gaussianReal 0 1)).real {ωz | probitResponse g lam y₁ y₂ ωz = b} *
          sSup ((condExpectedUtility P g lam y₁ y₂ b) '' 𝒮) := by
  unfold lookaheadValue
  rfl

/-- One-step knowledge-gradient value of information
`V_λ(y₁, y₂) = W_λ(y₁, y₂) - sup_{y ∈ S} E[g(y)]`. -/
noncomputable def valueOfInfo (P : Measure Ω) (g : Y → Ω → ℝ) (lam : ℝ)
    (𝒮 : Set Y) (y₁ y₂ : Y) : ℝ :=
  lookaheadValue P g lam 𝒮 y₁ y₂ - sSup ((fun y ↦ ∫ ω, g y ω ∂P) '' 𝒮)

theorem valueOfInfo_def (P : Measure Ω) (g : Y → Ω → ℝ) (lam : ℝ)
    (𝒮 : Set Y) (y₁ y₂ : Y) :
    valueOfInfo P g lam 𝒮 y₁ y₂ =
      lookaheadValue P g lam 𝒮 y₁ y₂ - sSup ((fun y ↦ ∫ ω, g y ω ∂P) '' 𝒮) := by
  unfold valueOfInfo
  rfl

end Processes

/-- Set of global maximizers `argmax_{x ∈ S} f(x)` of a real-valued function `f` on `S`. -/
def argmaxSet {α : Type*} (f : α → ℝ) (S : Set α) : Set α :=
  {x ∈ S | IsMaxOn f S x}

theorem mem_argmaxSet_iff {α : Type*} {f : α → ℝ} {S : Set α} {x : α} :
    x ∈ argmaxSet f S ↔ x ∈ S ∧ IsMaxOn f S x := by
  unfold argmaxSet
  exact Iff.rfl

/-- Closed-form analytic expression for `EUBO_0(y₁, y₂)` under a Gaussian posterior with means
`μ₁, μ₂` and difference standard deviation `σ ≥ 0`:
`Δ Φ(Δ / σ) + σ φ(Δ / σ) + μ₂` for `σ > 0`, and `max μ₁ μ₂` for `σ ≤ 0`. -/
noncomputable def analyticEUBO (μ₁ μ₂ σ : ℝ) : ℝ :=
  μ₂ + expectedImprovement 0 (-(μ₁ - μ₂)) σ

theorem analyticEUBO_def (μ₁ μ₂ σ : ℝ) :
    analyticEUBO μ₁ μ₂ σ = μ₂ + expectedImprovement 0 (-(μ₁ - μ₂)) σ := by
  unfold analyticEUBO
  rfl

end Papers.arxiv_2203_11382
