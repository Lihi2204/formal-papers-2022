module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhang, Marcos M. Vasconcelos, "Robust
   remote estimation over the collision channel in the presence of an intelligent jammer",
   arXiv:2204.00148 (v1), https://arxiv.org/abs/2204.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_00148.AgnosticSaddlePoint

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Reactive Jammer Game, First-Order Nash Equilibria, and Partial Gradients (`arXiv:2204.00148v1`)

Formalization of Section IV (up to Section IV-A, `main.tex:756-1080`) and Erratum 2 of Xu Zhang and
Marcos M. Vasconcelos, *"Robust remote estimation over the collision channel in the presence of an
intelligent jammer"* (`arXiv:2204.00148v1`).

## Main declarations

- `Papers.arxiv_2204_00148.txCost`, `Papers.arxiv_2204_00148.idleCost`,
  `Papers.arxiv_2204_00148.reactiveThresholdPolicy`: optimal sensor transmission policy
  `γ⋆_{η,φ}(x)` for a reactive jammer `θ = (α, β) ∈ [0, 1]²` and estimator `x̂ = (x̂₀, x̂₁) ∈ ℝ²`.
- `Papers.arxiv_2204_00148.reactiveThresholdPolicy_optimal`,
  `Papers.arxiv_2204_00148.reactiveThresholdPolicy_optimal_general`: Proposition 2
  (`prop: best_threshold_reactive`).
- `Papers.arxiv_2204_00148.reactiveReducedObj`,
  `Papers.arxiv_2204_00148.concaveOn_reactiveReducedObj_theta`: reduced minimax objective
  `J̃(x̂, θ)` (`eq:cost_reactive_new`) and its concavity in `θ ∈ [0, 1]²`.
- `Papers.arxiv_2204_00148.IsEpsFNE`, `Papers.arxiv_2204_00148.forall_box_le_iff_vertices`:
  approximate First-Order Nash Equilibrium (`ε`-FNE, `eq:FNEcond`, `eq:LP_condition`) and the
  4-vertex polytope equivalence (`main.tex:997-1017`).
- `Papers.arxiv_2204_00148.reactiveGradX`, `Papers.arxiv_2204_00148.reactiveGradTheta`,
  `Papers.arxiv_2204_00148.IsNonDegenerateSwitch`,
  `Papers.arxiv_2204_00148.hasFDerivAt_reactiveReducedObj_xHat`,
  `Papers.arxiv_2204_00148.hasFDerivAt_reactiveReducedObj_theta`: Proposition 3
  (`eq:gradient_x_hat`, `eq:gradient_theta`) under the exact non-degeneracy locus guard.
- `Papers.arxiv_2204_00148.erratum2_not_differentiable_xHat`,
  `Papers.arxiv_2204_00148.erratum2_not_differentiable_theta`: counterexamples on `N(0, 1)` where
  `J̃(x̂, θ)` fails to be differentiable in `x̂` and in `θ` when the switching quadratic vanishes.

## Source correspondence

- `main.tex:792-843` (`prop: best_threshold_reactive`, `eq:cost_reactive`).
- `main.tex:885-913` (`eq:cost_reactive_new`, `eq:game`, `eq:FNEcond`, `eq:LP_condition`).
- `main.tex:940-981` (`eq:gradient_x_hat`, `eq:gradient_theta`).
- `main.tex:997-1017`: 4-vertex LP characterization of `eq:LP_condition`.

## Formalization Notes

- **Erratum 2 (`main.tex:940-943`)**: Proposition 3 claims unconditionally that `J̃(x̂, θ)` is
  differentiable in `x̂` and `θ` everywhere on `ℝ² × [0, 1]²`. When the switching polynomial
  `w(x)` vanishes identically (`θ.2 = 1`, `(θ.2 - θ.1) x̂₁ = (1 - θ.1) x̂₀`, and
  `(θ.2 - θ.1) x̂₁² - (1 - θ.1) x̂₀² + c + (θ.1 - θ.2) d = 0`), `J̃` has directional kinks on
  `N(0, 1)`: at `c = d = 1, x̂ = (0, 0), θ = (0, 1)` (`erratum2_not_differentiable_xHat`), and at
  `c = 1, d = 2, x̂ = (0, 0), θ = (1/2, 1)` (`erratum2_not_differentiable_theta`).
-/

public section

namespace Papers.arxiv_2204_00148

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Optimal Reactive Threshold Policy (`prop: best_threshold_reactive`) -/

/-- Expected cost incurred when the sensor transmits (`U = 1`) under reactive jammer
`θ = (α, β)` and estimator symbols `x̂ = (x̂₀, x̂₁)`. -/
def txCost (c d : ℝ) (xHat θ : ℝ × ℝ) (x : ℝ) : ℝ :=
  θ.2 * (x - xHat.2) ^ 2 + c - d * θ.2

theorem txCost_def (c d : ℝ) (xHat θ : ℝ × ℝ) (x : ℝ) :
    txCost c d xHat θ x = θ.2 * (x - xHat.2) ^ 2 + c - d * θ.2 := by
  unfold txCost; rfl

/-- Expected cost incurred when the sensor remains silent (`U = 0`) under reactive jammer
`θ = (α, β)` and estimator symbols `x̂ = (x̂₀, x̂₁)`. -/
def idleCost (d : ℝ) (xHat θ : ℝ × ℝ) (x : ℝ) : ℝ :=
  θ.1 * (x - xHat.2) ^ 2 + (1 - θ.1) * (x - xHat.1) ^ 2 - d * θ.1

theorem idleCost_def (d : ℝ) (xHat θ : ℝ × ℝ) (x : ℝ) :
    idleCost d xHat θ x =
      θ.1 * (x - xHat.2) ^ 2 + (1 - θ.1) * (x - xHat.1) ^ 2 - d * θ.1 := by
  unfold idleCost; rfl

/-- Switching polynomial `w(x) = txCost c d xHat θ x - idleCost d xHat θ x` (`main.tex:1363`). -/
def reactiveSwitchPoly (c d : ℝ) (xHat θ : ℝ × ℝ) (x : ℝ) : ℝ :=
  txCost c d xHat θ x - idleCost d xHat θ x

lemma reactiveSwitchPoly_expand (c d : ℝ) (xHat θ : ℝ × ℝ) (x : ℝ) :
    reactiveSwitchPoly c d xHat θ x =
      (θ.2 - 1) * x ^ 2 -
        2 * ((θ.2 - θ.1) * xHat.2 - (1 - θ.1) * xHat.1) * x +
        ((θ.2 - θ.1) * xHat.2 ^ 2 - (1 - θ.1) * xHat.1 ^ 2 + c + (θ.1 - θ.2) * d) := by
  unfold reactiveSwitchPoly txCost idleCost
  ring

/-- Optimal reactive threshold transmission policy `γ⋆_{η,φ}(x)` (`prop: best_threshold_reactive`):
transmits (`1`) iff `txCost c d xHat θ x ≤ idleCost d xHat θ x`. -/
noncomputable def reactiveThresholdPolicy (c d : ℝ) (xHat θ : ℝ × ℝ) : SensorPolicy where
  toFun := fun x ↦ if txCost c d xHat θ x ≤ idleCost d xHat θ x then 1 else 0
  measurable_toFun := by
    have hm1 : Measurable (txCost c d xHat θ) := by
      unfold txCost
      fun_prop
    have hm2 : Measurable (idleCost d xHat θ) := by
      unfold idleCost
      fun_prop
    exact Measurable.ite (measurableSet_le hm1 hm2) measurable_const measurable_const
  mem_Icc := fun x ↦ by
    split_ifs <;> simp

@[simp]
lemma reactiveThresholdPolicy_apply (c d : ℝ) (xHat θ : ℝ × ℝ) (x : ℝ) :
    reactiveThresholdPolicy c d xHat θ x =
      if txCost c d xHat θ x ≤ idleCost d xHat θ x then 1 else 0 := by
  unfold reactiveThresholdPolicy
  rfl

private lemma pointwise_min_reactiveThreshold (c d : ℝ) (xHat θ : ℝ × ℝ) (x : ℝ) :
    reactiveThresholdPolicy c d xHat θ x * txCost c d xHat θ x +
      (1 - reactiveThresholdPolicy c d xHat θ x) * idleCost d xHat θ x =
      min (txCost c d xHat θ x) (idleCost d xHat θ x) := by
  rw [reactiveThresholdPolicy_apply]
  split_ifs with h
  · simp [min_eq_left h]
  · have hlt : idleCost d xHat θ x ≤ txCost c d xHat θ x := (not_le.mp h).le
    simp [min_eq_right hlt]

private lemma min_le_reactive_comb {A B γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    min A B ≤ γ * A + (1 - γ) * B := by
  have hminA : min A B ≤ A := min_le_left A B
  have hminB : min A B ≤ B := min_le_right A B
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr h1
  nlinarith

private lemma integrable_sub_sq_of_sq' {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (a : ℝ) :
    Integrable (fun x : ℝ ↦ (x - a) ^ 2) μX := by
  have hX1 : Integrable (fun x : ℝ ↦ x) μX := by
    have hdom : Integrable (fun x : ℝ ↦ 1 + x ^ 2) μX := (integrable_const (1 : ℝ)).add hX2
    refine hdom.mono' measurable_id.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg x, sq_abs x]
  exact (((hX2.add (hX1.const_mul (-2 * a))).add (integrable_const (a ^ 2))).congr
    (.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring))

private lemma integrable_txCost {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (c d : ℝ) (xHat θ : ℝ × ℝ) :
    Integrable (txCost c d xHat θ) μX := by
  unfold txCost
  exact (((integrable_sub_sq_of_sq' hX2 xHat.2).const_mul θ.2).add
    (integrable_const c)).sub (integrable_const (d * θ.2))

private lemma integrable_idleCost {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (d : ℝ) (xHat θ : ℝ × ℝ) :
    Integrable (idleCost d xHat θ) μX := by
  unfold idleCost
  exact (((integrable_sub_sq_of_sq' hX2 xHat.2).const_mul θ.1).add
    ((integrable_sub_sq_of_sq' hX2 xHat.1).const_mul (1 - θ.1))).sub
    (integrable_const (d * θ.1))

private lemma integrable_reactive_integrand {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (c d : ℝ) (γ : SensorPolicy) (xHat θ : ℝ × ℝ) :
    Integrable (fun x : ℝ ↦
      γ x * txCost c d xHat θ x + (1 - γ x) * idleCost d xHat θ x) μX := by
  have htx := integrable_txCost hX2 c d xHat θ
  have hid := integrable_idleCost hX2 d xHat θ
  have h1 : Integrable (fun x : ℝ ↦ γ x * txCost c d xHat θ x) μX := by
    refine htx.norm.mono' (γ.measurable.aestronglyMeasurable.mul htx.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (γ.nonneg x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (γ.le_one x)
  have h2 : Integrable (fun x : ℝ ↦ (1 - γ x) * idleCost d xHat θ x) μX := by
    refine hid.norm.mono'
      (((measurable_const.sub γ.measurable).aestronglyMeasurable).mul hid.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (γ.le_one x))]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 (γ.nonneg x))
  exact h1.add h2

/-- **Proposition 2 (`prop: best_threshold_reactive`)**: for a fixed reactive jammer policy
`θ = (α, β) ∈ [0, 1]²` and estimator `x̂ = (x̂₀, x̂₁) ∈ ℝ²`, `reactiveThresholdPolicy c d xHat θ`
minimizes `objective` over all admissible sensor policies `γ`. -/
theorem reactiveThresholdPolicy_optimal {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (c d : ℝ) (γ : SensorPolicy) (xHat θ : ℝ × ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) :
    objective μX c d (reactiveThresholdPolicy c d xHat θ) (EstimatorPolicy xHat)
        (reactiveJammer θ hθ) ≤
      objective μX c d γ (EstimatorPolicy xHat) (reactiveJammer θ hθ) := by
  rw [objective_eq_integral_reactive _ xHat θ hθ hX2,
    objective_eq_integral_reactive _ xHat θ hθ hX2]
  refine integral_mono
    (integrable_reactive_integrand hX2 c d (reactiveThresholdPolicy c d xHat θ) xHat θ)
    (integrable_reactive_integrand hX2 c d γ xHat θ) fun x ↦ ?_
  dsimp only
  change reactiveThresholdPolicy c d xHat θ x * txCost c d xHat θ x +
      (1 - reactiveThresholdPolicy c d xHat θ x) * idleCost d xHat θ x ≤
    γ x * txCost c d xHat θ x + (1 - γ x) * idleCost d xHat θ x
  rw [pointwise_min_reactiveThreshold]
  exact min_le_reactive_comb (γ.nonneg x) (γ.le_one x)

/-- General-estimator counterpart of Proposition 2 (`prop: best_threshold_reactive`). -/
theorem reactiveThresholdPolicy_optimal_general {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (c d : ℝ) (γ : SensorPolicy) (η : GeneralEstimator) (θ : ℝ × ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX)
    (hη2 : Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) μX) :
    objective μX c d (reactiveThresholdPolicy c d (η.xHat₀, η.xHat₁) θ)
        (EstimatorPolicy (η.xHat₀, η.xHat₁)) (reactiveJammer θ hθ) ≤
      objective μX c d γ η (reactiveJammer θ hθ) :=
  (reactiveThresholdPolicy_optimal c d γ (η.xHat₀, η.xHat₁) θ hθ hX2).trans
    (objective_estimatorPolicy_le_general γ η (reactiveJammer θ hθ) hX2 hη2)

/-! ### Reduced Reactive Objective (`eq:cost_reactive_new`) and Concavity in `θ` -/

/-- Reduced minimax objective `J̃(x̂, θ) = E[min {txCost, idleCost}]` (`eq:cost_reactive_new`). -/
noncomputable def reactiveReducedObj (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) : ℝ :=
  ∫ x : ℝ, min (txCost c d xHat θ x) (idleCost d xHat θ x) ∂(sourceMeasure f)

theorem reactiveReducedObj_def (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) :
    reactiveReducedObj f c d xHat θ =
      ∫ x : ℝ, min (txCost c d xHat θ x) (idleCost d xHat θ x) ∂(sourceMeasure f) := by
  unfold reactiveReducedObj
  rfl

/-- `objective` evaluated at `(reactiveThresholdPolicy c d xHat θ, EstimatorPolicy xHat,
reactiveJammer θ hθ)` equals `reactiveReducedObj f c d xHat θ`. -/
theorem objective_reactiveThreshold_eq {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (c d : ℝ) (xHat θ : ℝ × ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    objective (sourceMeasure f) c d (reactiveThresholdPolicy c d xHat θ) (EstimatorPolicy xHat)
        (reactiveJammer θ hθ) =
      reactiveReducedObj f c d xHat θ := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  rw [objective_eq_integral_reactive _ xHat θ hθ hX2, reactiveReducedObj_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  change reactiveThresholdPolicy c d xHat θ x * txCost c d xHat θ x +
      (1 - reactiveThresholdPolicy c d xHat θ x) * idleCost d xHat θ x =
    min (txCost c d xHat θ x) (idleCost d xHat θ x)
  exact pointwise_min_reactiveThreshold c d xHat θ x

/-- Concavity of `θ ↦ J̃(x̂, θ)` on `[0, 1]²` for fixed `x̂ ∈ ℝ²` (`main.tex:890`). -/
theorem concaveOn_reactiveReducedObj_theta {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (c d : ℝ) (xHat : ℝ × ℝ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun θ ↦ reactiveReducedObj f c d xHat θ) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  refine ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [reactiveReducedObj_def, smul_eq_mul]
  have hint : ∀ ψ : ℝ × ℝ,
      Integrable (fun x : ℝ ↦ min (txCost c d xHat ψ x) (idleCost d xHat ψ x))
        (sourceMeasure f) := fun ψ ↦
    (integrable_txCost hX2 c d xHat ψ).inf (integrable_idleCost hX2 d xHat ψ)
  have hpt : ∀ x : ℝ,
      a * min (txCost c d xHat θ₁ x) (idleCost d xHat θ₁ x) +
        b * min (txCost c d xHat θ₂ x) (idleCost d xHat θ₂ x) ≤
        min (txCost c d xHat (a • θ₁ + b • θ₂) x)
          (idleCost d xHat (a • θ₁ + b • θ₂) x) := fun x ↦ by
    have htx_aff : a * txCost c d xHat θ₁ x + b * txCost c d xHat θ₂ x =
        txCost c d xHat (a • θ₁ + b • θ₂) x := by
      unfold txCost
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      calc
        a * (θ₁.2 * (x - xHat.2) ^ 2 + c - d * θ₁.2) +
            b * (θ₂.2 * (x - xHat.2) ^ 2 + c - d * θ₂.2)
            = (a * θ₁.2 + b * θ₂.2) * (x - xHat.2) ^ 2 + (a + b) * c -
                d * (a * θ₁.2 + b * θ₂.2) := by ring
        _ = (a * θ₁.2 + b * θ₂.2) * (x - xHat.2) ^ 2 + c -
              d * (a * θ₁.2 + b * θ₂.2) := by rw [hab, one_mul]
    have hid_aff : a * idleCost d xHat θ₁ x + b * idleCost d xHat θ₂ x =
        idleCost d xHat (a • θ₁ + b • θ₂) x := by
      unfold idleCost
      simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      calc
        a * (θ₁.1 * (x - xHat.2) ^ 2 + (1 - θ₁.1) * (x - xHat.1) ^ 2 - d * θ₁.1) +
            b * (θ₂.1 * (x - xHat.2) ^ 2 + (1 - θ₂.1) * (x - xHat.1) ^ 2 - d * θ₂.1)
            = (a * θ₁.1 + b * θ₂.1) * (x - xHat.2) ^ 2 +
                (a + b - (a * θ₁.1 + b * θ₂.1)) * (x - xHat.1) ^ 2 -
                d * (a * θ₁.1 + b * θ₂.1) := by ring
        _ = (a * θ₁.1 + b * θ₂.1) * (x - xHat.2) ^ 2 +
              (1 - (a * θ₁.1 + b * θ₂.1)) * (x - xHat.1) ^ 2 -
              d * (a * θ₁.1 + b * θ₂.1) := by rw [hab]
    have h1 : a * min (txCost c d xHat θ₁ x) (idleCost d xHat θ₁ x) +
        b * min (txCost c d xHat θ₂ x) (idleCost d xHat θ₂ x) ≤
        txCost c d xHat (a • θ₁ + b • θ₂) x := by
      have hm1 := mul_le_mul_of_nonneg_left
        (min_le_left (txCost c d xHat θ₁ x) (idleCost d xHat θ₁ x)) ha
      have hm2 := mul_le_mul_of_nonneg_left
        (min_le_left (txCost c d xHat θ₂ x) (idleCost d xHat θ₂ x)) hb
      linarith
    have h2 : a * min (txCost c d xHat θ₁ x) (idleCost d xHat θ₁ x) +
        b * min (txCost c d xHat θ₂ x) (idleCost d xHat θ₂ x) ≤
        idleCost d xHat (a • θ₁ + b • θ₂) x := by
      have hm1 := mul_le_mul_of_nonneg_left
        (min_le_right (txCost c d xHat θ₁ x) (idleCost d xHat θ₁ x)) ha
      have hm2 := mul_le_mul_of_nonneg_left
        (min_le_right (txCost c d xHat θ₂ x) (idleCost d xHat θ₂ x)) hb
      linarith
    exact le_min h1 h2
  have hadd := integral_add ((hint θ₁).const_mul a) ((hint θ₂).const_mul b)
  simp only [integral_const_mul] at hadd
  rw [← hadd]
  exact integral_mono (((hint θ₁).const_mul a).add ((hint θ₂).const_mul b))
    (hint (a • θ₁ + b • θ₂)) hpt

/-! ### Approximate First-Order Nash Equilibria (`eq:FNEcond`, `eq:LP_condition`) -/

/-- Approximate First-Order Nash Equilibrium (`ε`-FNE, `eq:FNEcond`, `eq:LP_condition`):
`(x̂⋆, θ⋆) ∈ ℝ² × [0, 1]²` is an `ε`-FNE if `J̃` is differentiable in `x̂` and `θ` at `(x̂⋆, θ⋆)`,
`‖∇_{x̂} J̃(x̂⋆, θ⋆)‖₂ ≤ ε` (in the canonical Euclidean `L²` norm on `EuclideanSpace ℝ (Fin 2)`),
and `⟨∇_θ J̃(x̂⋆, θ⋆), θ - θ⋆⟩ ≤ ε` for all `θ ∈ [0, 1]²`. -/
def IsEpsFNE (f : ℝ → ℝ) (c d eps : ℝ) (xHatStar θStar : ℝ × ℝ) : Prop :=
  θStar ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
    ∃ (gx gθ : (ℝ × ℝ) →L[ℝ] ℝ),
      HasFDerivAt (fun xHat ↦ reactiveReducedObj f c d xHat θStar) gx xHatStar ∧
      HasFDerivAt (fun θ ↦ reactiveReducedObj f c d xHatStar θ) gθ θStar ∧
      ‖(WithLp.toLp 2 ![gx (1, 0), gx (0, 1)] : EuclideanSpace ℝ (Fin 2))‖ ≤ eps ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, gθ (θ - θStar) ≤ eps

theorem isEpsFNE_iff (f : ℝ → ℝ) (c d eps : ℝ) (xHatStar θStar : ℝ × ℝ) :
    IsEpsFNE f c d eps xHatStar θStar ↔
      θStar ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
        ∃ (gx gθ : (ℝ × ℝ) →L[ℝ] ℝ),
          HasFDerivAt (fun xHat ↦ reactiveReducedObj f c d xHat θStar) gx xHatStar ∧
          HasFDerivAt (fun θ ↦ reactiveReducedObj f c d xHatStar θ) gθ θStar ∧
          ‖(WithLp.toLp 2 ![gx (1, 0), gx (0, 1)] : EuclideanSpace ℝ (Fin 2))‖ ≤ eps ∧
          ∀ θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, gθ (θ - θStar) ≤ eps := by
  unfold IsEpsFNE; rfl

/-- Linearized jammer improvement functional `C_{θ⋆}(θ) = ⟨∇_θ J̃(x̂⋆, θ⋆), θ - θ⋆⟩`
(`main.tex:1000`). -/
def reactiveLinearizedGap (gθ : (ℝ × ℝ) →L[ℝ] ℝ) (θStar θ : ℝ × ℝ) : ℝ :=
  gθ (θ - θStar)

/-- 4-vertex polytope equivalence for `eq:LP_condition` (`main.tex:997-1017`): a linear functional
`gθ(θ - θ⋆)` is `≤ ε` on `[0, 1]²` iff it is `≤ ε` at the four vertices
`{(0, 0), (0, 1), (1, 0), (1, 1)}`. -/
theorem forall_box_le_iff_vertices (gθ : (ℝ × ℝ) →L[ℝ] ℝ) (θStar : ℝ × ℝ) (eps : ℝ) :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      reactiveLinearizedGap gθ θStar θ ≤ eps) ↔
      reactiveLinearizedGap gθ θStar (0, 0) ≤ eps ∧
      reactiveLinearizedGap gθ θStar (0, 1) ≤ eps ∧
      reactiveLinearizedGap gθ θStar (1, 0) ≤ eps ∧
      reactiveLinearizedGap gθ θStar (1, 1) ≤ eps := by
  constructor
  · intro h
    refine ⟨h (0, 0) ?_, h (0, 1) ?_, h (1, 0) ?_, h (1, 1) ?_⟩ <;> simp
  · rintro ⟨h00, h01, h10, h11⟩ ⟨α, β⟩ ⟨hα, hβ⟩
    unfold reactiveLinearizedGap at h00 h01 h10 h11 ⊢
    have hcomb : (α, β) - θStar =
        ((1 - α) * (1 - β)) • ((0, 0) - θStar) +
        ((1 - α) * β) • ((0, 1) - θStar) +
        (α * (1 - β)) • ((1, 0) - θStar) +
        (α * β) • ((1, 1) - θStar) := by
      ext <;> simp <;> ring
    rw [hcomb, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    have hw00 : 0 ≤ (1 - α) * (1 - β) := mul_nonneg (sub_nonneg.mpr hα.2) (sub_nonneg.mpr hβ.2)
    have hw01 : 0 ≤ (1 - α) * β := mul_nonneg (sub_nonneg.mpr hα.2) hβ.1
    have hw10 : 0 ≤ α * (1 - β) := mul_nonneg hα.1 (sub_nonneg.mpr hβ.2)
    have hw11 : 0 ≤ α * β := mul_nonneg hα.1 hβ.1
    have hwsum : (1 - α) * (1 - β) + (1 - α) * β + α * (1 - β) + α * β = 1 := by ring
    have hsum_le :
        (1 - α) * (1 - β) * gθ ((0, 0) - θStar) +
        (1 - α) * β * gθ ((0, 1) - θStar) +
        α * (1 - β) * gθ ((1, 0) - θStar) +
        α * β * gθ ((1, 1) - θStar) ≤
        ((1 - α) * (1 - β) + (1 - α) * β + α * (1 - β) + α * β) * eps := by
      have m1 := mul_le_mul_of_nonneg_left h00 hw00
      have m2 := mul_le_mul_of_nonneg_left h01 hw01
      have m3 := mul_le_mul_of_nonneg_left h10 hw10
      have m4 := mul_le_mul_of_nonneg_left h11 hw11
      linarith
    rwa [hwsum, one_mul] at hsum_le

/-! ### Partial Gradients of `J̃(x̂, θ)` (`eq:gradient_x_hat`, `eq:gradient_theta`) -/

/-- Closed-form partial gradient `∇_{x̂} J̃(x̂, θ)` (`eq:gradient_x_hat`). -/
noncomputable def reactiveGradX (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) : ℝ × ℝ :=
  (-2 * (1 - θ.1) *
      ∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) * (x - xHat.1) ∂(sourceMeasure f),
    -2 * θ.2 *
        ∫ x : ℝ, reactiveThresholdPolicy c d xHat θ x * (x - xHat.2) ∂(sourceMeasure f) -
      2 * θ.1 *
        ∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) * (x - xHat.2) ∂(sourceMeasure f))

theorem reactiveGradX_def (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) :
    reactiveGradX f c d xHat θ =
      (-2 * (1 - θ.1) *
          ∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) * (x - xHat.1) ∂(sourceMeasure f),
        -2 * θ.2 *
            ∫ x : ℝ, reactiveThresholdPolicy c d xHat θ x * (x - xHat.2) ∂(sourceMeasure f) -
          2 * θ.1 *
            ∫ x : ℝ,
              (1 - reactiveThresholdPolicy c d xHat θ x) * (x - xHat.2) ∂(sourceMeasure f)) := by
  unfold reactiveGradX; rfl

/-- Closed-form partial gradient `∇_θ J̃(x̂, θ)` (`eq:gradient_theta`). -/
noncomputable def reactiveGradTheta (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) : ℝ × ℝ :=
  (∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) *
      ((x - xHat.2) ^ 2 - (x - xHat.1) ^ 2 - d) ∂(sourceMeasure f),
    ∫ x : ℝ, reactiveThresholdPolicy c d xHat θ x *
      ((x - xHat.2) ^ 2 - d) ∂(sourceMeasure f))

theorem reactiveGradTheta_def (f : ℝ → ℝ) (c d : ℝ) (xHat θ : ℝ × ℝ) :
    reactiveGradTheta f c d xHat θ =
      (∫ x : ℝ, (1 - reactiveThresholdPolicy c d xHat θ x) *
          ((x - xHat.2) ^ 2 - (x - xHat.1) ^ 2 - d) ∂(sourceMeasure f),
        ∫ x : ℝ, reactiveThresholdPolicy c d xHat θ x *
          ((x - xHat.2) ^ 2 - d) ∂(sourceMeasure f)) := by
  unfold reactiveGradTheta; rfl

/-- Non-degeneracy predicate ensuring the switching quadratic `w(x)` (`reactiveSwitchPoly`) is not
identically zero on `ℝ`. -/
def IsNonDegenerateSwitch (c d : ℝ) (xHat θ : ℝ × ℝ) : Prop :=
  θ.2 ≠ 1 ∨
    (θ.2 - θ.1) * xHat.2 ≠ (1 - θ.1) * xHat.1 ∨
    (θ.2 - θ.1) * xHat.2 ^ 2 - (1 - θ.1) * xHat.1 ^ 2 + c + (θ.1 - θ.2) * d ≠ 0

theorem isNonDegenerateSwitch_iff (c d : ℝ) (xHat θ : ℝ × ℝ) :
    IsNonDegenerateSwitch c d xHat θ ↔
      θ.2 ≠ 1 ∨
        (θ.2 - θ.1) * xHat.2 ≠ (1 - θ.1) * xHat.1 ∨
        (θ.2 - θ.1) * xHat.2 ^ 2 - (1 - θ.1) * xHat.1 ^ 2 + c + (θ.1 - θ.2) * d ≠ 0 := by
  unfold IsNonDegenerateSwitch; rfl

private lemma quadratic_roots_subset (a b k : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ k ≠ 0) :
    ∃ s : Finset ℝ, {x : ℝ | a * x ^ 2 + b * x + k = 0} ⊆ (s : Set ℝ) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hk : k ≠ 0 := by rcases hne with h | h | h <;> simp_all
      refine ⟨∅, fun x hx ↦ ?_⟩
      dsimp only [mem_ofPred_eq] at hx
      rw [ha, hb] at hx
      simp [hk] at hx
    · refine ⟨{-k / b}, fun x hx ↦ ?_⟩
      dsimp only [mem_ofPred_eq] at hx
      rw [ha] at hx
      simp only [zero_mul, zero_add] at hx
      simp only [Finset.coe_singleton, mem_singleton_iff]
      rw [eq_div_iff hb]
      linarith
  · let disc : ℝ := max (b ^ 2 - 4 * a * k) 0
    let r : ℝ := √disc
    refine ⟨{(-b + r) / (2 * a), (-b - r) / (2 * a)}, fun x hx ↦ ?_⟩
    dsimp only [mem_ofPred_eq] at hx
    have hsq1 : (2 * a * x + b) ^ 2 = b ^ 2 - 4 * a * k := by
      calc
        (2 * a * x + b) ^ 2 = 4 * a * (a * x ^ 2 + b * x + k) + (b ^ 2 - 4 * a * k) := by ring
        _ = b ^ 2 - 4 * a * k := by rw [hx]; ring
    have hdisc_eq : disc = b ^ 2 - 4 * a * k := by
      dsimp only [disc]
      exact max_eq_left (by rw [← hsq1]; exact sq_nonneg _)
    have hsq2 : (2 * a * x + b) ^ 2 = r ^ 2 := by
      dsimp only [r]
      rw [Real.sq_sqrt (le_max_right _ _)]
      dsimp only [disc] at hdisc_eq
      rw [hdisc_eq, hsq1]
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h | h
    · left
      rw [eq_div_iff h2a]
      linarith
    · right
      rw [eq_div_iff h2a]
      linarith

/-- Under `IsNonDegenerateSwitch`, the switching boundary `{x | txCost = idleCost}` has
`sourceMeasure f`-measure zero. -/
lemma ae_reactiveSwitchPoly_ne_zero (f : ℝ → ℝ) {c d : ℝ} {xHat θ : ℝ × ℝ}
    (hnd : IsNonDegenerateSwitch c d xHat θ) :
    ∀ᵐ x : ℝ ∂(sourceMeasure f), reactiveSwitchPoly c d xHat θ x ≠ 0 := by
  have hns : NullSingletonClass (sourceMeasure f) := nullSingletonClass_sourceMeasure f
  let a : ℝ := θ.2 - 1
  let b : ℝ := -2 * ((θ.2 - θ.1) * xHat.2 - (1 - θ.1) * xHat.1)
  let k : ℝ := (θ.2 - θ.1) * xHat.2 ^ 2 - (1 - θ.1) * xHat.1 ^ 2 + c + (θ.1 - θ.2) * d
  have hne : a ≠ 0 ∨ b ≠ 0 ∨ k ≠ 0 := by
    rcases hnd with h1 | h2 | h3
    · left; dsimp only [a]; exact sub_ne_zero.mpr h1
    · right; left; dsimp only [b]; exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h2)
    · right; right; exact h3
  obtain ⟨s, hs⟩ := quadratic_roots_subset a b k hne
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ reactiveSwitchPoly c d xHat θ x ≠ 0} ⊆ (s : Set ℝ) := by
    intro x hx
    have h0 : reactiveSwitchPoly c d xHat θ x = 0 := not_not.mp hx
    rw [reactiveSwitchPoly_expand] at h0
    refine hs ?_
    change a * x ^ 2 + b * x + k = 0
    dsimp only [a, b, k]
    linarith
  exact measure_mono_null hsub (s.finite_toSet.measure_zero (sourceMeasure f))

/-- Continuous linear functional `(v₁, v₂) ↦ a * v₁ + b * v₂` on `ℝ × ℝ`. -/
def linForm2 (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ) + (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem linForm2_apply (a b : ℝ) (v : ℝ × ℝ) :
    linForm2 a b v = a * v.1 + b * v.2 := by
  simp [linForm2]

private lemma measurable_linForm2 {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x : ℝ ↦ linForm2 (a x) (b x)) := by
  have h1 : Measurable (fun x : ℝ ↦ a x • ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    ha.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2 : Measurable (fun x : ℝ ↦ b x • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    hb.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact h1.add h2

private lemma abs_min_sub_min_le (a b a₀ b₀ : ℝ) :
    |min a b - min a₀ b₀| ≤ |a - a₀| + |b - b₀| := by
  rw [abs_le]
  constructor
  · have ha : a₀ - |a - a₀| ≤ a := by linarith [neg_abs_le (a - a₀)]
    have hb : b₀ - |b - b₀| ≤ b := by linarith [neg_abs_le (b - b₀)]
    have h1 : min a₀ b₀ - (|a - a₀| + |b - b₀|) ≤ a := by
      linarith [min_le_left a₀ b₀, abs_nonneg (b - b₀)]
    have h2 : min a₀ b₀ - (|a - a₀| + |b - b₀|) ≤ b := by
      linarith [min_le_right a₀ b₀, abs_nonneg (a - a₀)]
    linarith [le_min h1 h2]
  · have ha : a ≤ a₀ + |a - a₀| := by linarith [le_abs_self (a - a₀)]
    have hb : b ≤ b₀ + |b - b₀| := by linarith [le_abs_self (b - b₀)]
    rcases le_total a₀ b₀ with h0 | h0
    · rw [min_eq_left h0]
      linarith [min_le_left a b, abs_nonneg (b - b₀)]
    · rw [min_eq_right h0]
      linarith [min_le_right a b, abs_nonneg (a - a₀)]

/-- **Proposition 3 (`eq:gradient_x_hat`)**: under `IsNonDegenerateSwitch c d xHat₀ θ₀`,
`xHat ↦ reactiveReducedObj f c d xHat θ₀` is Fréchet differentiable at `xHat₀` with gradient
`reactiveGradX f c d xHat₀ θ₀`. -/
theorem hasFDerivAt_reactiveReducedObj_xHat {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    {c d : ℝ} {xHat₀ θ₀ : ℝ × ℝ} (hnd : IsNonDegenerateSwitch c d xHat₀ θ₀) :
    HasFDerivAt (fun xHat ↦ reactiveReducedObj f c d xHat θ₀)
      (linForm2 (reactiveGradX f c d xHat₀ θ₀).1 (reactiveGradX f c d xHat₀ θ₀).2) xHat₀ := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  let F : (ℝ × ℝ) → ℝ → ℝ := fun xHat x ↦ min (txCost c d xHat θ₀ x) (idleCost d xHat θ₀ x)
  let F' : ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun x ↦
    if txCost c d xHat₀ θ₀ x ≤ idleCost d xHat₀ θ₀ x then
      linForm2 0 (-2 * θ₀.2 * (x - xHat₀.2))
    else
      linForm2 (-2 * (1 - θ₀.1) * (x - xHat₀.1)) (-2 * θ₀.1 * (x - xHat₀.2))
  let bound : ℝ → ℝ := fun x ↦
    (|θ₀.2| + |θ₀.1|) * (2 * |x - xHat₀.2| + 1) + |1 - θ₀.1| * (2 * |x - xHat₀.1| + 1)
  have hF_meas : ∀ xHat ∈ Metric.ball xHat₀ (1 : ℝ),
      AEStronglyMeasurable (F xHat) (sourceMeasure f) := fun xHat _ ↦
    ((integrable_txCost hX2 c d xHat θ₀).inf
      (integrable_idleCost hX2 d xHat θ₀)).aestronglyMeasurable
  have hF_int : Integrable (F xHat₀) (sourceMeasure f) :=
    (integrable_txCost hX2 c d xHat₀ θ₀).inf (integrable_idleCost hX2 d xHat₀ θ₀)
  have hF'_meas : AEStronglyMeasurable F' (sourceMeasure f) := by
    have hm_cond : MeasurableSet {x : ℝ | txCost c d xHat₀ θ₀ x ≤ idleCost d xHat₀ θ₀ x} := by
      have hm1 : Measurable (txCost c d xHat₀ θ₀) := by unfold txCost; fun_prop
      have hm2 : Measurable (idleCost d xHat₀ θ₀) := by unfold idleCost; fun_prop
      exact measurableSet_le hm1 hm2
    have hm1 : Measurable (fun x : ℝ ↦ linForm2 0 (-2 * θ₀.2 * (x - xHat₀.2))) :=
      measurable_linForm2 measurable_const (by fun_prop)
    have hm2 : Measurable (fun x : ℝ ↦
        linForm2 (-2 * (1 - θ₀.1) * (x - xHat₀.1)) (-2 * θ₀.1 * (x - xHat₀.2))) :=
      measurable_linForm2 (by fun_prop) (by fun_prop)
    exact (Measurable.ite hm_cond hm1 hm2).aestronglyMeasurable
  have h_lipsch : ∀ᵐ x ∂(sourceMeasure f),
      ∀ xHat ∈ Metric.ball xHat₀ (1 : ℝ), ‖F xHat x - F xHat₀ x‖ ≤ bound x * ‖xHat - xHat₀‖ := by
    refine .of_forall fun x xHat hxHat ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hxHat
    have hd1 : |xHat.1 - xHat₀.1| ≤ ‖xHat - xHat₀‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le (xHat - xHat₀)
    have hd2 : |xHat.2 - xHat₀.2| ≤ ‖xHat - xHat₀‖ := by
      rw [← Real.norm_eq_abs]; exact norm_snd_le (xHat - xHat₀)
    have hsq_diff : ∀ y y₀ : ℝ, |y - y₀| ≤ ‖xHat - xHat₀‖ →
        |(x - y) ^ 2 - (x - y₀) ^ 2| ≤ (2 * |x - y₀| + 1) * ‖xHat - xHat₀‖ := fun y y₀ hdy ↦ by
      have hfac : (x - y) ^ 2 - (x - y₀) ^ 2 = -(2 * (x - y₀) - (y - y₀)) * (y - y₀) := by ring
      rw [hfac, abs_mul, abs_neg]
      have hlin : |2 * (x - y₀) - (y - y₀)| ≤ 2 * |x - y₀| + 1 := by
        have habs_sub : |2 * (x - y₀) - (y - y₀)| ≤ |2 * (x - y₀)| + |y - y₀| :=
          abs_sub _ _
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs_sub
        linarith [hxHat.le]
      exact mul_le_mul hlin hdy (abs_nonneg _) (by positivity)
    have htx_diff : |txCost c d xHat θ₀ x - txCost c d xHat₀ θ₀ x| ≤
        |θ₀.2| * (2 * |x - xHat₀.2| + 1) * ‖xHat - xHat₀‖ := by
      unfold txCost
      have heq : (θ₀.2 * (x - xHat.2) ^ 2 + c - d * θ₀.2) -
          (θ₀.2 * (x - xHat₀.2) ^ 2 + c - d * θ₀.2) =
          θ₀.2 * ((x - xHat.2) ^ 2 - (x - xHat₀.2) ^ 2) := by ring
      rw [heq, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsq_diff xHat.2 xHat₀.2 hd2) (abs_nonneg _)
    have hid_diff : |idleCost d xHat θ₀ x - idleCost d xHat₀ θ₀ x| ≤
        (|θ₀.1| * (2 * |x - xHat₀.2| + 1) + |1 - θ₀.1| * (2 * |x - xHat₀.1| + 1)) *
          ‖xHat - xHat₀‖ := by
      unfold idleCost
      have heq : (θ₀.1 * (x - xHat.2) ^ 2 + (1 - θ₀.1) * (x - xHat.1) ^ 2 - d * θ₀.1) -
          (θ₀.1 * (x - xHat₀.2) ^ 2 + (1 - θ₀.1) * (x - xHat₀.1) ^ 2 - d * θ₀.1) =
          θ₀.1 * ((x - xHat.2) ^ 2 - (x - xHat₀.2) ^ 2) +
            (1 - θ₀.1) * ((x - xHat.1) ^ 2 - (x - xHat₀.1) ^ 2) := by ring
      rw [heq]
      have ha1_1 : |θ₀.1 * ((x - xHat.2) ^ 2 - (x - xHat₀.2) ^ 2)| ≤
          |θ₀.1| * ((2 * |x - xHat₀.2| + 1) * ‖xHat - xHat₀‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hsq_diff xHat.2 xHat₀.2 hd2) (abs_nonneg _)
      have ha1_2 : |(1 - θ₀.1) * ((x - xHat.1) ^ 2 - (x - xHat₀.1) ^ 2)| ≤
          |1 - θ₀.1| * ((2 * |x - xHat₀.1| + 1) * ‖xHat - xHat₀‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hsq_diff xHat.1 xHat₀.1 hd1) (abs_nonneg _)
      have ha1 := (abs_add_le _ _).trans (add_le_add ha1_1 ha1_2)
      linarith
    have hmin_le := abs_min_sub_min_le (txCost c d xHat θ₀ x) (idleCost d xHat θ₀ x)
      (txCost c d xHat₀ θ₀ x) (idleCost d xHat₀ θ₀ x)
    rw [Real.norm_eq_abs]
    dsimp only [F, bound]
    linarith
  have hbound_int : Integrable bound (sourceMeasure f) := by
    have h1 : Integrable (fun x : ℝ ↦ |x - xHat₀.2|) (sourceMeasure f) :=
      ((integrable_id_sourceMeasure hf).sub (integrable_const xHat₀.2)).norm
    have h2 : Integrable (fun x : ℝ ↦ |x - xHat₀.1|) (sourceMeasure f) :=
      ((integrable_id_sourceMeasure hf).sub (integrable_const xHat₀.1)).norm
    dsimp only [bound]
    exact (((h1.const_mul 2).add (integrable_const 1)).const_mul (|θ₀.2| + |θ₀.1|)).add
      (((h2.const_mul 2).add (integrable_const 1)).const_mul |1 - θ₀.1|)
  have h_diff : ∀ᵐ x ∂(sourceMeasure f), HasFDerivAt (F · x) (F' x) xHat₀ := by
    filter_upwards [ae_reactiveSwitchPoly_ne_zero f hnd] with x hxne
    unfold reactiveSwitchPoly at hxne
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hxne) with hlt | hgt
    · have hle : txCost c d xHat₀ θ₀ x ≤ idleCost d xHat₀ θ₀ x := hlt.le
      have hev : (fun xHat ↦ F xHat x) =ᶠ[𝓝 xHat₀] fun xHat ↦ txCost c d xHat θ₀ x := by
        have hcont : Continuous (fun xHat : ℝ × ℝ ↦
            txCost c d xHat θ₀ x - idleCost d xHat θ₀ x) := by
          unfold txCost idleCost; fun_prop
        filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (sub_lt_zero.mpr hlt)] with y hy
        dsimp only [F]
        rw [min_eq_left (sub_lt_zero.mp hy).le]
      have hd : HasFDerivAt (fun xHat : ℝ × ℝ ↦ txCost c d xHat θ₀ x)
          (linForm2 0 (-2 * θ₀.2 * (x - xHat₀.2))) xHat₀ := by
        have hsnd : HasFDerivAt (fun xHat : ℝ × ℝ ↦ xHat.2)
            (ContinuousLinearMap.snd ℝ ℝ ℝ) xHat₀ := hasFDerivAt_snd
        have hsq := (hsnd.neg.const_add x).pow 2
        have hmul := (hsq.const_mul θ₀.2).add_const (c - d * θ₀.2)
        refine (hmul.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
        · unfold txCost; simp; ring
        · refine ContinuousLinearMap.ext fun v ↦ ?_; simp; ring
      have hF' : F' x = linForm2 0 (-2 * θ₀.2 * (x - xHat₀.2)) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hle h
      rw [hF']
      exact hd.congr_of_eventuallyEq hev
    · have hnle : ¬ txCost c d xHat₀ θ₀ x ≤ idleCost d xHat₀ θ₀ x := not_le.mpr hgt
      have hev : (fun xHat ↦ F xHat x) =ᶠ[𝓝 xHat₀] fun xHat ↦ idleCost d xHat θ₀ x := by
        have hcont : Continuous (fun xHat : ℝ × ℝ ↦
            idleCost d xHat θ₀ x - txCost c d xHat θ₀ x) := by
          unfold txCost idleCost; fun_prop
        filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (sub_lt_zero.mpr hgt)] with y hy
        dsimp only [F]
        rw [min_eq_right (sub_lt_zero.mp hy).le]
      have hd : HasFDerivAt (fun xHat : ℝ × ℝ ↦ idleCost d xHat θ₀ x)
          (linForm2 (-2 * (1 - θ₀.1) * (x - xHat₀.1)) (-2 * θ₀.1 * (x - xHat₀.2))) xHat₀ := by
        have hfst : HasFDerivAt (fun xHat : ℝ × ℝ ↦ xHat.1)
            (ContinuousLinearMap.fst ℝ ℝ ℝ) xHat₀ := hasFDerivAt_fst
        have hsnd : HasFDerivAt (fun xHat : ℝ × ℝ ↦ xHat.2)
            (ContinuousLinearMap.snd ℝ ℝ ℝ) xHat₀ := hasFDerivAt_snd
        have h1 := ((hsnd.neg.const_add x).pow 2).const_mul θ₀.1
        have h2 := ((hfst.neg.const_add x).pow 2).const_mul (1 - θ₀.1)
        have htot := (h1.add h2).sub_const (d * θ₀.1)
        refine (htot.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_fderiv ?_
        · unfold idleCost; simp; ring
        · refine ContinuousLinearMap.ext fun v ↦ ?_; simp; ring
      have hF' : F' x = linForm2 (-2 * (1 - θ₀.1) * (x - xHat₀.1)) (-2 * θ₀.1 * (x - xHat₀.2)) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnle
      rw [hF']
      exact hd.congr_of_eventuallyEq hev
  obtain ⟨hF'_int, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (Metric.ball_mem_nhds xHat₀ zero_lt_one) hF_meas hF_int hF'_meas h_lipsch hbound_int h_diff
  have hfun_eq : (fun xHat ↦ ∫ x : ℝ, F xHat x ∂(sourceMeasure f)) =
      fun xHat ↦ reactiveReducedObj f c d xHat θ₀ := by
    ext xHat; rw [reactiveReducedObj_def]
  have hint_eq : ∫ x : ℝ, F' x ∂(sourceMeasure f) =
      linForm2 (reactiveGradX f c d xHat₀ θ₀).1 (reactiveGradX f c d xHat₀ θ₀).2 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.integral_apply hF'_int]
    have hsplit : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit]
    have hlin : (∫ x : ℝ, F' x (v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)))
        ∂(sourceMeasure f)) =
        v.1 * (∫ x : ℝ, F' x ((1 : ℝ), (0 : ℝ)) ∂(sourceMeasure f)) +
          v.2 * (∫ x : ℝ, F' x ((0 : ℝ), (1 : ℝ)) ∂(sourceMeasure f)) := by
      have hi1 : Integrable (fun x : ℝ ↦ F' x ((1 : ℝ), (0 : ℝ))) (sourceMeasure f) :=
        hF'_int.apply_continuousLinearMap ((1 : ℝ), (0 : ℝ))
      have hi2 : Integrable (fun x : ℝ ↦ F' x ((0 : ℝ), (1 : ℝ))) (sourceMeasure f) :=
        hF'_int.apply_continuousLinearMap ((0 : ℝ), (1 : ℝ))
      have hadd := integral_add (hi1.const_mul v.1) (hi2.const_mul v.2)
      simp only [integral_const_mul] at hadd
      rw [← hadd]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hlin, linForm2_apply]
    have hc1 : ∫ x : ℝ, F' x ((1 : ℝ), (0 : ℝ)) ∂(sourceMeasure f) =
        (reactiveGradX f c d xHat₀ θ₀).1 := by
      have hpt : (fun x : ℝ ↦ F' x ((1 : ℝ), (0 : ℝ))) =
          fun x ↦ (-2 * (1 - θ₀.1)) *
            ((1 - reactiveThresholdPolicy c d xHat₀ θ₀ x) * (x - xHat₀.1)) := by
        ext x
        dsimp only [F']
        rw [reactiveThresholdPolicy_apply]
        split_ifs <;> simp
      rw [hpt, integral_const_mul]
      unfold reactiveGradX
      ring
    have hc2 : ∫ x : ℝ, F' x ((0 : ℝ), (1 : ℝ)) ∂(sourceMeasure f) =
        (reactiveGradX f c d xHat₀ θ₀).2 := by
      have hpt : (fun x : ℝ ↦ F' x ((0 : ℝ), (1 : ℝ))) =
          fun x ↦ (-2 * θ₀.2) * (reactiveThresholdPolicy c d xHat₀ θ₀ x * (x - xHat₀.2)) +
            (-2 * θ₀.1) * ((1 - reactiveThresholdPolicy c d xHat₀ θ₀ x) * (x - xHat₀.2)) := by
        ext x
        dsimp only [F']
        rw [reactiveThresholdPolicy_apply]
        split_ifs <;> simp
      have hsub1 : Integrable (fun x : ℝ ↦
          reactiveThresholdPolicy c d xHat₀ θ₀ x * (x - xHat₀.2)) (sourceMeasure f) := by
        have hdom := ((integrable_id_sourceMeasure hf).sub (integrable_const xHat₀.2)).norm
        have hm : Measurable (fun x : ℝ ↦
            reactiveThresholdPolicy c d xHat₀ θ₀ x * (x - xHat₀.2)) :=
          (reactiveThresholdPolicy c d xHat₀ θ₀).measurable.mul (measurable_id.sub measurable_const)
        refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg ((reactiveThresholdPolicy c d xHat₀ θ₀).nonneg x)]
        exact mul_le_of_le_one_left (abs_nonneg _) ((reactiveThresholdPolicy c d xHat₀ θ₀).le_one x)
      have hsub2 : Integrable (fun x : ℝ ↦
          (1 - reactiveThresholdPolicy c d xHat₀ θ₀ x) * (x - xHat₀.2)) (sourceMeasure f) :=
        (((integrable_id_sourceMeasure hf).sub (integrable_const xHat₀.2)).sub hsub1).congr
          (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
      have hadd := integral_add (hsub1.const_mul (-2 * θ₀.2)) (hsub2.const_mul (-2 * θ₀.1))
      simp only [integral_const_mul] at hadd
      rw [hpt, hadd]
      unfold reactiveGradX
      ring
    rw [hc1, hc2]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  rw [hfun_eq, hint_eq] at hderiv
  exact hderiv

/-- **Proposition 3 (`eq:gradient_theta`)**: under `IsNonDegenerateSwitch c d xHat₀ θ₀`,
`θ ↦ reactiveReducedObj f c d xHat₀ θ` is Fréchet differentiable at `θ₀` with gradient
`reactiveGradTheta f c d xHat₀ θ₀`. -/
theorem hasFDerivAt_reactiveReducedObj_theta {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    {c d : ℝ} {xHat₀ θ₀ : ℝ × ℝ} (hnd : IsNonDegenerateSwitch c d xHat₀ θ₀) :
    HasFDerivAt (fun θ ↦ reactiveReducedObj f c d xHat₀ θ)
      (linForm2 (reactiveGradTheta f c d xHat₀ θ₀).1 (reactiveGradTheta f c d xHat₀ θ₀).2) θ₀ := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  let F : (ℝ × ℝ) → ℝ → ℝ := fun θ x ↦ min (txCost c d xHat₀ θ x) (idleCost d xHat₀ θ x)
  let F' : ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun x ↦
    if txCost c d xHat₀ θ₀ x ≤ idleCost d xHat₀ θ₀ x then
      linForm2 0 ((x - xHat₀.2) ^ 2 - d)
    else
      linForm2 ((x - xHat₀.2) ^ 2 - (x - xHat₀.1) ^ 2 - d) 0
  let bound : ℝ → ℝ := fun x ↦
    |(x - xHat₀.2) ^ 2 - d| + |(x - xHat₀.2) ^ 2 - (x - xHat₀.1) ^ 2 - d|
  have hF_meas : ∀ θ ∈ Metric.ball θ₀ (1 : ℝ),
      AEStronglyMeasurable (F θ) (sourceMeasure f) := fun θ _ ↦
    ((integrable_txCost hX2 c d xHat₀ θ).inf
      (integrable_idleCost hX2 d xHat₀ θ)).aestronglyMeasurable
  have hF_int : Integrable (F θ₀) (sourceMeasure f) :=
    (integrable_txCost hX2 c d xHat₀ θ₀).inf (integrable_idleCost hX2 d xHat₀ θ₀)
  have hF'_meas : AEStronglyMeasurable F' (sourceMeasure f) := by
    have hm_cond : MeasurableSet {x : ℝ | txCost c d xHat₀ θ₀ x ≤ idleCost d xHat₀ θ₀ x} := by
      have hm1 : Measurable (txCost c d xHat₀ θ₀) := by unfold txCost; fun_prop
      have hm2 : Measurable (idleCost d xHat₀ θ₀) := by unfold idleCost; fun_prop
      exact measurableSet_le hm1 hm2
    have hm1 : Measurable (fun x : ℝ ↦ linForm2 0 ((x - xHat₀.2) ^ 2 - d)) :=
      measurable_linForm2 measurable_const (by fun_prop)
    have hm2 : Measurable (fun x : ℝ ↦
        linForm2 ((x - xHat₀.2) ^ 2 - (x - xHat₀.1) ^ 2 - d) 0) :=
      measurable_linForm2 (by fun_prop) measurable_const
    exact (Measurable.ite hm_cond hm1 hm2).aestronglyMeasurable
  have h_lipsch : ∀ᵐ x ∂(sourceMeasure f),
      ∀ θ ∈ Metric.ball θ₀ (1 : ℝ), ‖F θ x - F θ₀ x‖ ≤ bound x * ‖θ - θ₀‖ := by
    refine .of_forall fun x θ _ ↦ ?_
    have hd1 : |θ.1 - θ₀.1| ≤ ‖θ - θ₀‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le (θ - θ₀)
    have hd2 : |θ.2 - θ₀.2| ≤ ‖θ - θ₀‖ := by
      rw [← Real.norm_eq_abs]; exact norm_snd_le (θ - θ₀)
    have htx_diff : |txCost c d xHat₀ θ x - txCost c d xHat₀ θ₀ x| ≤
        |(x - xHat₀.2) ^ 2 - d| * ‖θ - θ₀‖ := by
      unfold txCost
      have heq : (θ.2 * (x - xHat₀.2) ^ 2 + c - d * θ.2) -
          (θ₀.2 * (x - xHat₀.2) ^ 2 + c - d * θ₀.2) =
          ((x - xHat₀.2) ^ 2 - d) * (θ.2 - θ₀.2) := by ring
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
    have hid_diff : |idleCost d xHat₀ θ x - idleCost d xHat₀ θ₀ x| ≤
        |(x - xHat₀.2) ^ 2 - (x - xHat₀.1) ^ 2 - d| * ‖θ - θ₀‖ := by
      unfold idleCost
      have heq : (θ.1 * (x - xHat₀.2) ^ 2 + (1 - θ.1) * (x - xHat₀.1) ^ 2 - d * θ.1) -
          (θ₀.1 * (x - xHat₀.2) ^ 2 + (1 - θ₀.1) * (x - xHat₀.1) ^ 2 - d * θ₀.1) =
          ((x - xHat₀.2) ^ 2 - (x - xHat₀.1) ^ 2 - d) * (θ.1 - θ₀.1) := by ring
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
    have hmin_le := abs_min_sub_min_le (txCost c d xHat₀ θ x) (idleCost d xHat₀ θ x)
      (txCost c d xHat₀ θ₀ x) (idleCost d xHat₀ θ₀ x)
    rw [Real.norm_eq_abs]
    dsimp only [F, bound]
    linarith
  have hbound_int : Integrable bound (sourceMeasure f) := by
    have h1 := ((integrable_sub_sq_of_sq' hX2 xHat₀.2).sub (integrable_const d)).norm
    have h2 := (((integrable_sub_sq_of_sq' hX2 xHat₀.2).sub
      (integrable_sub_sq_of_sq' hX2 xHat₀.1)).sub (integrable_const d)).norm
    exact h1.add h2
  have h_diff : ∀ᵐ x ∂(sourceMeasure f), HasFDerivAt (F · x) (F' x) θ₀ := by
    filter_upwards [ae_reactiveSwitchPoly_ne_zero f hnd] with x hxne
    unfold reactiveSwitchPoly at hxne
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hxne) with hlt | hgt
    · have hle : txCost c d xHat₀ θ₀ x ≤ idleCost d xHat₀ θ₀ x := hlt.le
      have hev : (fun θ ↦ F θ x) =ᶠ[𝓝 θ₀] fun θ ↦ txCost c d xHat₀ θ x := by
        have hcont : Continuous (fun θ : ℝ × ℝ ↦
            txCost c d xHat₀ θ x - idleCost d xHat₀ θ x) := by
          unfold txCost idleCost; fun_prop
        filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (sub_lt_zero.mpr hlt)] with ψ hψ
        dsimp only [F]
        rw [min_eq_left (sub_lt_zero.mp hψ).le]
      have hd : HasFDerivAt (fun θ : ℝ × ℝ ↦ txCost c d xHat₀ θ x)
          (linForm2 0 ((x - xHat₀.2) ^ 2 - d)) θ₀ := by
        have hsnd : HasFDerivAt (fun θ : ℝ × ℝ ↦ θ.2)
            (ContinuousLinearMap.snd ℝ ℝ ℝ) θ₀ := hasFDerivAt_snd
        have htot := (hsnd.mul_const ((x - xHat₀.2) ^ 2 - d)).add_const c
        refine (htot.congr_of_eventuallyEq (.of_forall fun ψ ↦ ?_)).congr_fderiv ?_
        · unfold txCost; ring
        · refine ContinuousLinearMap.ext fun v ↦ ?_; simp
      have hF' : F' x = linForm2 0 ((x - xHat₀.2) ^ 2 - d) :=
        ite_eq_left_iff.mpr fun h ↦ absurd hle h
      rw [hF']
      exact hd.congr_of_eventuallyEq hev
    · have hnle : ¬ txCost c d xHat₀ θ₀ x ≤ idleCost d xHat₀ θ₀ x := not_le.mpr hgt
      have hev : (fun θ ↦ F θ x) =ᶠ[𝓝 θ₀] fun θ ↦ idleCost d xHat₀ θ x := by
        have hcont : Continuous (fun θ : ℝ × ℝ ↦
            idleCost d xHat₀ θ x - txCost c d xHat₀ θ x) := by
          unfold txCost idleCost; fun_prop
        filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (sub_lt_zero.mpr hgt)] with ψ hψ
        dsimp only [F]
        rw [min_eq_right (sub_lt_zero.mp hψ).le]
      have hd : HasFDerivAt (fun θ : ℝ × ℝ ↦ idleCost d xHat₀ θ x)
          (linForm2 ((x - xHat₀.2) ^ 2 - (x - xHat₀.1) ^ 2 - d) 0) θ₀ := by
        have hfst : HasFDerivAt (fun θ : ℝ × ℝ ↦ θ.1)
            (ContinuousLinearMap.fst ℝ ℝ ℝ) θ₀ := hasFDerivAt_fst
        have htot := (hfst.mul_const ((x - xHat₀.2) ^ 2 - (x - xHat₀.1) ^ 2 - d)).add_const
          ((x - xHat₀.1) ^ 2)
        refine (htot.congr_of_eventuallyEq (.of_forall fun ψ ↦ ?_)).congr_fderiv ?_
        · unfold idleCost; ring
        · refine ContinuousLinearMap.ext fun v ↦ ?_; simp
      have hF' : F' x = linForm2 ((x - xHat₀.2) ^ 2 - (x - xHat₀.1) ^ 2 - d) 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnle
      rw [hF']
      exact hd.congr_of_eventuallyEq hev
  obtain ⟨hF'_int, hderiv⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (Metric.ball_mem_nhds θ₀ zero_lt_one) hF_meas hF_int hF'_meas h_lipsch hbound_int h_diff
  have hfun_eq : (fun θ ↦ ∫ x : ℝ, F θ x ∂(sourceMeasure f)) =
      fun θ ↦ reactiveReducedObj f c d xHat₀ θ := by
    ext θ; rw [reactiveReducedObj_def]
  have hint_eq : ∫ x : ℝ, F' x ∂(sourceMeasure f) =
      linForm2 (reactiveGradTheta f c d xHat₀ θ₀).1 (reactiveGradTheta f c d xHat₀ θ₀).2 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.integral_apply hF'_int]
    have hsplit : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit]
    have hlin : (∫ x : ℝ, F' x (v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)))
        ∂(sourceMeasure f)) =
        v.1 * (∫ x : ℝ, F' x ((1 : ℝ), (0 : ℝ)) ∂(sourceMeasure f)) +
          v.2 * (∫ x : ℝ, F' x ((0 : ℝ), (1 : ℝ)) ∂(sourceMeasure f)) := by
      have hi1 : Integrable (fun x : ℝ ↦ F' x ((1 : ℝ), (0 : ℝ))) (sourceMeasure f) :=
        hF'_int.apply_continuousLinearMap ((1 : ℝ), (0 : ℝ))
      have hi2 : Integrable (fun x : ℝ ↦ F' x ((0 : ℝ), (1 : ℝ))) (sourceMeasure f) :=
        hF'_int.apply_continuousLinearMap ((0 : ℝ), (1 : ℝ))
      have hadd := integral_add (hi1.const_mul v.1) (hi2.const_mul v.2)
      simp only [integral_const_mul] at hadd
      rw [← hadd]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hlin, linForm2_apply]
    have hc1 : ∫ x : ℝ, F' x ((1 : ℝ), (0 : ℝ)) ∂(sourceMeasure f) =
        (reactiveGradTheta f c d xHat₀ θ₀).1 := by
      have hpt : (fun x : ℝ ↦ F' x ((1 : ℝ), (0 : ℝ))) =
          fun x ↦ (1 - reactiveThresholdPolicy c d xHat₀ θ₀ x) *
            ((x - xHat₀.2) ^ 2 - (x - xHat₀.1) ^ 2 - d) := by
        ext x
        dsimp only [F']
        rw [reactiveThresholdPolicy_apply]
        split_ifs <;> simp
      rw [hpt]
      rfl
    have hc2 : ∫ x : ℝ, F' x ((0 : ℝ), (1 : ℝ)) ∂(sourceMeasure f) =
        (reactiveGradTheta f c d xHat₀ θ₀).2 := by
      have hpt : (fun x : ℝ ↦ F' x ((0 : ℝ), (1 : ℝ))) =
          fun x ↦ reactiveThresholdPolicy c d xHat₀ θ₀ x * ((x - xHat₀.2) ^ 2 - d) := by
        ext x
        dsimp only [F']
        rw [reactiveThresholdPolicy_apply]
        split_ifs <;> simp
      rw [hpt]
      rfl
    rw [hc1, hc2]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  rw [hfun_eq, hint_eq] at hderiv
  exact hderiv

/-! ### Erratum 2 Counterexamples (`main.tex:940-943`) -/

/-- **Erratum 2a (`main.tex:940-943`)**: on `X ~ N(0, 1)` with `c = d = 1`, `x̂ = (0, 0)`, and
`θ = (0, 1)`, `IsNonDegenerateSwitch` fails and `x̂ ↦ J̃(x̂, (0, 1))` is NOT differentiable at
`(0, 0)` (varying `x̂₁` produces a V-shaped cusp `1 - (2/√(2π)) |x̂₁| + O(x̂₁²)`). -/
theorem erratum2_not_differentiable_xHat :
    ¬ IsNonDegenerateSwitch 1 1 (0, 0) (0, 1) ∧
      ¬ DifferentiableAt ℝ
        (fun xHat : ℝ × ℝ ↦ reactiveReducedObj (gaussianPDFReal 0 1) 1 1 xHat (0, 1)) (0, 0) := by
  refine ⟨by simp [IsNonDegenerateSwitch], fun hdiff ↦ ?_⟩
  have hf := gaussian_isSupportedContinuousPdf 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hsu := gaussianPDFReal_isSymmetricUnimodal 0 1
  have : IsProbabilityMeasure (sourceMeasure (gaussianPDFReal 0 1)) :=
    isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  have hline : DifferentiableAt ℝ (fun h : ℝ ↦ ((0 : ℝ), h)) 0 :=
    (differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id
  have hg_diff : DifferentiableAt ℝ
      (fun h : ℝ ↦ reactiveReducedObj (gaussianPDFReal 0 1) 1 1 (0, h) (0, 1)) 0 :=
    DifferentiableAt.comp (0 : ℝ)
      (g := fun xHat : ℝ × ℝ ↦ reactiveReducedObj (gaussianPDFReal 0 1) 1 1 xHat (0, 1))
      hdiff hline
  obtain ⟨g', hg'⟩ := hg_diff
  have hg1 := hg'.hasDerivAt
  let g : ℝ → ℝ := fun h ↦ reactiveReducedObj (gaussianPDFReal 0 1) 1 1 (0, h) (0, 1)
  have hg_formula : ∀ h : ℝ,
      g h = (∫ x : ℝ, x ^ 2 ∂(sourceMeasure (gaussianPDFReal 0 1))) +
        ∫ x : ℝ, min (-2 * h * x + h ^ 2) 0 ∂(sourceMeasure (gaussianPDFReal 0 1)) := fun h ↦ by
    dsimp only [g]
    rw [reactiveReducedObj_def]
    have hpt : ∀ x : ℝ,
        min (txCost 1 1 (0, h) (0, 1) x) (idleCost 1 (0, h) (0, 1) x) =
          x ^ 2 + min (-2 * h * x + h ^ 2) 0 := fun x ↦ by
      unfold txCost idleCost
      have htx : 1 * (x - h) ^ 2 + 1 - 1 * 1 = x ^ 2 + (-2 * h * x + h ^ 2) := by ring
      have hid : 0 * (x - h) ^ 2 + (1 - 0) * (x - 0) ^ 2 - 1 * 0 = x ^ 2 + 0 := by ring
      rw [htx, hid, add_min]
    have hmin_int : Integrable (fun x : ℝ ↦ min (-2 * h * x + h ^ 2) 0)
        (sourceMeasure (gaussianPDFReal 0 1)) := by
      have haff : Integrable (fun x : ℝ ↦ -2 * h * x + h ^ 2)
          (sourceMeasure (gaussianPDFReal 0 1)) :=
        ((integrable_id_sourceMeasure hf).const_mul (-2 * h)).add (integrable_const (h ^ 2))
      exact haff.inf (integrable_const 0)
    have hadd := integral_add hX2 hmin_int
    rw [← hadd]
    exact integral_congr_ae (.of_forall hpt)
  have hg0 : g 0 = ∫ x : ℝ, x ^ 2 ∂(sourceMeasure (gaussianPDFReal 0 1)) := by
    rw [hg_formula 0]
    simp
  have hg_even : ∀ h : ℝ, g (-h) = g h := fun h ↦ by
    rw [hg_formula (-h), hg_formula h]
    congr 1
    rw [integral_sourceMeasure_real hf, integral_sourceMeasure_real hf]
    have hneg := MeasureTheory.integral_neg_eq_self
      (fun x : ℝ ↦ min (-2 * h * x + h ^ 2) 0 * gaussianPDFReal 0 1 x) volume
    rw [← hneg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hsu.symm_zero x]
    congr 2
    ring
  let m₀ : ℝ := gaussianPDFReal 0 1 3
  have hm₀_pos : 0 < m₀ := hf.pos 3
  have hright_bound : ∀ h ∈ Ioo (0 : ℝ) 1, (g h - g 0) / h ≤ -2 * m₀ := by
    intro h hh
    have hdiff_eq : g h - g 0 =
        ∫ x : ℝ, min (-2 * h * x + h ^ 2) 0 ∂(sourceMeasure (gaussianPDFReal 0 1)) := by
      rw [hg_formula h, hg0]
      ring
    rw [hdiff_eq, integral_sourceMeasure_real hf]
    let φ : ℝ → ℝ := fun x ↦ min (-2 * h * x + h ^ 2) 0 * gaussianPDFReal 0 1 x
    have hφ_int : Integrable φ volume := by
      have haff : Integrable (fun x : ℝ ↦ -2 * h * x + h ^ 2)
          (sourceMeasure (gaussianPDFReal 0 1)) :=
        ((integrable_id_sourceMeasure hf).const_mul (-2 * h)).add (integrable_const (h ^ 2))
      exact ((integrable_sourceMeasure_iff hf).mp (haff.inf (integrable_const 0))).congr
        (.of_forall fun x ↦ by dsimp only [φ, Pi.inf_apply]; rw [mul_comm])
    have hφ_nonpos : ∀ x : ℝ, φ x ≤ 0 := fun x ↦
      mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (hf.nonneg x)
    have hset_le : ∫ x : ℝ, φ x ≤ ∫ x in Icc (h + 1) (h + 2), φ x := by
      have hcompl := integral_add_compl (s := Icc (h + 1) (h + 2)) measurableSet_Icc hφ_int
      have hcompl_le : ∫ x in (Icc (h + 1) (h + 2))ᶜ, φ x ≤ 0 :=
        setIntegral_nonpos measurableSet_Icc.compl fun x _ ↦ hφ_nonpos x
      linarith
    have hbox_le : ∫ x in Icc (h + 1) (h + 2), φ x ≤ -2 * m₀ * h := by
      have hab : h + 1 ≤ h + 2 := by linarith
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ -2 * m₀ * h) (Icc (h + 1) (h + 2)) volume :=
        integrableOn_const (by simp)
      have hconst_val : ∫ _ in Icc (h + 1) (h + 2), -2 * m₀ * h = -2 * m₀ * h := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
        ring
      rw [← hconst_val]
      refine setIntegral_mono_on hφ_int.integrableOn hconst_int measurableSet_Icc fun x hx ↦ ?_
      have hmin_le : min (-2 * h * x + h ^ 2) 0 ≤ -2 * h := by
        have h1 : -2 * h * x + h ^ 2 ≤ -2 * h := by nlinarith [hx.1, hh.1]
        exact (min_le_left _ _).trans h1
      have hpdf_ge : m₀ ≤ gaussianPDFReal 0 1 x := by
        apply hsu.antitone_abs_zero
        rw [abs_of_pos (by linarith [hx.1, hh.1] : 0 < x), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith [hx.2, hh.2]
      dsimp only [φ]
      nlinarith [hh.1, hm₀_pos, hf.nonneg x]
    rw [div_le_iff₀ hh.1]
    linarith
  have hslope_r : Tendsto (fun h : ℝ ↦ (g h - g 0) / h) (𝓝[>] 0) (𝓝 (g' 1)) := by
    simpa [g, sub_zero, div_eq_inv_mul] using hg1.tendsto_slope_zero_right
  have hslope_l : Tendsto (fun h : ℝ ↦ (g h - g 0) / h) (𝓝[<] 0) (𝓝 (g' 1)) := by
    simpa [g, sub_zero, div_eq_inv_mul] using hg1.tendsto_slope_zero_left
  have hle_g' : g' 1 ≤ -2 * m₀ := by
    refine le_of_tendsto hslope_r ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds zero_lt_one] with h hh1 hh0
    exact hright_bound h ⟨hh0, hh1⟩
  have hge_g' : 2 * m₀ ≤ g' 1 := by
    refine ge_of_tendsto hslope_l ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht1 ht0
    have hmem : -t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [mem_Iio.mp ht0], by linarith [mem_Ioi.mp ht1]⟩
    have h1 := hright_bound (-t) hmem
    rw [hg_even t] at h1
    have ht_neg : t < 0 := mem_Iio.mp ht0
    have hdiv : (g t - g 0) / t = -((g t - g 0) / (-t)) := by
      field_simp [ht_neg.ne]
    rw [hdiv]
    linarith
  linarith

/-- **Erratum 2b (`main.tex:940-943`)**: on `X ~ N(0, 1)` with `c = 1, d = 2`, `x̂ = (0, 0)`, and
`θ = (1 / 2, 1)`, `IsNonDegenerateSwitch` fails and `θ ↦ J̃((0, 0), θ)` is NOT differentiable at
`(1 / 2, 1)` (`J̃((0, 0), (α, 1)) = 1 + min (-1) (-2 * α)` has left slope `0` and right slope
`-2` at `α = 1 / 2`). -/
theorem erratum2_not_differentiable_theta :
    ¬ IsNonDegenerateSwitch 1 2 (0, 0) (1 / 2, 1) ∧
      ¬ DifferentiableAt ℝ
        (fun θ : ℝ × ℝ ↦ reactiveReducedObj (gaussianPDFReal 0 1) 1 2 (0, 0) θ) (1 / 2, 1) := by
  refine ⟨by norm_num [IsNonDegenerateSwitch], fun hdiff ↦ ?_⟩
  have hf := gaussian_isSupportedContinuousPdf 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have : IsProbabilityMeasure (sourceMeasure (gaussianPDFReal 0 1)) :=
    isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  have hline : DifferentiableAt ℝ (fun α : ℝ ↦ (α, (1 : ℝ))) (1 / 2) :=
    differentiableAt_id.prodMk (differentiableAt_const (1 : ℝ))
  have hg_diff : DifferentiableAt ℝ
      (fun α : ℝ ↦ reactiveReducedObj (gaussianPDFReal 0 1) 1 2 (0, 0) (α, 1)) (1 / 2) :=
    DifferentiableAt.comp (1 / 2 : ℝ)
      (g := fun θ : ℝ × ℝ ↦ reactiveReducedObj (gaussianPDFReal 0 1) 1 2 (0, 0) θ)
      hdiff hline
  have hformula : ∀ α : ℝ,
      reactiveReducedObj (gaussianPDFReal 0 1) 1 2 (0, 0) (α, 1) =
        (∫ x : ℝ, x ^ 2 ∂(sourceMeasure (gaussianPDFReal 0 1))) + min (-1) (-2 * α) := fun α ↦ by
    rw [reactiveReducedObj_def]
    have hpt : ∀ x : ℝ,
        min (txCost 1 2 (0, 0) (α, 1) x) (idleCost 2 (0, 0) (α, 1) x) =
          x ^ 2 + min (-1) (-2 * α) := fun x ↦ by
      unfold txCost idleCost
      have htx : 1 * (x - 0) ^ 2 + 1 - 2 * 1 = x ^ 2 + (-1) := by ring
      have hid : α * (x - 0) ^ 2 + (1 - α) * (x - 0) ^ 2 - 2 * α = x ^ 2 + (-2 * α) := by ring
      rw [htx, hid, add_min]
    have hadd := integral_add hX2 (integrable_const (min (-1) (-2 * α)))
    simp only [integral_const, probReal_univ, one_smul] at hadd
    rw [← hadd]
    exact integral_congr_ae (.of_forall hpt)
  have hmin_diff : DifferentiableAt ℝ (fun α : ℝ ↦ min (-1 : ℝ) (-2 * α)) (1 / 2) := by
    have heq : (fun α : ℝ ↦ min (-1 : ℝ) (-2 * α)) =
        fun α : ℝ ↦ reactiveReducedObj (gaussianPDFReal 0 1) 1 2 (0, 0) (α, 1) -
          ∫ x : ℝ, x ^ 2 ∂(sourceMeasure (gaussianPDFReal 0 1)) := by
      ext α; rw [hformula α]; ring
    rw [heq]
    exact hg_diff.sub (differentiableAt_const _)
  obtain ⟨g', hg'⟩ := hmin_diff
  have hg1 := hg'.hasDerivAt
  have hslope_l : Tendsto
      (fun t : ℝ ↦ (min (-1 : ℝ) (-2 * (1 / 2 + t)) - min (-1 : ℝ) (-2 * (1 / 2))) / t)
      (𝓝[<] 0) (𝓝 (g' 1)) := by
    simpa [div_eq_inv_mul] using hg1.tendsto_slope_zero_left
  have hslope_r : Tendsto
      (fun t : ℝ ↦ (min (-1 : ℝ) (-2 * (1 / 2 + t)) - min (-1 : ℝ) (-2 * (1 / 2))) / t)
      (𝓝[>] 0) (𝓝 (g' 1)) := by
    simpa [div_eq_inv_mul] using hg1.tendsto_slope_zero_right
  have hg'_zero : g' 1 = 0 := by
    refine tendsto_nhds_unique hslope_l (tendsto_const_nhds.congr' ?_)
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards with t ht
    have ht0 : t < 0 := mem_Iio.mp ht
    have hmin1 : min (-1 : ℝ) (-2 * (1 / 2 + t)) = -1 := min_eq_left (by linarith)
    have hmin2 : min (-1 : ℝ) (-2 * (1 / 2)) = -1 := min_eq_left (by norm_num)
    rw [hmin1, hmin2]
    ring
  have hg'_neg2 : g' 1 = -2 := by
    refine tendsto_nhds_unique hslope_r (tendsto_const_nhds.congr' ?_)
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hmin1 : min (-1 : ℝ) (-2 * (1 / 2 + t)) = -2 * (1 / 2 + t) := min_eq_right (by linarith)
    have hmin2 : min (-1 : ℝ) (-2 * (1 / 2)) = -1 := min_eq_left (by norm_num)
    rw [hmin1, hmin2]
    field_simp [ht0.ne']
    ring
  linarith

end Papers.arxiv_2204_00148
