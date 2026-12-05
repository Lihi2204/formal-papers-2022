module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Yarden As, Maryam
   Kamgarpour, Andreas Krause, "Log Barriers for Safe Black-box Optimization with Application to
   Safe Reinforcement Learning", arXiv:2207.10415, https://arxiv.org/abs/2207.10415. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10415.ZerothOrderConcentration
public import Papers.arxiv_2207_10415.StronglyConvexConvergence

import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Zeroth-Order Markov Trajectory and Multi-Round Probability Lifting

Defines the single-step zeroth-order `LB-SGD` transition `zerothOrderStep`, single-round Markov
trajectory `zerothOrderTraj` and product measure `zerothOrderTrajMeasure`, weighted-average round
endpoint `zerothOrderRoundEnd`, multi-round geometric-restart trajectory
`zerothOrderMultiRoundStart` and product measure `zerothOrderMultiRoundMeasure`, and proves
stopped-filtration probability lifting turning any single-step concentration guarantee into full
trajectory safety, query-point strict feasibility, and convergence under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.10415».zerothOrderStep`, `Papers.«arxiv-2207.10415».zerothOrderTraj`,
  `Papers.«arxiv-2207.10415».zerothOrderTrajMeasure`
- `Papers.«arxiv-2207.10415».zerothOrderRoundEnd`,
  `Papers.«arxiv-2207.10415».zerothOrderMultiRoundStart`,
  `Papers.«arxiv-2207.10415».zerothOrderMultiRoundMeasure`
- `Papers.«arxiv-2207.10415».probReal_zerothOrder_round_goodSteps_ge`,
  `Papers.«arxiv-2207.10415».probReal_zerothOrder_nonConvex_of_stepProb`,
  `Papers.«arxiv-2207.10415».probReal_zerothOrder_convex_of_stepProb`,
  `Papers.«arxiv-2207.10415».probReal_zerothOrder_strConvex_of_stepProb`

## Source correspondence

- `ExtendedLogBarriers.tex` (`\label{alg:lb_sgd}`, `\label{alg:lb_sgd_str_conv}`,
  `\label{corollary:zeroth-order}`, L387–411, L847–860, L1119–1133) of `arXiv:2207.10415v1`.

## Formalization notes

Uses `safeSampleRadius` and `boundaryBarC` from upstream modules.
-/

public section

namespace Papers.arxiv_2207_10415

open Filter MeasureTheory Metric Optimization ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Zeroth-Order Step, Single-Round Trajectory, and Multi-Round Schedule -/

section TrajectoryDefs

/-- One adaptive step of `LB-SGD` using stochastic oracle `O`. -/
noncomputable def zerothOrderStep {d m : ℕ} [NeZero m] {Ω : Type*} (O : StochasticOracle d m Ω)
    (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (b : Fin n → Ω) : EuclideanSpace ℝ (Fin d) :=
  let g := oracleLBGradEst O η x n b
  x - adaptiveGamma η M₀ M (fun i ↦ -batchAvgScalar (O.valCon i x) n b - radVal i)
    (fun i ↦ |dirProj (batchAvgVec (O.gradCon i x) n b) g| + bCon i + radGrad i) g • g

/-- Unapplied definitional equation for `zerothOrderStep`. -/
theorem zerothOrderStep_def {d m : ℕ} [NeZero m] {Ω : Type*} (O : StochasticOracle d m Ω)
    (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    zerothOrderStep O η M₀ M radVal radGrad bCon x n = fun b ↦
      let g := oracleLBGradEst O η x n b
      x - adaptiveGamma η M₀ M (fun i ↦ -batchAvgScalar (O.valCon i x) n b - radVal i)
        (fun i ↦ |dirProj (batchAvgVec (O.gradCon i x) n b) g| + bCon i + radGrad i) g • g :=
  by rfl

/-- Pointwise evaluation of `zerothOrderStep`. -/
@[simp, grind =] theorem zerothOrderStep_apply {d m : ℕ} [NeZero m] {Ω : Type*}
    (O : StochasticOracle d m Ω) (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (b : Fin n → Ω) :
    zerothOrderStep O η M₀ M radVal radGrad bCon x n b =
      let g := oracleLBGradEst O η x n b
      x - adaptiveGamma η M₀ M (fun i ↦ -batchAvgScalar (O.valCon i x) n b - radVal i)
        (fun i ↦ |dirProj (batchAvgVec (O.gradCon i x) n b) g| + bCon i + radGrad i) g • g :=
  by rfl

/-- `T`-step stochastic oracle `LB-SGD` trajectory driven by independent batch slices `ω t`. -/
noncomputable def zerothOrderTraj {d m : ℕ} [NeZero m] {Ω : Type*} (O : StochasticOracle d m Ω)
    (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (T n : ℕ)
    (ω : Fin T → Fin n → Ω) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => if ht : t < T then zerothOrderStep O η M₀ M radVal radGrad bCon
      (zerothOrderTraj O η M₀ M radVal radGrad bCon x₀ T n ω t) n (ω ⟨t, ht⟩)
    else zerothOrderTraj O η M₀ M radVal radGrad bCon x₀ T n ω t

/-- Product probability measure over `T` i.i.d. zeroth-order mini-batches of size `n`. -/
noncomputable def zerothOrderTrajMeasure (d : ℕ) {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    (μNoise : Measure ΩNoise) (T n : ℕ) :
    Measure (Fin T → Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :=
  Measure.pi fun _ : Fin T ↦ batchMeasure (uniformSphereNoiseMeasure d μNoise) n

/-- Definitional equation for `zerothOrderTrajMeasure`. -/
theorem zerothOrderTrajMeasure_def (d : ℕ) {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    (μNoise : Measure ΩNoise) (T n : ℕ) : zerothOrderTrajMeasure d μNoise T n =
      Measure.pi fun _ : Fin T ↦ batchMeasure (uniformSphereNoiseMeasure d μNoise) n := by rfl

instance instIsProbabilityMeasureZerothOrderTrajMeasure (d : ℕ) [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] (μNoise : Measure ΩNoise) [IsProbabilityMeasure μNoise] (T n : ℕ) :
    IsProbabilityMeasure (zerothOrderTrajMeasure d μNoise T n) := by
  rw [zerothOrderTrajMeasure_def]; infer_instance

/-- Weighted-average round-end iterate of a `T`-step `zerothOrderTraj`. -/
noncomputable def zerothOrderRoundEnd {d m : ℕ} [NeZero m] {Ω : Type*}
    (O : StochasticOracle d m Ω) (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ) (T n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b : Fin T → Fin n → Ω) : EuclideanSpace ℝ (Fin d) :=
  let x := zerothOrderTraj O η M₀ M radVal radGrad bCon x₀ T n b
  let γ := fun t ↦ if ht : t < T then
    let g := oracleLBGradEst O η (x t) n (b ⟨t, ht⟩)
    adaptiveGamma η M₀ M (fun i ↦ -batchAvgScalar (O.valCon i (x t)) n (b ⟨t, ht⟩) - radVal i)
      (fun i ↦ |dirProj (batchAvgVec (O.gradCon i (x t)) n (b ⟨t, ht⟩)) g| +
        bCon i + radGrad i) g else 0
  weightedAvgIterate γ (fun t ↦ x (t + 1)) T

/-- Unapplied definitional equation for `zerothOrderRoundEnd`. -/
theorem zerothOrderRoundEnd_def {d m : ℕ} [NeZero m] {Ω : Type*} (O : StochasticOracle d m Ω)
    (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ) (T n : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    zerothOrderRoundEnd O η M₀ M radVal radGrad bCon T n x₀ = fun b ↦
      let x := zerothOrderTraj O η M₀ M radVal radGrad bCon x₀ T n b
      let γ := fun t ↦ if ht : t < T then
        let g := oracleLBGradEst O η (x t) n (b ⟨t, ht⟩)
        adaptiveGamma η M₀ M
          (fun i ↦ -batchAvgScalar (O.valCon i (x t)) n (b ⟨t, ht⟩) - radVal i)
          (fun i ↦ |dirProj (batchAvgVec (O.gradCon i (x t)) n (b ⟨t, ht⟩)) g| +
            bCon i + radGrad i) g else 0
      weightedAvgIterate γ (fun t ↦ x (t + 1)) T := by rfl

/-- Pointwise evaluation of `zerothOrderRoundEnd`. -/
@[simp, grind =] theorem zerothOrderRoundEnd_apply {d m : ℕ} [NeZero m] {Ω : Type*}
    (O : StochasticOracle d m Ω) (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ) (T n : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (b : Fin T → Fin n → Ω) :
    zerothOrderRoundEnd O η M₀ M radVal radGrad bCon T n x₀ b =
      let x := zerothOrderTraj O η M₀ M radVal radGrad bCon x₀ T n b
      let γ := fun t ↦ if ht : t < T then
        let g := oracleLBGradEst O η (x t) n (b ⟨t, ht⟩)
        adaptiveGamma η M₀ M
          (fun i ↦ -batchAvgScalar (O.valCon i (x t)) n (b ⟨t, ht⟩) - radVal i)
          (fun i ↦ |dirProj (batchAvgVec (O.gradCon i (x t)) n (b ⟨t, ht⟩)) g| +
            bCon i + radGrad i) g else 0
      weightedAvgIterate γ (fun t ↦ x (t + 1)) T := by rfl

/-- Multi-round restart start points across rounds `k = 0..K` under geometric schedule `η_k`. -/
noncomputable def zerothOrderMultiRoundStart {d m : ℕ} [NeZero m] {Ω : Type*}
    (O : ℕ → StochasticOracle d m Ω) (η₀ ω M₀ : ℝ) (M : Fin m → ℝ)
    (radVal radGrad bCon : ℕ → Fin m → ℝ) (T n : ℕ → ℕ) (K : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (W : ∀ k : Fin (K + 1), Fin (T k) → Fin (n k) → Ω) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => if hk : k < K + 1 then
      zerothOrderRoundEnd (O k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
        (T k) (n k) (zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W k)
        (W ⟨k, hk⟩)
    else zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W k

@[simp] private lemma zerothOrderMultiRoundStart_zero {d m : ℕ} [NeZero m] {Ω : Type*}
    (O : ℕ → StochasticOracle d m Ω) (η₀ ω M₀ : ℝ) (M : Fin m → ℝ)
    (radVal radGrad bCon : ℕ → Fin m → ℝ) (T n : ℕ → ℕ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (W : ∀ k : Fin (K + 1), Fin (T k) → Fin (n k) → Ω) :
    zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W 0 = x₀ := by
  rw [zerothOrderMultiRoundStart]

private lemma zerothOrderMultiRoundStart_succ {d m : ℕ} [NeZero m] {Ω : Type*}
    (O : ℕ → StochasticOracle d m Ω) (η₀ ω M₀ : ℝ) (M : Fin m → ℝ)
    (radVal radGrad bCon : ℕ → Fin m → ℝ) (T n : ℕ → ℕ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (W : ∀ k : Fin (K + 1), Fin (T k) → Fin (n k) → Ω) (k : ℕ) :
    zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W (k + 1) =
      if hk : k < K + 1 then
        zerothOrderRoundEnd (O k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
          (T k) (n k) (zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W k)
          (W ⟨k, hk⟩)
      else zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W k := by
  rw [zerothOrderMultiRoundStart]

/-- Product probability measure over `K + 1` independent strongly-convex restart rounds. -/
noncomputable def zerothOrderMultiRoundMeasure (d : ℕ) {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    (μNoise : Measure ΩNoise) (T n : ℕ → ℕ) (K : ℕ) :
    Measure (∀ k : Fin (K + 1), Fin (T k) → Fin (n k) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :=
  Measure.pi fun k : Fin (K + 1) ↦ zerothOrderTrajMeasure d μNoise (T k) (n k)

/-- Definitional equation for `zerothOrderMultiRoundMeasure`. -/
theorem zerothOrderMultiRoundMeasure_def (d : ℕ) {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    (μNoise : Measure ΩNoise) (T n : ℕ → ℕ) (K : ℕ) :
    zerothOrderMultiRoundMeasure d μNoise T n K =
      Measure.pi fun k : Fin (K + 1) ↦ zerothOrderTrajMeasure d μNoise (T k) (n k) := by rfl

instance instIsProbabilityMeasureZerothOrderMultiRoundMeasure (d : ℕ) [NeZero d] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] (μNoise : Measure ΩNoise) [IsProbabilityMeasure μNoise]
    (T n : ℕ → ℕ) (K : ℕ) :
    IsProbabilityMeasure (zerothOrderMultiRoundMeasure d μNoise T n K) := by
  rw [zerothOrderMultiRoundMeasure_def]; infer_instance

end TrajectoryDefs

/-! ### 2. Congruence, Measurability, and Stopped-Filtration Lifting -/

section CongruenceAndMeasurability

private lemma zerothOrderBatch_eq_of_noise {d m : ℕ} {Ω : Type*} {O₁ O₂ : StochasticOracle d m Ω}
    (η : ℝ) {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {n : ℕ} {b₁ b₂ : Fin n → Ω}
    (hb : ∀ j : Fin n, O₁.gradObj x₁ (b₁ j) = O₂.gradObj x₂ (b₂ j) ∧
      (∀ i, O₁.gradCon i x₁ (b₁ j) = O₂.gradCon i x₂ (b₂ j) ∧
        O₁.valCon i x₁ (b₁ j) = O₂.valCon i x₂ (b₂ j))) :
    batchAvgVec (O₁.gradObj x₁) n b₁ = batchAvgVec (O₂.gradObj x₂) n b₂ ∧
      (∀ i, batchAvgVec (O₁.gradCon i x₁) n b₁ = batchAvgVec (O₂.gradCon i x₂) n b₂) ∧
      (∀ i, batchAvgScalar (O₁.valCon i x₁) n b₁ = batchAvgScalar (O₂.valCon i x₂) n b₂) ∧
      oracleLBGradEst O₁ η x₁ n b₁ = oracleLBGradEst O₂ η x₂ n b₂ := by
  have h0 : batchAvgVec (O₁.gradObj x₁) n b₁ = batchAvgVec (O₂.gradObj x₂) n b₂ := by
    simp only [batchAvgVec_apply]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ (hb j).1
  have hC : ∀ i, batchAvgVec (O₁.gradCon i x₁) n b₁ = batchAvgVec (O₂.gradCon i x₂) n b₂ :=
    fun i ↦ by
      simp only [batchAvgVec_apply]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ ((hb j).2 i).1
  have hV : ∀ i, batchAvgScalar (O₁.valCon i x₁) n b₁ = batchAvgScalar (O₂.valCon i x₂) n b₂ :=
    fun i ↦ by
      simp only [batchAvgScalar_apply]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ ((hb j).2 i).2
  refine ⟨h0, hC, hV, ?_⟩; simp only [oracleLBGradEst_apply, lbGradEst_apply]; rw [h0]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [hV i, hC i]

private lemma zerothOrderOracle_point_congr {d m : ℕ} {ΩNoise : Type*}
    {P : BarrierProgram d m} {ξ₁P ξ₁M ξ₂P ξ₂M : ΩNoise → ℝ}
    {ξ₁CP ξ₁CM ξ₂CP ξ₂CM : Fin m → ΩNoise → ℝ} {ν : ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    {p₁ p₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise} (hx : x₁ = x₂)
    (hp : p₁.1 = p₂.1 ∧ ξ₁P p₁.2 = ξ₂P p₂.2 ∧ ξ₁M p₁.2 = ξ₂M p₂.2 ∧
      (∀ i, ξ₁CP i p₁.2 = ξ₂CP i p₂.2 ∧ ξ₁CM i p₁.2 = ξ₂CM i p₂.2)) :
    let O₁ := zerothOrderStochasticOracle P ξ₁P ξ₁M ξ₁CP ξ₁CM ν
    let O₂ := zerothOrderStochasticOracle P ξ₂P ξ₂M ξ₂CP ξ₂CM ν
    O₁.gradObj x₁ p₁ = O₂.gradObj x₂ p₂ ∧
      (∀ i, O₁.gradCon i x₁ p₁ = O₂.gradCon i x₂ p₂ ∧ O₁.valCon i x₁ p₁ = O₂.valCon i x₂ p₂) := by
  subst hx; obtain ⟨hs, hP, hM, hC⟩ := hp
  exact ⟨by simp [zerothOrderSingleGrad_apply, hs, hP, hM], fun i ↦
    ⟨by simp [zerothOrderSingleGrad_apply, hs, (hC i).1, (hC i).2], by simp [(hC i).2]⟩⟩

private lemma zerothOrderGoodStep_congr {d m : ℕ} {Ω : Type*} {P : BarrierProgram d m}
    {O₁ O₂ : StochasticOracle d m Ω} {η K : ℝ} {radVal radGrad bCon : Fin m → ℝ} {errBound : ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {n : ℕ} {b₁ b₂ : Fin n → Ω} (hx : x₁ = x₂)
    (hb : ∀ j : Fin n, O₁.gradObj x₁ (b₁ j) = O₂.gradObj x₂ (b₂ j) ∧
      (∀ i, O₁.gradCon i x₁ (b₁ j) = O₂.gradCon i x₂ (b₂ j) ∧
        O₁.valCon i x₁ (b₁ j) = O₂.valCon i x₂ (b₂ j))) :
    zerothOrderGoodStep P O₁ η K radVal radGrad bCon errBound x₁ n b₁ ↔
      zerothOrderGoodStep P O₂ η K radVal radGrad bCon errBound x₂ n b₂ := by
  obtain ⟨h0, hC, hV, hg⟩ := zerothOrderBatch_eq_of_noise η hb
  subst hx; simp only [zerothOrderGoodStep_iff]; rw [h0, hg]; simp_rw [fun i ↦ hC i, fun i ↦ hV i]

private lemma zerothOrderTraj_congr {d m : ℕ} [NeZero m] {Ω : Type*}
    {O₁ O₂ : StochasticOracle d m Ω} {η M₀ : ℝ} {M radVal radGrad bCon : Fin m → ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {T n : ℕ} {ω₁ ω₂ : Fin T → Fin n → Ω} (hx : x₁ = x₂)
    (hω : ∀ t : Fin T, ∀ j : Fin n, ∀ x, O₁.gradObj x (ω₁ t j) = O₂.gradObj x (ω₂ t j) ∧
      (∀ i, O₁.gradCon i x (ω₁ t j) = O₂.gradCon i x (ω₂ t j) ∧
        O₁.valCon i x (ω₁ t j) = O₂.valCon i x (ω₂ t j))) :
    ∀ t, zerothOrderTraj O₁ η M₀ M radVal radGrad bCon x₁ T n ω₁ t =
      zerothOrderTraj O₂ η M₀ M radVal radGrad bCon x₂ T n ω₂ t := by
  intro t; induction t with
  | zero => exact hx
  | succ t ih =>
    change (if ht : t < T then _ else _) = (if ht : t < T then _ else _)
    split_ifs with ht
    · obtain ⟨_, hC, hV, hg⟩ := zerothOrderBatch_eq_of_noise
          (x₁ := zerothOrderTraj O₁ η M₀ M radVal radGrad bCon x₁ T n ω₁ t)
          (x₂ := zerothOrderTraj O₂ η M₀ M radVal radGrad bCon x₂ T n ω₂ t) η fun j ↦ by
        rw [ih]; exact hω ⟨t, ht⟩ j _
      simp only [zerothOrderStep_apply]; rw [hg]; simp_rw [fun i ↦ hC i, fun i ↦ hV i]; rw [ih]
    · exact ih

private lemma zerothOrderTraj_indep_of_le {d m : ℕ} [NeZero m] {Ω : Type*}
    (O : StochasticOracle d m Ω) (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (T n : ℕ) {t : Fin T} {ω₁ ω₂ : Fin T → Fin n → Ω}
    (hω : ∀ s < t, ω₁ s = ω₂ s) :
    ∀ s ≤ t.1, zerothOrderTraj O η M₀ M radVal radGrad bCon x₀ T n ω₁ s =
      zerothOrderTraj O η M₀ M radVal radGrad bCon x₀ T n ω₂ s := by
  intro s; induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs; have hs_lt : s < t.1 := hs
    change (if ht : s < T then _ else _) = (if ht : s < T then _ else _)
    split_ifs with ht
    · rw [ih hs_lt.le, hω ⟨s, ht⟩ hs_lt]
    · exact ih hs_lt.le

private lemma zerothOrderRoundEnd_congr {d m : ℕ} [NeZero m] {Ω : Type*}
    {O₁ O₂ : StochasticOracle d m Ω} {η M₀ : ℝ} {M radVal radGrad bCon : Fin m → ℝ}
    {T n : ℕ} {x₁ x₂ : EuclideanSpace ℝ (Fin d)} {b₁ b₂ : Fin T → Fin n → Ω} (hx : x₁ = x₂)
    (hb : ∀ t : Fin T, ∀ j : Fin n, ∀ x, O₁.gradObj x (b₁ t j) = O₂.gradObj x (b₂ t j) ∧
      (∀ i, O₁.gradCon i x (b₁ t j) = O₂.gradCon i x (b₂ t j) ∧
        O₁.valCon i x (b₁ t j) = O₂.valCon i x (b₂ t j))) :
    zerothOrderRoundEnd O₁ η M₀ M radVal radGrad bCon T n x₁ b₁ =
      zerothOrderRoundEnd O₂ η M₀ M radVal radGrad bCon T n x₂ b₂ := by
  have htr := zerothOrderTraj_congr (O₁ := O₁) (O₂ := O₂) (η := η) (M₀ := M₀) (M := M)
    (radVal := radVal) (radGrad := radGrad) (bCon := bCon) (T := T) (n := n) hx hb
  simp only [zerothOrderRoundEnd_apply, weightedAvgIterate_apply]
  have hγ : ∀ t ∈ Finset.range T,
      let x₁t := zerothOrderTraj O₁ η M₀ M radVal radGrad bCon x₁ T n b₁ t
      let x₂t := zerothOrderTraj O₂ η M₀ M radVal radGrad bCon x₂ T n b₂ t
      (if ht : t < T then
        let g := oracleLBGradEst O₁ η x₁t n (b₁ ⟨t, ht⟩)
        adaptiveGamma η M₀ M
          (fun i ↦ -batchAvgScalar (O₁.valCon i x₁t) n (b₁ ⟨t, ht⟩) - radVal i)
          (fun i ↦ |dirProj (batchAvgVec (O₁.gradCon i x₁t) n (b₁ ⟨t, ht⟩)) g| +
            bCon i + radGrad i) g else 0) =
      (if ht : t < T then
        let g := oracleLBGradEst O₂ η x₂t n (b₂ ⟨t, ht⟩)
        adaptiveGamma η M₀ M
          (fun i ↦ -batchAvgScalar (O₂.valCon i x₂t) n (b₂ ⟨t, ht⟩) - radVal i)
          (fun i ↦ |dirProj (batchAvgVec (O₂.gradCon i x₂t) n (b₂ ⟨t, ht⟩)) g| +
            bCon i + radGrad i) g else 0) := fun t ht ↦ by
    have hlt := Finset.mem_range.mp ht
    obtain ⟨_, hC, hV, hg⟩ := zerothOrderBatch_eq_of_noise
      (x₁ := zerothOrderTraj O₁ η M₀ M radVal radGrad bCon x₁ T n b₁ t)
      (x₂ := zerothOrderTraj O₂ η M₀ M radVal radGrad bCon x₂ T n b₂ t) η fun j ↦ by
      rw [htr t]; exact hb ⟨t, hlt⟩ j _
    dsimp only; rw [dite_eq_left hlt, dite_eq_left hlt]
    rw [hg]; simp_rw [fun i ↦ hC i, fun i ↦ hV i]
  congr 1
  · congr 1; exact Finset.sum_congr rfl hγ
  · refine Finset.sum_congr rfl fun t ht ↦ ?_; rw [hγ t ht, htr (t + 1)]

private lemma zerothOrderMultiRoundStart_congr {d m : ℕ} [NeZero m] {Ω : Type*}
    {O₁ O₂ : ℕ → StochasticOracle d m Ω} {η₀ ω M₀ : ℝ} {M : Fin m → ℝ}
    {radVal radGrad bCon : ℕ → Fin m → ℝ} {T n : ℕ → ℕ} {K : ℕ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)}
    {W₁ W₂ : ∀ k : Fin (K + 1), Fin (T k) → Fin (n k) → Ω} (hx : x₁ = x₂)
    (hW : ∀ k : Fin (K + 1), ∀ t : Fin (T k), ∀ j : Fin (n k), ∀ z,
      (O₁ k).gradObj z (W₁ k t j) = (O₂ k).gradObj z (W₂ k t j) ∧
      (∀ i, (O₁ k).gradCon i z (W₁ k t j) = (O₂ k).gradCon i z (W₂ k t j) ∧
        (O₁ k).valCon i z (W₁ k t j) = (O₂ k).valCon i z (W₂ k t j))) :
    ∀ k, zerothOrderMultiRoundStart O₁ η₀ ω M₀ M radVal radGrad bCon T n K x₁ W₁ k =
      zerothOrderMultiRoundStart O₂ η₀ ω M₀ M radVal radGrad bCon T n K x₂ W₂ k := by
  intro k; induction k with
  | zero => exact hx
  | succ k ih =>
    change (if hk : k < K + 1 then _ else _) = (if hk : k < K + 1 then _ else _)
    split_ifs with hk
    · exact zerothOrderRoundEnd_congr ih (hW ⟨k, hk⟩)
    · exact ih

private lemma zerothOrderMultiRoundStart_indep_of_le {d m : ℕ} [NeZero m] {Ω : Type*}
    (O : ℕ → StochasticOracle d m Ω) (η₀ ω M₀ : ℝ) (M : Fin m → ℝ)
    (radVal radGrad bCon : ℕ → Fin m → ℝ) (T n : ℕ → ℕ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {k : Fin (K + 1)}
    {W₁ W₂ : ∀ r : Fin (K + 1), Fin (T r) → Fin (n r) → Ω}
    (hW : ∀ r < k, W₁ r = W₂ r) :
    ∀ s ≤ k.1, zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W₁ s =
      zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W₂ s := by
  intro s; induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs; have hs_lt : s < k.1 := hs
    change (if hk : s < K + 1 then _ else _) = (if hk : s < K + 1 then _ else _)
    split_ifs with hk
    · rw [ih hs_lt.le, hW ⟨s, hk⟩ hs_lt]
    · exact ih hs_lt.le

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.inf' hs (f · a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa [Finset.inf'_singleton] using hf i (Finset.mem_singleton_self i)
  | cons i s hi hs ih =>
    rw [show (fun a ↦ (Finset.cons i s hi).inf' _ (f · a)) =
      fun a ↦ (f i a) ⊓ (s.inf' hs (f · a)) from funext fun a ↦ Finset.inf'_cons hs _]
    exact (hf i (Finset.mem_cons_self i s)).inf (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma measurable_zerothOrderStep_and_good {d m : ℕ} [NeZero m] {ΩNoise : Type*}
    [MeasurableSpace ΩNoise] (P : BarrierProgram d m)
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    (ν η M₀ K : ℝ) (M radVal radGrad bCon : Fin m → ℝ) (errBound : ℝ) (n : ℕ)
    (hobj_cont : Continuous P.obj) (hcon_cont : ∀ i, Continuous (P.con i))
    (hξObjP : Measurable ξObjPlus) (hξObjM : Measurable ξObjMinus)
    (hξConP : ∀ i, Measurable (ξConPlus i)) (hξConM : ∀ i, Measurable (ξConMinus i)) :
    let State := EuclideanSpace ℝ (Fin d)
    let Batch := Fin n → Metric.sphere (0 : State) 1 × ΩNoise
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    Measurable (fun p : State × Batch ↦
        zerothOrderStep O η M₀ M radVal radGrad bCon p.1 n p.2) ∧
      Measurable (fun p : State × Batch ↦
        let g := oracleLBGradEst O η p.1 n p.2
        adaptiveGamma η M₀ M (fun i ↦ -batchAvgScalar (O.valCon i p.1) n p.2 - radVal i)
          (fun i ↦ |dirProj (batchAvgVec (O.gradCon i p.1) n p.2) g| + bCon i + radGrad i) g) ∧
      MeasurableSet {p : State × Batch |
        zerothOrderGoodStep P O η K radVal radGrad bCon errBound p.1 n p.2} := by
  let State := EuclideanSpace ℝ (Fin d); let Batch := Fin n → Metric.sphere (0 : State) 1 × ΩNoise
  let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
  let g₀ : State × Batch → State := fun p ↦ batchAvgVec (O.gradObj p.1) n p.2
  let gCon : Fin m → State × Batch → State := fun i p ↦ batchAvgVec (O.gradCon i p.1) n p.2
  let barAlpha : Fin m → State × Batch → ℝ := fun i p ↦ -batchAvgScalar (O.valCon i p.1) n p.2
  let g : State × Batch → State := fun p ↦ oracleLBGradEst O η p.1 n p.2
  let alphaLow : Fin m → State × Batch → ℝ := fun i p ↦ barAlpha i p - radVal i
  let thetaHat : Fin m → State × Batch → ℝ :=
    fun i p ↦ |dirProj (gCon i p) (g p)| + bCon i + radGrad i
  have hsingle : ∀ {f : State → ℝ} {ξP ξM : ΩNoise → ℝ}, Continuous f → Measurable ξP →
      Measurable ξM → Measurable (fun p : State × (Metric.sphere (0 : State) 1 × ΩNoise) ↦
        zerothOrderSingleGrad f ξP ξM ν p.1 p.2) := fun {f ξP ξM} hf hP hM ↦ by
    have hs : Measurable (fun p : State × (Metric.sphere (0 : State) 1 × ΩNoise) ↦
        (p.2.1 : State)) :=
      continuous_subtype_val.measurable.comp (measurable_fst.comp measurable_snd)
    have hf1 : Continuous (fun q : State × State ↦ f (q.1 + ν • q.2)) := by fun_prop
    have hsc := ((hf1.measurable.comp (measurable_fst.prodMk hs)).add
      (hP.comp (measurable_snd.comp measurable_snd))).sub
      ((hf.measurable.comp measurable_fst).add (hM.comp (measurable_snd.comp measurable_snd)))
    simpa only [zerothOrderSingleGrad_apply, Function.comp_def, Pi.add_apply, Pi.sub_apply] using
      continuous_smul.measurable.comp ((measurable_const (a := (d : ℝ) / ν)).prodMk
        (continuous_smul.measurable.comp (hsc.prodMk hs)))
  have hg₀ : Measurable g₀ := (Finset.measurable_sum Finset.univ fun j _ ↦
    (hsingle hobj_cont hξObjP hξObjM).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).const_smul (n : ℝ)⁻¹
  have hgCon : ∀ i, Measurable (gCon i) := fun i ↦ (Finset.measurable_sum Finset.univ fun j _ ↦
    (hsingle (hcon_cont i) (hξConP i) (hξConM i)).comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).const_smul (n : ℝ)⁻¹
  have hbar : ∀ i, Measurable (barAlpha i) := fun i ↦ measurable_neg.comp
    ((Finset.measurable_sum Finset.univ fun j _ ↦ ((hcon_cont i).measurable.comp measurable_fst).add
      ((hξConM i).comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))
    ).const_mul (n : ℝ)⁻¹)
  have hg : Measurable g := by
    simp only [g, oracleLBGradEst_def, lbGradEst_def]
    exact hg₀.add ((Finset.measurable_sum Finset.univ fun i _ ↦
      (hbar i).inv.smul (hgCon i)).const_smul η)
  have hdir : ∀ {v : State × Batch → State}, Measurable v →
      Measurable (fun p ↦ dirProj (v p) (g p)) := fun {v} hv ↦ by
    simp only [dirProj_def]
    exact Measurable.ite (hg (measurableSet_singleton 0)) measurable_const
      ((continuous_inner (𝕜 := ℝ)).measurable.comp (hv.prodMk ((hg.norm.inv).smul hg)))
  have hα : ∀ i, Measurable (alphaLow i) := fun i ↦ (hbar i).sub measurable_const
  have hθ : ∀ i, Measurable (thetaHat i) := fun i ↦
    ((continuous_abs.measurable.comp (hdir (hgCon i))).add measurable_const).add measurable_const
  have hm2 : Measurable (fun p ↦ localSmoothConst η M₀ M (alphaLow · p) (thetaHat · p)) := by
    simp only [localSmoothConst_def]
    exact (measurable_const.add ((Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.div (hα i)).const_mul (10 * η))).add ((Finset.measurable_sum Finset.univ
      fun i _ ↦ ((hθ i).pow_const 2).div ((hα i).pow_const 2)).const_mul (8 * η))
  have hinf := measurable_finset_inf' Finset.univ Finset.univ_nonempty
    (fun (i : Fin m) p ↦ stepSafetyBound (alphaLow i p) (thetaHat i p) (M i)) fun i _ ↦ by
      simp only [stepSafetyBound_def]
      exact (hα i).div (((continuous_abs.measurable.comp (hθ i)).const_mul 2).add
        (Real.continuous_sqrt.measurable.comp ((hα i).mul measurable_const)))
  have hgam : Measurable (fun p ↦ adaptiveGamma η M₀ M (alphaLow · p) (thetaHat · p) (g p)) := by
    simp only [adaptiveGamma_def]
    have hs : MeasurableSet {p : State × Batch | ∀ i, 0 < alphaLow i p} := by
      simpa only [Set.ofPred_forall] using
        MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_const (a := (0 : ℝ))) (hα i)
    exact Measurable.ite hs (Measurable.ite (hg (measurableSet_singleton 0)) hm2.inv
      ((hinf.div hg.norm).min hm2.inv)) measurable_const
  have hgrad_fn : ∀ f : State → ℝ, Measurable (∇ f) := fun f ↦
    (InnerProductSpace.toDual ℝ State).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  have hcon_neg : ∀ i, Measurable (fun p : State × Batch ↦ -P.con i p.1) :=
    fun i ↦ measurable_neg.comp ((hcon_cont i).measurable.comp measurable_fst)
  have hgradC_p : ∀ i, Measurable (fun p : State × Batch ↦ ∇ (P.con i) p.1) :=
    fun i ↦ (hgrad_fn (P.con i)).comp measurable_fst
  have hlb_p : Measurable (fun p : State × Batch ↦ P.logBarrierGrad η p.1) := by
    rw [show (fun p : State × Batch ↦ P.logBarrierGrad η p.1) = fun p ↦
        ∇ P.obj p.1 + η • ∑ i : Fin m, (-P.con i p.1)⁻¹ • ∇ (P.con i) p.1 from
      funext fun p ↦ BarrierProgram.logBarrierGrad_apply P η p.1]
    exact ((hgrad_fn P.obj).comp measurable_fst).add ((Finset.measurable_sum Finset.univ
      fun i _ ↦ (hcon_neg i).inv.smul (hgradC_p i)).const_smul η)
  refine ⟨measurable_fst.sub (hgam.smul hg), hgam, ?_⟩
  simp only [zerothOrderGoodStep_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i ↦ (measurableSet_le ((hcon_neg i).div_const 2) (hα i)).inter
      (measurableSet_le (hα i) (hcon_neg i))).inter
    ((MeasurableSet.iInter fun i ↦
        measurableSet_le (continuous_abs.measurable.comp (hdir (hgradC_p i))) (hθ i)).inter
      ((measurableSet_le hg₀.norm measurable_const).inter
        ((MeasurableSet.iInter fun i ↦ measurableSet_le (hgCon i).norm measurable_const).inter
          ((MeasurableSet.iInter fun i ↦ measurableSet_le ((hgCon i).sub (hgradC_p i)).norm
              (((hcon_neg i).mul_const K).div_const η)).inter
            ((MeasurableSet.iInter fun i ↦ measurableSet_le
                (continuous_abs.measurable.comp ((hbar i).sub (hcon_neg i)))
                (((hcon_neg i).div_const 2).min
                  (((hcon_neg i).pow_const 2).div_const (2 * η)))).inter
              ((MeasurableSet.iInter fun i ↦
                  measurableSet_le (continuous_abs.measurable.comp (hθ i)) measurable_const).inter
                (measurableSet_le (hg.sub hlb_p).norm measurable_const)))))))

private lemma measurable_zerothOrderTraj_pair {d m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    (O : StochasticOracle d m Ω) (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ) (T n : ℕ)
    (hstep : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → Ω) ↦
      zerothOrderStep O η M₀ M radVal radGrad bCon p.1 n p.2)) :
    ∀ t, Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin T → Fin n → Ω) ↦
      zerothOrderTraj O η M₀ M radVal radGrad bCon q.1 T n q.2 t) := by
  intro t; induction t with
  | zero => exact measurable_fst
  | succ t ih =>
    by_cases ht : t < T
    · rw [show (fun q : EuclideanSpace ℝ (Fin d) × (Fin T → Fin n → Ω) ↦
          zerothOrderTraj O η M₀ M radVal radGrad bCon q.1 T n q.2 (t + 1)) = fun q ↦
          zerothOrderStep O η M₀ M radVal radGrad bCon
            (zerothOrderTraj O η M₀ M radVal radGrad bCon q.1 T n q.2 t) n (q.2 ⟨t, ht⟩) from
        funext fun q ↦ by simp only [zerothOrderTraj, ht, ↓reduceDIte]]
      exact hstep.comp (ih.prodMk ((measurable_pi_apply (⟨t, ht⟩ : Fin T)).comp measurable_snd))
    · rw [show (fun q : EuclideanSpace ℝ (Fin d) × (Fin T → Fin n → Ω) ↦
          zerothOrderTraj O η M₀ M radVal radGrad bCon q.1 T n q.2 (t + 1)) = fun q ↦
          zerothOrderTraj O η M₀ M radVal radGrad bCon q.1 T n q.2 t from
        funext fun q ↦ by simp only [zerothOrderTraj, ht, ↓reduceDIte]]
      exact ih

private lemma measurable_zerothOrderRoundEnd {d m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    (O : StochasticOracle d m Ω) (η M₀ : ℝ) (M radVal radGrad bCon : Fin m → ℝ) (T n : ℕ)
    (hstep : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → Ω) ↦
      zerothOrderStep O η M₀ M radVal radGrad bCon p.1 n p.2))
    (hgam : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → Ω) ↦
      let g := oracleLBGradEst O η p.1 n p.2
      adaptiveGamma η M₀ M (fun i ↦ -batchAvgScalar (O.valCon i p.1) n p.2 - radVal i)
        (fun i ↦ |dirProj (batchAvgVec (O.gradCon i p.1) n p.2) g| + bCon i + radGrad i) g)) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin T → Fin n → Ω) ↦
      zerothOrderRoundEnd O η M₀ M radVal radGrad bCon T n q.1 q.2) := by
  have htr := measurable_zerothOrderTraj_pair O η M₀ M radVal radGrad bCon T n hstep
  have hγ : ∀ t : ℕ, Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin T → Fin n → Ω) ↦
      let x := zerothOrderTraj O η M₀ M radVal radGrad bCon q.1 T n q.2
      if ht : t < T then
        let g := oracleLBGradEst O η (x t) n (q.2 ⟨t, ht⟩)
        adaptiveGamma η M₀ M (fun i ↦ -batchAvgScalar (O.valCon i (x t)) n (q.2 ⟨t, ht⟩) -
          radVal i) (fun i ↦ |dirProj (batchAvgVec (O.gradCon i (x t)) n (q.2 ⟨t, ht⟩)) g| +
            bCon i + radGrad i) g else 0) := fun t ↦ by
    by_cases ht : t < T
    · have h1 : Measurable ((fun p : EuclideanSpace ℝ (Fin d) × (Fin n → Ω) ↦
          let g := oracleLBGradEst O η p.1 n p.2
          adaptiveGamma η M₀ M (fun i ↦ -batchAvgScalar (O.valCon i p.1) n p.2 - radVal i)
            (fun i ↦ |dirProj (batchAvgVec (O.gradCon i p.1) n p.2) g| + bCon i + radGrad i) g) ∘
          fun q : EuclideanSpace ℝ (Fin d) × (Fin T → Fin n → Ω) ↦
            (zerothOrderTraj O η M₀ M radVal radGrad bCon q.1 T n q.2 t, q.2 ⟨t, ht⟩)) :=
        hgam.comp ((htr t).prodMk ((measurable_pi_apply (⟨t, ht⟩ : Fin T)).comp measurable_snd))
      exact Eq.mp (congrArg Measurable (funext fun q ↦ (dite_eq_left ht).symm)) h1
    · exact Eq.mp (congrArg Measurable (funext fun q ↦ (dite_eq_right ht).symm)) measurable_const
  have hsum := ((Finset.measurable_sum (Finset.range T) fun t _ ↦ hγ t).inv).smul
    (Finset.measurable_sum (Finset.range T) fun t _ ↦ (hγ t).smul (htr (t + 1)))
  exact Eq.mp (congrArg Measurable (funext fun q ↦ by
    simp only [zerothOrderRoundEnd_apply, weightedAvgIterate_apply]; rfl)) hsum

private lemma measurable_zerothOrderMultiRoundStart {d m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] (O : ℕ → StochasticOracle d m Ω) (η₀ ω M₀ : ℝ) (M : Fin m → ℝ)
    (radVal radGrad bCon : ℕ → Fin m → ℝ) (T n : ℕ → ℕ) (K : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hstep : ∀ k, Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin (n k) → Ω) ↦
      zerothOrderStep (O k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
        p.1 (n k) p.2))
    (hgam : ∀ k, Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin (n k) → Ω) ↦
      let g := oracleLBGradEst (O k) (etaSchedule η₀ ω k) p.1 (n k) p.2
      adaptiveGamma (etaSchedule η₀ ω k) M₀ M
        (fun i ↦ -batchAvgScalar ((O k).valCon i p.1) (n k) p.2 - radVal k i)
        (fun i ↦ |dirProj (batchAvgVec ((O k).gradCon i p.1) (n k) p.2) g| +
          bCon k i + radGrad k i) g)) :
    ∀ k, Measurable (fun W : (∀ r : Fin (K + 1), Fin (T r) → Fin (n r) → Ω) ↦
      zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W k) := by
  intro k; induction k with
  | zero =>
    rw [show (fun W ↦ zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W 0) =
      fun _ ↦ x₀ from funext fun W ↦ zerothOrderMultiRoundStart_zero _ _ _ _ _ _ _ _ _ _ _ _ W]
    exact measurable_const
  | succ k ih =>
    by_cases hk : k < K + 1
    · rw [show (fun W ↦
          zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W (k + 1)) =
        ((fun q : EuclideanSpace ℝ (Fin d) × (Fin (T k) → Fin (n k) → Ω) ↦
          zerothOrderRoundEnd (O k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
            (T k) (n k) q.1 q.2) ∘
        fun W ↦ (zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W k,
          W ⟨k, hk⟩)) from funext fun W ↦ by
        rw [zerothOrderMultiRoundStart_succ, dite_eq_left hk]; rfl]
      exact (measurable_zerothOrderRoundEnd (O k) (etaSchedule η₀ ω k) M₀ M (radVal k)
        (radGrad k) (bCon k) (T k) (n k) (hstep k) (hgam k)).comp
        (ih.prodMk (measurable_pi_apply (⟨k, hk⟩ : Fin (K + 1))))
    · rw [show (fun W ↦
          zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W (k + 1)) =
        fun W ↦ zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀ W k from
        funext fun W ↦ by rw [zerothOrderMultiRoundStart_succ, dite_eq_right hk]]
      exact ih

private lemma probReal_pi_stopped_good_ge {N : ℕ} {X : Type*} {B : Fin (N + 1) → Type*}
    [∀ t, MeasurableSpace (B t)] {μB : ∀ t, Measure (B t)} [∀ t, IsProbabilityMeasure (μB t)]
    (traj : (∀ t, B t) → ℕ → X) (goodStep : ∀ t : Fin (N + 1), X → B t → Prop)
    (Inv : ℕ → X → Prop)
    (hinv : ∀ (ω : ∀ t, B t) (t : Fin (N + 1)),
      (∀ s < t, goodStep s (traj ω s.1) (ω s)) → Inv t.1 (traj ω t.1))
    (htraj_indep : ∀ (t : Fin (N + 1)) (ω₁ ω₂ : ∀ s, B s),
      (∀ s < t, ω₁ s = ω₂ s) → ∀ s ≤ t.1, traj ω₁ s = traj ω₂ s)
    (hgood_meas : ∀ t : Fin (N + 1), MeasurableSet {ω | goodStep t (traj ω t.1) (ω t)})
    (δ : Fin (N + 1) → ℝ) (hδ_nn : ∀ t, 0 ≤ δ t)
    (hbad_step : ∀ (t : Fin (N + 1)) (x : X),
      Inv t.1 x → (μB t).real {b | ¬ goodStep t x b} ≤ δ t) :
    1 - ∑ t : Fin (N + 1), δ t ≤
      (Measure.pi μB).real {ω | ∀ t : Fin (N + 1), goodStep t (traj ω t.1) (ω t)} := by
  classical
  let good : Fin (N + 1) → Set (∀ t, B t) := fun t ↦ {ω | goodStep t (traj ω t.1) (ω t)}
  let badStop : Fin (N + 1) → Set (∀ t, B t) :=
    fun t ↦ (⋂ s ∈ Finset.univ.filter (· < t), good s) ∩ (good t)ᶜ
  let goodAll : Set (∀ t, B t) := {ω | ∀ t, ω ∈ good t}
  have hcompl_sub : goodAllᶜ ⊆ ⋃ t : Fin (N + 1), badStop t := fun ω hω ↦ by
    have hex : ∃ k : ℕ, ∃ hk : k < N + 1, ω ∉ good ⟨k, hk⟩ := by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, goodAll] at hω
      obtain ⟨t, ht⟩ := hω; exact ⟨t.1, t.2, ht⟩
    obtain ⟨hk₀, hbad₀⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨⟨Nat.find hex, hk₀⟩, Set.mem_iInter₂.mpr fun s hs ↦ ?_, hbad₀⟩
    by_contra hs_bad; exact Nat.find_min hex (Finset.mem_filter.mp hs).2 ⟨s.2, hs_bad⟩
  have hbad_meas : ∀ t, MeasurableSet (badStop t) := fun t ↦
    (MeasurableSet.biInter (Finset.univ.filter (· < t)).countable_toSet fun s _ ↦
      hgood_meas s).inter (hgood_meas t).compl
  have hbad_le : ∀ t : Fin (N + 1), (Measure.pi μB).real (badStop t) ≤ δ t := fun t ↦ by
    let e := MeasurableEquiv.piFinSuccAbove B t
    let μrest := Measure.pi (fun j : Fin N ↦ μB (t.succAbove j))
    have heq_m : (Measure.pi μB) (badStop t) =
        ∫⁻ v, (μB t) ((fun b ↦ (b, v)) ⁻¹' (e.symm ⁻¹' badStop t)) ∂μrest := by
      rw [← (measurePreserving_piFinSuccAbove μB t).symm.map_eq,
        Measure.map_apply e.symm.measurable (hbad_meas t),
        Measure.prod_apply_symm (e.symm.measurable (hbad_meas t))]
    have hBt_ne : Nonempty (B t) := by
      by_contra h; rw [not_nonempty_iff] at h
      have h1 := measure_univ (μ := μB t); rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
      exact zero_ne_one h1
    let b₀ : B t := Classical.arbitrary (B t)
    have hslice : ∀ v, (μB t) ((fun b ↦ (b, v)) ⁻¹' (e.symm ⁻¹' badStop t)) ≤
        ENNReal.ofReal (δ t) := fun v ↦ by
      let ω₀ := e.symm (b₀, v)
      have hcoord : ∀ b s, s ≠ t → e.symm (b, v) s = ω₀ s := fun b s hst ↦ by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hst
        simp only [ω₀, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_succAbove]
      have hpre_eq : ∀ b s, s < t → (e.symm (b, v) ∈ good s ↔ ω₀ ∈ good s) := fun b s hst ↦ by
        have htr := htraj_indep s (e.symm (b, v)) ω₀
          (fun r hrs ↦ hcoord b r (ne_of_lt (hrs.trans hst))) s.1 le_rfl
        simp only [good, Set.mem_ofPred_eq, htr, hcoord b s (ne_of_lt hst)]
      by_cases hpre : ∀ s < t, ω₀ ∈ good s
      · have hsub : (fun b ↦ (b, v)) ⁻¹' (e.symm ⁻¹' badStop t) ⊆
            {b | ¬ goodStep t (traj ω₀ t.1) b} := fun b hb ↦ by
          have htr := htraj_indep t (e.symm (b, v)) ω₀ (fun s hst ↦ hcoord b s (ne_of_lt hst))
            t.1 le_rfl
          have hct : e.symm (b, v) t = b := by
            simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
              Fin.insertNth_apply_same]
          have hb2 : ¬ goodStep t (traj (e.symm (b, v)) t.1) (e.symm (b, v) t) := hb.2
          simp only [htr, hct] at hb2; exact hb2
        refine (measure_mono hsub).trans ?_
        rw [← ENNReal.ofReal_toReal (measure_ne_top (μB t) _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal (hbad_step t (traj ω₀ t.1) (hinv ω₀ t hpre))
      · have hempty : (fun b ↦ (b, v)) ⁻¹' (e.symm ⁻¹' badStop t) = ∅ :=
          Set.eq_empty_of_forall_notMem fun b hb ↦ hpre fun s hst ↦
            (hpre_eq b s hst).mp (Set.mem_iInter₂.mp hb.1 s (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hst⟩))
        rw [hempty, measure_empty]; exact bot_le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (heq_m ▸
      (lintegral_mono hslice).trans (by simp))).trans_eq (ENNReal.toReal_ofReal (hδ_nn t))
  have huniv : (1 : ℝ) ≤ (Measure.pi μB).real goodAll + (Measure.pi μB).real goodAllᶜ :=
    (probReal_univ (μ := Measure.pi μB)).symm.trans_le
      ((Set.union_compl_self goodAll ▸ measureReal_union_le goodAll goodAllᶜ))
  have hbad_sum : (Measure.pi μB).real goodAllᶜ ≤ ∑ t : Fin (N + 1), δ t :=
    (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans
      ((measureReal_iUnion_fintype_le badStop).trans (Finset.sum_le_sum fun t _ ↦ hbad_le t))
  have hgoodAll_eq : goodAll = {ω | ∀ t, goodStep t (traj ω t.1) (ω t)} := rfl
  rw [← hgoodAll_eq]; linarith [huniv, hbad_sum]

private lemma ae_eq_batch_noise {d m : ℕ} [NeZero d] {ΩNoise : Type*} [MeasurableSpace ΩNoise]
    {μNoise : Measure ΩNoise} [IsProbabilityMeasure μNoise]
    {ξ₁P ξ₁M ξ₂P ξ₂M : ΩNoise → ℝ} {ξ₁CP ξ₁CM ξ₂CP ξ₂CM : Fin m → ΩNoise → ℝ}
    (hP : ξ₁P =ᵐ[μNoise] ξ₂P) (hM : ξ₁M =ᵐ[μNoise] ξ₂M)
    (hCP : ∀ i, ξ₁CP i =ᵐ[μNoise] ξ₂CP i) (hCM : ∀ i, ξ₁CM i =ᵐ[μNoise] ξ₂CM i) (n : ℕ) :
    ∀ᵐ b ∂(batchMeasure (uniformSphereNoiseMeasure d μNoise) n), ∀ j : Fin n,
      ξ₁P (b j).2 = ξ₂P (b j).2 ∧ ξ₁M (b j).2 = ξ₂M (b j).2 ∧
      (∀ i, ξ₁CP i (b j).2 = ξ₂CP i (b j).2 ∧ ξ₁CM i (b j).2 = ξ₂CM i (b j).2) := by
  rw [ae_all_iff]; intro j
  have hqmp : QuasiMeasurePreserving
      (fun b : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise ↦ (b j).2)
      (batchMeasure (uniformSphereNoiseMeasure d μNoise) n) μNoise :=
    measurePreserving_snd.quasiMeasurePreserving.comp
      (measurePreserving_eval_batchMeasure _ n j).quasiMeasurePreserving
  have h3 : ∀ᵐ b ∂(batchMeasure (uniformSphereNoiseMeasure d μNoise) n),
      ∀ i, ξ₁CP i (b j).2 = ξ₂CP i (b j).2 ∧ ξ₁CM i (b j).2 = ξ₂CM i (b j).2 := by
    rw [ae_all_iff]; intro i; exact (hqmp.ae_eq_comp (hCP i)).and (hqmp.ae_eq_comp (hCM i))
  exact (hqmp.ae_eq_comp hP).and ((hqmp.ae_eq_comp hM).and h3)

/-- Single-round probability lifting: from a per-step good-event probability `≥ 1 - δStep` on the
keeping-distance invariant set, all `T` steps succeed and stay strictly feasible with slack
`≥ 2 * c * η` with probability `≥ 1 - T * δStep`. -/
theorem probReal_zerothOrder_round_goodSteps_ge {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {ν η L₀ M₀ β ρ l K : ℝ} {L M radVal radGrad : Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {T n : ℕ} {errBound δStep : ℝ}
    (hT_pos : 0 < T) (hobj_cont : Continuous P.obj) (hcon_cont : ∀ i, Continuous (P.con i))
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hmfcq : P.HasExtendedMFCQ β ρ l)
    (hη : 0 < η) (hηρ : η ≤ ρ) (hK : 0 < K) (hlK : l ≤ K) (hL_K : ∀ i, L i ≤ K)
    (hδ_nn : 0 ≤ δStep)
    (hξObjP : AEMeasurable ξObjPlus μNoise) (hξObjM : AEMeasurable ξObjMinus μNoise)
    (hξConP : ∀ i, AEMeasurable (ξConPlus i) μNoise)
    (hξConM : ∀ i, AEMeasurable (ξConMinus i) μNoise)
    (hx₀ : ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i x₀)
    (hstep_prob : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ P.strictFeasibleSet →
      (∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i x) →
      1 - δStep ≤ (batchMeasure (uniformSphereNoiseMeasure d μNoise) n).real
        {b | zerothOrderGoodStep P
          (zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν)
          η K radVal radGrad (fun i ↦ ν * M i) errBound x n b}) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let x := zerothOrderTraj O η M₀ M radVal radGrad (fun i ↦ ν * M i) x₀ T n
    1 - (T : ℝ) * δStep ≤ (zerothOrderTrajMeasure d μNoise T n).real {ω |
      (∀ t : Fin T, zerothOrderGoodStep P O η K radVal radGrad (fun i ↦ ν * M i) errBound
        (x ω t.1) n (ω t)) ∧
      (∀ t ≤ T, x ω t ∈ P.strictFeasibleSet ∧
        ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x ω t))} := by
  obtain ⟨N, rfl⟩ : ∃ N, T = N + 1 := ⟨T - 1, (Nat.sub_add_cancel hT_pos).symm⟩
  let ξObjP' := hξObjP.mk ξObjPlus; let ξObjM' := hξObjM.mk ξObjMinus
  let ξConP' : Fin m → ΩNoise → ℝ := fun i ↦ (hξConP i).mk (ξConPlus i)
  let ξConM' : Fin m → ΩNoise → ℝ := fun i ↦ (hξConM i).mk (ξConMinus i)
  let bCon := fun i ↦ ν * M i
  let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
  let O' := zerothOrderStochasticOracle P ξObjP' ξObjM' ξConP' ξConM' ν
  let x := zerothOrderTraj O η M₀ M radVal radGrad bCon x₀ (N + 1) n
  let x' := zerothOrderTraj O' η M₀ M radVal radGrad bCon x₀ (N + 1) n
  let good := zerothOrderGoodStep P O η K radVal radGrad bCon errBound
  let good' := zerothOrderGoodStep P O' η K radVal radGrad bCon errBound
  have hkd_prefix : ∀ ω T', T' ≤ N + 1 →
      (∀ t < T', ∀ ht : t < N + 1, good' (x' ω t) n (ω ⟨t, ht⟩)) →
      (∀ t ≤ T', x' ω t ∈ P.strictFeasibleSet ∧
        ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x' ω t)) := fun ω T' hT' hpre ↦ by
    let g₀' := fun t ↦ if ht : t < N + 1 then
      batchAvgVec (O'.gradObj (x' ω t)) n (ω ⟨t, ht⟩) else 0
    let gCon' := fun t i ↦
      if ht : t < N + 1 then batchAvgVec (O'.gradCon i (x' ω t)) n (ω ⟨t, ht⟩) else 0
    let barAlpha' := fun t i ↦
      if ht : t < N + 1 then -batchAvgScalar (O'.valCon i (x' ω t)) n (ω ⟨t, ht⟩) else 0
    let alphaLow' := fun t i ↦ barAlpha' t i - radVal i
    let g' := fun t ↦ lbGradEst η (g₀' t) (gCon' t) (barAlpha' t)
    let thetaHat' := fun t i ↦ |dirProj (gCon' t i) (g' t)| + bCon i + radGrad i
    have hstep_eq : ∀ t < T', x' ω (t + 1) =
        x' ω t - adaptiveGamma η M₀ M (alphaLow' t) (thetaHat' t) (g' t) • g' t := fun t ht ↦ by
      have htM := lt_of_lt_of_le ht hT'; change (if _ : t < N + 1 then _ else _) = _
      simp only [x', g₀', gCon', barAlpha', alphaLow', g', thetaHat', htM, ↓reduceDIte,
        zerothOrderStep_apply, oracleLBGradEst_apply]
    have hgood6 : ∀ t < T',
        (∀ i, (-P.con i (x' ω t)) / 2 ≤ alphaLow' t i ∧ alphaLow' t i ≤ -P.con i (x' ω t)) ∧
        (∀ i, |dirProj (∇ (P.con i) (x' ω t)) (g' t)| ≤ thetaHat' t i) ∧
        ‖g₀' t‖ ≤ K ∧ (∀ i, ‖gCon' t i‖ ≤ K) ∧
        (∀ i ∈ P.approxActiveSet ρ (x' ω t),
          ‖gCon' t i - ∇ (P.con i) (x' ω t)‖ ≤ (-P.con i (x' ω t)) * K / η) ∧
        (∀ i, |barAlpha' t i - (-P.con i (x' ω t))| ≤
          min ((-P.con i (x' ω t)) / 2) ((-P.con i (x' ω t)) ^ 2 / (2 * η))) := fun t ht ↦ by
      have htM := lt_of_lt_of_le ht hT'; have hg_t := hpre t ht htM
      simp only [good', zerothOrderGoodStep_iff, g₀', gCon', barAlpha', alphaLow', g', thetaHat',
        htM, ↓reduceDIte, oracleLBGradEst_apply] at hg_t ⊢
      exact ⟨hg_t.1, hg_t.2.1, hg_t.2.2.1, hg_t.2.2.2.1, fun i _ ↦ hg_t.2.2.2.2.1 i,
        hg_t.2.2.2.2.2.1⟩
    have hkd := forall_alphaLow_ge_of_good (x' ω) g' g₀' gCon' barAlpha' alphaLow' thetaHat' T'
      hx₀ hcon_cont hls hmfcq hη hηρ hK hlK hL_K hstep_eq (fun _ _ ↦ rfl)
      (fun t ht ↦ (hgood6 t ht).1) (fun t ht ↦ (hgood6 t ht).2.1)
      (fun t ht ↦ (hgood6 t ht).2.2.1) (fun t ht ↦ (hgood6 t ht).2.2.2.1)
      (fun t ht ↦ (hgood6 t ht).2.2.2.2.1) (fun t ht ↦ (hgood6 t ht).2.2.2.2.2)
    exact fun t ht ↦ ⟨hkd.1 t ht, hkd.2.1 t ht⟩
  have hm := measurable_zerothOrderStep_and_good P ν η M₀ K M radVal radGrad bCon errBound n
    hobj_cont hcon_cont hξObjP.measurable_mk hξObjM.measurable_mk
    (fun i ↦ (hξConP i).measurable_mk) (fun i ↦ (hξConM i).measurable_mk)
  have htraj_m := measurable_zerothOrderTraj_pair O' η M₀ M radVal radGrad bCon (N + 1) n hm.1
  have hgood_m : ∀ t : Fin (N + 1), MeasurableSet {ω | good' (x' ω t.1) n (ω t)} := fun t ↦
    hm.2.2.preimage (((htraj_m t.1).comp (measurable_const.prodMk measurable_id)).prodMk
      (measurable_pi_apply t))
  have hae_b := ae_eq_batch_noise (d := d) hξObjP.ae_eq_mk hξObjM.ae_eq_mk
    (fun i ↦ (hξConP i).ae_eq_mk) (fun i ↦ (hξConM i).ae_eq_mk) n
  have hbad_step : ∀ (_t : Fin (N + 1)) (z : EuclideanSpace ℝ (Fin d)),
      (z ∈ P.strictFeasibleSet ∧ ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i z) →
      (batchMeasure (uniformSphereNoiseMeasure d μNoise) n).real
        {b | ¬ good' z n b} ≤ δStep := fun _t z hz ↦ by
    have hgood_sub : MeasurableSet {b | good' z n b} :=
      hm.2.2.preimage (measurable_const.prodMk measurable_id)
    have hcongr : {b | good z n b} =ᵐ[batchMeasure (uniformSphereNoiseMeasure d μNoise) n]
        {b | good' z n b} := hae_b.mono fun b hb ↦ by
      simp only [Set.mem_ofPred_eq]
      exact zerothOrderGoodStep_congr rfl fun j ↦
        zerothOrderOracle_point_congr rfl ⟨rfl, hb j⟩
    have hprob := (hstep_prob z hz.1 hz.2).trans (le_of_eq (measureReal_congr hcongr))
    rw [show {b | ¬ good' z n b} = {b | good' z n b}ᶜ by rfl,
      probReal_compl_eq_one_sub hgood_sub]; linarith
  have hpi := probReal_pi_stopped_good_ge x' (fun (_t : Fin (N + 1)) z b ↦ good' z n b)
    (fun _t z ↦ z ∈ P.strictFeasibleSet ∧ ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i z)
    (fun ω t hpre ↦ hkd_prefix ω t.1 t.2.le (fun s hs hsM ↦ hpre ⟨s, hsM⟩ hs) t.1 le_rfl)
    (fun t ω₁ ω₂ hω s hs ↦ zerothOrderTraj_indep_of_le O' η M₀ M radVal radGrad bCon x₀
      (N + 1) n hω s hs)
    hgood_m (fun _ ↦ δStep) (fun _ ↦ hδ_nn) hbad_step
  have hsub_all : {ω | ∀ t : Fin (N + 1), good' (x' ω t.1) n (ω t)} ⊆
      {ω | (∀ t : Fin (N + 1), good' (x' ω t.1) n (ω t)) ∧ (∀ t ≤ N + 1,
        x' ω t ∈ P.strictFeasibleSet ∧
          ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x' ω t))} :=
    fun ω hω ↦ ⟨hω, hkd_prefix ω (N + 1) le_rfl (fun t ht _ ↦ hω ⟨t, ht⟩)⟩
  have hmain : 1 - ((N + 1 : ℕ) : ℝ) * δStep ≤
      (zerothOrderTrajMeasure d μNoise (N + 1) n).real
        {ω | (∀ t : Fin (N + 1), good' (x' ω t.1) n (ω t)) ∧ (∀ t ≤ N + 1,
          x' ω t ∈ P.strictFeasibleSet ∧
            ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x' ω t))} := by
    rw [zerothOrderTrajMeasure_def]
    exact ((le_of_eq (by simp)).trans hpi).trans (measureReal_mono hsub_all (measure_ne_top _ _))
  have hae_traj : ∀ᵐ ω ∂(zerothOrderTrajMeasure d μNoise (N + 1) n), ∀ t : Fin (N + 1),
      ∀ j : Fin n, ξObjPlus (ω t j).2 = ξObjP' (ω t j).2 ∧
        ξObjMinus (ω t j).2 = ξObjM' (ω t j).2 ∧
        (∀ i, ξConPlus i (ω t j).2 = ξConP' i (ω t j).2 ∧
          ξConMinus i (ω t j).2 = ξConM' i (ω t j).2) := by
    rw [ae_all_iff]; intro t; rw [zerothOrderTrajMeasure_def]
    exact (measurePreserving_eval
      (fun _ : Fin (N + 1) ↦ batchMeasure (uniformSphereNoiseMeasure d μNoise) n) t
      ).quasiMeasurePreserving.ae hae_b
  have hset_traj : {ω | (∀ t : Fin (N + 1), good (x ω t.1) n (ω t)) ∧ (∀ t ≤ N + 1,
        x ω t ∈ P.strictFeasibleSet ∧ ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x ω t))} =ᵐ[
        zerothOrderTrajMeasure d μNoise (N + 1) n]
      {ω | (∀ t : Fin (N + 1), good' (x' ω t.1) n (ω t)) ∧ (∀ t ≤ N + 1,
        x' ω t ∈ P.strictFeasibleSet ∧
          ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x' ω t))} :=
    hae_traj.mono fun ω hω ↦ by
      have htr := zerothOrderTraj_congr (O₁ := O) (O₂ := O') (η := η) (M₀ := M₀) (M := M)
        (radVal := radVal) (radGrad := radGrad) (bCon := bCon) (x₁ := x₀) (x₂ := x₀)
        (T := N + 1) (n := n) rfl fun t j z ↦ zerothOrderOracle_point_congr rfl ⟨rfl, hω t j⟩
      have hg : ∀ t : Fin (N + 1), good (x ω t.1) n (ω t) ↔ good' (x' ω t.1) n (ω t) := fun t ↦
        zerothOrderGoodStep_congr (htr t.1) fun j ↦
          zerothOrderOracle_point_congr (htr t.1) ⟨rfl, hω t j⟩
      simp only [Set.mem_ofPred_eq]
      exact and_congr (forall_congr' hg)
        (forall₂_congr fun t _ ↦ by dsimp only [x, x']; rw [htr t])
  dsimp only; rw [measureReal_congr hset_traj]; exact hmain

private lemma zerothOrder_goodStep_gamma_bounds {d m : ℕ} [NeZero m] {Ω : Type*}
    {P : BarrierProgram d m} {O : StochasticOracle d m Ω}
    {η L₀ M₀ Mmax l K errBound : ℝ} {L M radVal radGrad bCon : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {n : ℕ} {b : Fin n → Ω}
    (hx : x ∈ P.strictFeasibleSet) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hM₀_le : M₀ ≤ Mmax) (hM_le : ∀ i, M i ≤ Mmax) (hη : 0 < η) (hl : 0 < l) (hK : 0 < K)
    (hslack : ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i x)
    (hgood : zerothOrderGoodStep P O η K radVal radGrad bCon errBound x n b) :
    let gCon := fun i ↦ batchAvgVec (O.gradCon i x) n b
    let barAlpha := fun i ↦ -batchAvgScalar (O.valCon i x) n b
    let g := oracleLBGradEst O η x n b
    let γ := adaptiveGamma η M₀ M (fun i ↦ barAlpha i - radVal i)
      (fun i ↦ |dirProj (gCon i) g| + bCon i + radGrad i) g
    gammaLowerConst m (boundaryConstC l K m) K Mmax η * η ≤ γ ∧
      γ ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i x) (fun i ↦ dirProj (∇ (P.con i) x) g))⁻¹ ∧
      ∀ i, γ * ‖g‖ ≤ stepSafetyBound (-P.con i x) (dirProj (∇ (P.con i) x) g) (M i) := by
  intro gCon barAlpha g γ
  set c := boundaryConstC l K m; have hc_pos : 0 < c := boundaryConstC_pos hl hK m
  have hα_low : ∀ i, c * η ≤ barAlpha i - radVal i := fun i ↦ by linarith [hslack i, (hgood.1 i).1]
  have hbar_ge : ∀ i, c * η ≤ barAlpha i := fun i ↦ by
    linarith [hslack i, (abs_le.mp ((hgood.2.2.2.2.2.1 i).trans (min_le_left _ _))).1]
  have hg_norm : ‖g‖ ≤ K * (1 + (m : ℝ) / c) := by
    dsimp only [g]; rw [oracleLBGradEst_apply]
    exact norm_lbGradEst_le hη hc_pos hgood.2.2.1 hgood.2.2.2.1 hbar_ge
  have hα_pos : ∀ i, 0 < barAlpha i - radVal i := fun i ↦
    lt_of_lt_of_le (mul_pos hc_pos hη) (hα_low i)
  have hm2_mono := localSmoothConst_le_of_le (M₀ := M₀) hη.le (fun i ↦ (hls.2.2.2.1 i).le)
    hα_pos (fun i ↦ (hgood.1 i).2) (fun i ↦ (hgood.2.1 i).trans (le_abs_self _))
  have hm2_pos := localSmoothConst_pos (theta := fun i ↦ dirProj (∇ (P.con i) x) g)
    hls.2.1 hη.le (fun i ↦ (hls.2.2.2.1 i).le) (fun i ↦ neg_pos.mpr (hx i))
  exact ⟨adaptiveGamma_ge_gammaLowerConst_mul hη hc_pos hK hls.2.1 hM₀_le hls.2.2.2.1 hM_le
      hα_low hgood.2.2.2.2.2.2.1 hg_norm,
    (adaptiveGamma_le_inv_localSmoothConst hα_pos g).trans (inv_anti₀ hm2_pos hm2_mono),
    fun i ↦ (adaptiveGamma_mul_norm_le_stepSafetyBound hα_pos g i).trans
      (stepSafetyBound_mono (hα_pos i) (hgood.1 i).2 ((hgood.2.1 i).trans (le_abs_self _))
        (hls.2.2.2.1 i))⟩

private lemma zerothOrder_step_gamma_traj {d m : ℕ} [NeZero m] {Ω : Type*}
    {P : BarrierProgram d m} {O : StochasticOracle d m Ω}
    {η L₀ M₀ Mmax l K ν errBound : ℝ} {L M radVal radGrad : Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {T n : ℕ} (ω : Fin T → Fin n → Ω)
    (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax)
    (hη : 0 < η) (hl : 0 < l) (hK : 0 < K)
    (hgood : ∀ t : Fin T, zerothOrderGoodStep P O η K radVal radGrad (fun i ↦ ν * M i) errBound
      (zerothOrderTraj O η M₀ M radVal radGrad (fun i ↦ ν * M i) x₀ T n ω t.1) n (ω t))
    (hinv : ∀ t ≤ T,
      zerothOrderTraj O η M₀ M radVal radGrad (fun i ↦ ν * M i) x₀ T n ω t ∈ P.strictFeasibleSet ∧
      ∀ i, 2 * boundaryConstC l K m * η ≤
        -P.con i (zerothOrderTraj O η M₀ M radVal radGrad (fun i ↦ ν * M i) x₀ T n ω t)) :
    let x := zerothOrderTraj O η M₀ M radVal radGrad (fun i ↦ ν * M i) x₀ T n ω
    let g := fun t ↦ if ht : t < T then oracleLBGradEst O η (x t) n (ω ⟨t, ht⟩) else 0
    let γ := fun t ↦ if ht : t < T then adaptiveGamma η M₀ M
      (fun i ↦ -batchAvgScalar (O.valCon i (x t)) n (ω ⟨t, ht⟩) - radVal i)
      (fun i ↦ |dirProj (batchAvgVec (O.gradCon i (x t)) n (ω ⟨t, ht⟩)) (g t)| +
        ν * M i + radGrad i) (g t) else 0
    (∀ t < T, x (t + 1) = x t - γ t • g t) ∧
    (∀ t < T, gammaLowerConst m (boundaryConstC l K m) K Mmax η * η ≤ γ t ∧
      γ t ≤ (localSmoothConst η M₀ M (fun i ↦ -P.con i (x t))
        (fun i ↦ dirProj (∇ (P.con i) (x t)) (g t)))⁻¹ ∧
      ∀ i, γ t * ‖g t‖ ≤
        stepSafetyBound (-P.con i (x t)) (dirProj (∇ (P.con i) (x t)) (g t)) (M i)) := by
  intro x g γ; refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · change (if _ : t < T then _ else _) = _
    simp only [x, g, γ, ht, ↓reduceDIte, zerothOrderStep_apply]
  · simpa only [γ, g, ht, ↓reduceDIte] using zerothOrder_goodStep_gamma_bounds (hinv t ht.le).1
      hls hM₀ hM hη hl hK (hinv t ht.le).2 (hgood ⟨t, ht⟩)

end CongruenceAndMeasurability

/-! ### 3. Generic Trajectory Convergence Lifting (Non-Convex, Convex, Strongly-Convex) -/

section TrajectoryLifting

/-- Generic non-convex trajectory convergence lifting from a per-step good-event probability. -/
theorem probReal_zerothOrder_nonConvex_of_stepProb {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {ν η R L₀ M₀ Lmax Mmax β ρ l K BStar δStep : ℝ} {L M radVal radGrad : Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {T n : ℕ} (hT_pos : 0 < T) (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hmfcq : P.HasExtendedMFCQ β ρ l) (hL : ∀ i, L i ≤ Lmax) (hM₀ : M₀ ≤ Mmax)
    (hM : ∀ i, M i ≤ Mmax) (hη : 0 < η) (hηρ : η ≤ ρ) (hK : 0 < K) (hlK : l ≤ K)
    (hL_K : ∀ i, L i ≤ K) (hδ_nn : 0 ≤ δStep)
    (hν_nn : 0 ≤ ν) (hν_le : ν ≤ safeSampleRadius m (boundaryConstC l K m) η R Lmax K Mmax)
    (hξObjP : AEMeasurable ξObjPlus μNoise) (hξObjM : AEMeasurable ξObjMinus μNoise)
    (hξConP : ∀ i, AEMeasurable (ξConPlus i) μNoise)
    (hξConM : ∀ i, AEMeasurable (ξConMinus i) μNoise)
    (hx₀ : ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i x₀)
    (hB_low : ∀ z ∈ P.strictFeasibleSet, BStar ≤ P.logBarrier η z)
    (hT_bd : 11 * (P.logBarrier η x₀ - BStar) /
      (gammaLowerConst m (boundaryConstC l K m) K Mmax η * η ^ 3) ≤ (T : ℝ))
    (hstep_prob : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ P.strictFeasibleSet →
      (∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i x) →
      1 - δStep ≤ (batchMeasure (uniformSphereNoiseMeasure d μNoise) n).real
        {b | zerothOrderGoodStep P
          (zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν)
          η K radVal radGrad (fun i ↦ ν * M i) (η / 4) x n b}) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let x := zerothOrderTraj O η M₀ M radVal radGrad (fun i ↦ ν * M i) x₀ T n
    1 - (T : ℝ) * δStep ≤ (zerothOrderTrajMeasure d μNoise T n).real {ω |
      let g : ℕ → EuclideanSpace ℝ (Fin d) :=
        fun t ↦ if ht : t < T then oracleLBGradEst O η (x ω t) n (ω ⟨t, ht⟩) else 0
      (∀ t ≤ T, x ω t ∈ P.strictFeasibleSet ∧
        ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x ω t)) ∧
      (∀ t ≤ T, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
          x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
      ‖P.logBarrierGrad η (x ω (minNormGradIdx g T))‖ ≤ η ∧
      P.IsEpsKKTPoint η (x ω (minNormGradIdx g T))
        (fun i ↦ η / (-P.con i (x ω (minNormGradIdx g T))))} := by
  have hround := probReal_zerothOrder_round_goodSteps_ge (errBound := η / 4) hT_pos hobj_cont
    hcon_cont hls hmfcq hη hηρ hK hlK hL_K hδ_nn hξObjP hξObjM hξConP hξConM hx₀ hstep_prob
  set c := boundaryConstC l K m; have hc_pos : 0 < c := boundaryConstC_pos hmfcq.2.2.1 hK m
  have hC_pos : 0 < gammaLowerConst m c K Mmax η :=
    gammaLowerConst_pos hc_pos hK (hls.2.1.le.trans hM₀) hη.le
  refine hround.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω ⟨hgood, hinv⟩; dsimp only at hgood hinv ⊢
  obtain ⟨hx_step, hγ_bd⟩ := zerothOrder_step_gamma_traj ω hls hM₀ hM hη hmfcq.2.2.1 hK hgood hinv
  have hdet := nonconvex_minNormGradIdx_epsKKT_of_good hT_pos hη hC_pos hcon_cont hls
    (fun t ht ↦ (hinv t ht).1) hx_step (fun t ht ↦ (hγ_bd t ht).1)
    (fun t ht ↦ (hγ_bd t ht).2.1) (fun t ht ↦ (hγ_bd t ht).2.2)
    (fun t ht ↦ by simpa only [ht, ↓reduceDIte] using (hgood ⟨t, ht⟩).2.2.2.2.2.2.2)
    (fun t ht ↦ hB_low _ (hinv t ht).1) hT_bd
  exact ⟨hinv, forall_zerothOrder_queries_strictFeasible hcon_cont hls hL hM hc_pos hη hν_nn
    (hν_le.trans (safeSampleRadius_le_stepSafetyBound m c η R Lmax K Mmax)) hinv, hdet.2⟩

/-- Generic convex trajectory convergence lifting from a per-step good-event probability. -/
theorem probReal_zerothOrder_convex_of_stepProb {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {ν η R L₀ M₀ Lmax Mmax β ρ l K βHat δStep : ℝ} {L M radVal radGrad : Fin m → ℝ}
    {x₀ xSafe xEta xStar : EuclideanSpace ℝ (Fin d)} {T n : ℕ}
    (hdiam : P.HasBoundedDiameter R) (hT_pos : 0 < T) (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart xSafe β) (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex)
    (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax)
    (hβHat_pos : 0 < βHat) (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hη : 0 < η) (hηρ : η ≤ ρ) (hη_le : η ≤ β / 2) (hK : 0 < K) (hlK : l ≤ K)
    (hL_K : ∀ i, L i ≤ K) (hδ_nn : 0 ≤ δStep)
    (hν_nn : 0 ≤ ν) (hν_le : ν ≤ safeSampleRadius m (boundaryConstC l K m) η R Lmax K Mmax)
    (hξObjP : AEMeasurable ξObjPlus μNoise) (hξObjM : AEMeasurable ξObjMinus μNoise)
    (hξConP : ∀ i, AEMeasurable (ξConPlus i) μNoise)
    (hξConM : ∀ i, AEMeasurable (ξConMinus i) μNoise)
    (hxEta_mem : xEta ∈ P.strictFeasibleSet)
    (hxEta_min : IsMinOn (P.logBarrier η) P.strictFeasibleSet xEta)
    (hxStar_mem : xStar ∈ P.feasibleSet) (hx₀ : ∀ i, (boundaryBarC l K m / 2) * η ≤ -P.con i x₀)
    (hT_bd : ‖x₀ - xEta‖ ^ 2 /
      (gammaLowerConst m (boundaryConstC l K m) K Mmax η * η ^ 2) ≤ (T : ℝ))
    (hstep_prob : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ P.strictFeasibleSet →
      (∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i x) →
      1 - δStep ≤ (batchMeasure (uniformSphereNoiseMeasure d μNoise) n).real
        {b | zerothOrderGoodStep P
          (zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν)
          η K radVal radGrad (fun i ↦ ν * M i) (η / (2 * R)) x n b}) :
    let O := zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus ν
    let x := zerothOrderTraj O η M₀ M radVal radGrad (fun i ↦ ν * M i) x₀ T n
    1 - (T : ℝ) * δStep ≤ (zerothOrderTrajMeasure d μNoise T n).real {ω |
      let g := fun t ↦ if ht : t < T then oracleLBGradEst O η (x ω t) n (ω ⟨t, ht⟩) else 0
      let γ := fun t ↦ if ht : t < T then adaptiveGamma η M₀ M
        (fun i ↦ -batchAvgScalar (O.valCon i (x ω t)) n (ω ⟨t, ht⟩) - radVal i)
        (fun i ↦ |dirProj (batchAvgVec (O.gradCon i (x ω t)) n (ω ⟨t, ht⟩)) (g t)| +
          ν * M i + radGrad i) (g t) else 0
      let xHat := weightedAvgIterate γ (fun t ↦ x ω (t + 1)) T
      (∀ t ≤ T, x ω t ∈ P.strictFeasibleSet ∧
        ∀ i, 2 * boundaryConstC l K m * η ≤ -P.con i (x ω t)) ∧
      (∀ t ≤ T, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
          x ω t + ν • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
      xHat ∈ P.strictFeasibleSet ∧ P.logBarrier η xHat - P.logBarrier η xEta ≤ η ∧
      P.obj xHat - P.obj xStar ≤ η * ((m : ℝ) + 1) +
        η * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (η * β))} := by
  have hround := probReal_zerothOrder_round_goodSteps_ge (errBound := η / (2 * R)) hT_pos
    hobj_cont hcon_cont hls hmfcq hη hηρ hK hlK hL_K hδ_nn hξObjP hξObjM hξConP hξConM hx₀
    hstep_prob
  set c := boundaryConstC l K m; have hc_pos : 0 < c := boundaryConstC_pos hmfcq.2.2.1 hK m
  have hC_pos : 0 < gammaLowerConst m c K Mmax η :=
    gammaLowerConst_pos hc_pos hK (hls.2.1.le.trans hM₀) hη.le
  refine hround.trans (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω ⟨hgood, hinv⟩; dsimp only at hgood hinv ⊢
  obtain ⟨hx_step, hγ_bd⟩ := zerothOrder_step_gamma_traj ω hls hM₀ hM hη hmfcq.2.2.1 hK hgood hinv
  have hR_traj : ∀ t < T, ‖_‖ ≤ R := fun t ht ↦ hdiam.2 _
    (P.strictFeasibleSet_subset_feasibleSet (hinv (t + 1) ht).1) _
    (P.strictFeasibleSet_subset_feasibleSet hxEta_mem)
  have hconv_round := convex_round_convergence_of_good hconv hη hC_pos hdiam.1 hT_pos hcon_cont
    hls (fun t ht ↦ (hinv t ht).1) hxEta_mem hx_step (fun t ht ↦ (hγ_bd t ht).1)
    (fun t ht ↦ (hγ_bd t ht).2.1) (fun t ht ↦ (hγ_bd t ht).2.2) hR_traj
    (fun t ht ↦ by simpa only [ht, ↓reduceDIte] using (hgood ⟨t, ht⟩).2.2.2.2.2.2.2) hT_bd
  have hobj_sub := P.obj_sub_min_le_of_logBarrier_sub_le hdiam hls hsafe hconv hcon_cont hL₀ hL
    hβHat_pos hβHat hη hη_le hxEta_mem hxEta_min hxStar_mem hconv_round.1 hconv_round.2
  exact ⟨hinv, forall_zerothOrder_queries_strictFeasible hcon_cont hls hL hM hc_pos hη hν_nn
    (hν_le.trans (safeSampleRadius_le_stepSafetyBound m c η R Lmax K Mmax)) hinv,
    hconv_round.1, hconv_round.2, hobj_sub⟩

/-- Generic multi-round strongly-convex trajectory convergence lifting on
`zerothOrderMultiRoundMeasure` across rounds `k = 0..K`. -/
theorem probReal_zerothOrder_strConvex_of_stepProb {d m : ℕ} [NeZero d] [NeZero m]
    {ΩNoise : Type*} [MeasurableSpace ΩNoise] {μNoise : Measure ΩNoise}
    [IsProbabilityMeasure μNoise] {P : BarrierProgram d m}
    {ξObjPlus ξObjMinus : ΩNoise → ℝ} {ξConPlus ξConMinus : Fin m → ΩNoise → ℝ}
    {R L₀ M₀ Lmax Mmax β ρ l Kgrad βHat η₀ ω μ : ℝ} {L M : Fin m → ℝ}
    {ν : ℕ → ℝ} {radVal radGrad : ℕ → Fin m → ℝ} {δStep : ℕ → ℝ}
    {x₀ xSafe xStar : EuclideanSpace ℝ (Fin d)} {xEta : ℕ → EuclideanSpace ℝ (Fin d)}
    {T n : ℕ → ℕ} {K : ℕ}
    (hdiam : P.HasBoundedDiameter R) (hobj_cont : Continuous P.obj)
    (hcon_cont : ∀ i, Continuous (P.con i)) (hls : P.HasLipSmoothOn P.feasibleSet L₀ M₀ L M)
    (hsafe : P.HasSafeStart xSafe β) (hmfcq : P.HasExtendedMFCQ β ρ l) (hconv : P.IsConvex)
    (hL₀ : L₀ ≤ Lmax) (hL : ∀ i, L i ≤ Lmax) (hM₀ : M₀ ≤ Mmax) (hM : ∀ i, M i ≤ Mmax)
    (hβHat_pos : 0 < βHat) (hβHat : ∀ i, ∀ z ∈ P.feasibleSet, -P.con i z ≤ βHat)
    (hKgrad : 0 < Kgrad) (hlK : l ≤ Kgrad) (hL_K : ∀ i, L i ≤ Kgrad)
    (hη₀_pos : 0 < η₀) (hη₀ρ : η₀ ≤ ρ) (hη₀_le : η₀ ≤ β / 2)
    (hω_pos : 0 < ω) (hω_le : ω ≤ strConvexRoundSlackBound l Kgrad m) (hμ : 0 < μ)
    (hstrong : StrongConvexOn P.strictFeasibleSet μ (P.logBarrier (etaSchedule η₀ ω K)))
    (hxEta_mem : ∀ k ≤ K, xEta k ∈ P.strictFeasibleSet)
    (hxEta_min : ∀ k ≤ K,
      IsMinOn (P.logBarrier (etaSchedule η₀ ω k)) P.strictFeasibleSet (xEta k))
    (hxStar_mem : xStar ∈ P.feasibleSet) (hT_pos : ∀ k ≤ K, 0 < T k)
    (hδ_nn : ∀ k ≤ K, 0 ≤ δStep k) (hν_nn : ∀ k ≤ K, 0 ≤ ν k)
    (hν_le : ∀ k ≤ K,
      ν k ≤ safeSampleRadius m (boundaryConstC l Kgrad m) (etaSchedule η₀ ω k) R Lmax Kgrad Mmax)
    (hξObjP : AEMeasurable ξObjPlus μNoise) (hξObjM : AEMeasurable ξObjMinus μNoise)
    (hξConP : ∀ i, AEMeasurable (ξConPlus i) μNoise)
    (hξConM : ∀ i, AEMeasurable (ξConMinus i) μNoise)
    (hx₀ : ∀ i, (boundaryBarC l Kgrad m / 2) * η₀ ≤ -P.con i x₀)
    (hT0 : ‖x₀ - xEta 0‖ ^ 2 /
      (gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η₀ * η₀ ^ 2) ≤ (T 0 : ℝ))
    (hTk : ∀ k, k + 1 ≤ K →
      let C := gammaLowerConst m (boundaryConstC l Kgrad m) Kgrad Mmax η₀
      let ηk := etaSchedule η₀ ω k; let ηnext := etaSchedule η₀ ω (k + 1)
      (2 * ηk / (μ * C * ηnext ^ 2)) *
        (1 + (m : ℝ) * (1 - ω) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηnext * β))) ≤
          (T (k + 1) : ℝ))
    (hstep_prob : ∀ k ≤ K, ∀ x : EuclideanSpace ℝ (Fin d), x ∈ P.strictFeasibleSet →
      (∀ i, 2 * boundaryConstC l Kgrad m * etaSchedule η₀ ω k ≤ -P.con i x) →
      1 - δStep k ≤ (batchMeasure (uniformSphereNoiseMeasure d μNoise) (n k)).real
        {b | zerothOrderGoodStep P
          (zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus (ν k))
          (etaSchedule η₀ ω k) Kgrad (radVal k) (radGrad k) (fun i ↦ ν k * M i)
          (etaSchedule η₀ ω k / (2 * R)) x (n k) b}) :
    let O := fun k ↦ zerothOrderStochasticOracle P ξObjPlus ξObjMinus ξConPlus ξConMinus (ν k)
    let bCon := fun k i ↦ ν k * M i
    let start := zerothOrderMultiRoundStart O η₀ ω M₀ M radVal radGrad bCon T n K x₀
    1 - ∑ k : Fin (K + 1), (T k : ℝ) * δStep k ≤
      (zerothOrderMultiRoundMeasure d μNoise T n K).real {W |
        (∀ k : Fin (K + 1),
          let ηk := etaSchedule η₀ ω k
          let xk := zerothOrderTraj (O k) ηk M₀ M (radVal k) (radGrad k) (bCon k)
            (start W k.1) (T k) (n k) (W k)
          let xHat := zerothOrderRoundEnd (O k) ηk M₀ M (radVal k) (radGrad k) (bCon k)
            (T k) (n k) (start W k.1) (W k)
          (∀ t ≤ T k, xk t ∈ P.strictFeasibleSet ∧
            ∀ i, 2 * boundaryConstC l Kgrad m * ηk ≤ -P.con i (xk t)) ∧
          (∀ t ≤ T k, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            xk t + ν k • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
              xk t + ν k • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
          xHat ∈ P.strictFeasibleSet ∧ (∀ i, 2 * boundaryConstC l Kgrad m * ηk ≤ -P.con i xHat) ∧
          P.logBarrier ηk xHat - P.logBarrier ηk (xEta k) ≤ ηk) ∧
        (let ηK := etaSchedule η₀ ω K
         let xHatK := zerothOrderRoundEnd (O K) ηK M₀ M (radVal K) (radGrad K) (bCon K)
           (T K) (n K) (start W K) (W ⟨K, Nat.lt_succ_self K⟩)
         P.obj xHatK - P.obj xStar ≤ ηK * ((m : ℝ) + 1) +
           ηK * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηK * β)))} := by
  intro O bCon start
  let ξObjP' := hξObjP.mk ξObjPlus; let ξObjM' := hξObjM.mk ξObjMinus
  let ξConP' : Fin m → ΩNoise → ℝ := fun i ↦ (hξConP i).mk (ξConPlus i)
  let ξConM' : Fin m → ΩNoise → ℝ := fun i ↦ (hξConM i).mk (ξConMinus i)
  let O' := fun k ↦ zerothOrderStochasticOracle P ξObjP' ξObjM' ξConP' ξConM' (ν k)
  let start' := zerothOrderMultiRoundStart O' η₀ ω M₀ M radVal radGrad bCon T n K x₀
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hω_lt1 : ω < 1 := lt_of_le_of_lt
    (hω_le.trans (strConvexRoundSlackBound_le_half hmfcq.2.2.1 hKgrad hlK hm_pos)) (by norm_num)
  have hηk_pos : ∀ k, 0 < etaSchedule η₀ ω k := fun k ↦ etaSchedule_pos hη₀_pos hω_pos k
  have hηk_le_η₀ : ∀ k, etaSchedule η₀ ω k ≤ η₀ := fun k ↦
    (etaSchedule_antitone hη₀_pos.le hω_pos.le hω_lt1.le (Nat.zero_le k)).trans_eq
      (etaSchedule_zero η₀ ω)
  have hc_pos : 0 < boundaryConstC l Kgrad m := boundaryConstC_pos hmfcq.2.2.1 hKgrad m
  let roundGood' : ∀ k : Fin (K + 1), EuclideanSpace ℝ (Fin d) →
      (Fin (T k) → Fin (n k) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) → Prop :=
    fun k z b ↦
      let ηk := etaSchedule η₀ ω k
      let xk := zerothOrderTraj (O' k) ηk M₀ M (radVal k) (radGrad k) (bCon k) z (T k) (n k) b
      (∀ t : Fin (T k), zerothOrderGoodStep P (O' k) ηk Kgrad (radVal k) (radGrad k) (bCon k)
        (ηk / (2 * R)) (xk t.1) (n k) (b t)) ∧
      (∀ t ≤ T k, xk t ∈ P.strictFeasibleSet ∧
        ∀ i, 2 * boundaryConstC l Kgrad m * ηk ≤ -P.con i (xk t))
  have hstep_m : ∀ k : ℕ,
      Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
          (Fin (n k) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) ↦
        zerothOrderStep (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
          p.1 (n k) p.2) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
          (Fin (n k) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) ↦
        let g := oracleLBGradEst (O' k) (etaSchedule η₀ ω k) p.1 (n k) p.2
        adaptiveGamma (etaSchedule η₀ ω k) M₀ M
          (fun i ↦ -batchAvgScalar ((O' k).valCon i p.1) (n k) p.2 - radVal k i)
          (fun i ↦ |dirProj (batchAvgVec ((O' k).gradCon i p.1) (n k) p.2) g| +
            bCon k i + radGrad k i) g) ∧
      MeasurableSet {p : EuclideanSpace ℝ (Fin d) ×
          (Fin (n k) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) |
        zerothOrderGoodStep P (O' k) (etaSchedule η₀ ω k) Kgrad (radVal k) (radGrad k) (bCon k)
          (etaSchedule η₀ ω k / (2 * R)) p.1 (n k) p.2} := fun k ↦
    measurable_zerothOrderStep_and_good P (ν k) (etaSchedule η₀ ω k) M₀ Kgrad M (radVal k)
      (radGrad k) (bCon k) (etaSchedule η₀ ω k / (2 * R)) (n k) hobj_cont hcon_cont
      hξObjP.measurable_mk hξObjM.measurable_mk (fun i ↦ (hξConP i).measurable_mk)
      (fun i ↦ (hξConM i).measurable_mk)
  have hstart_m : ∀ k : ℕ, Measurable (fun W ↦ start' W k) :=
    measurable_zerothOrderMultiRoundStart O' η₀ ω M₀ M radVal radGrad bCon T n K x₀
      (fun k ↦ (hstep_m k).1) (fun k ↦ (hstep_m k).2.1)
  have hround_pair_m : ∀ k : Fin (K + 1), MeasurableSet
      {q : EuclideanSpace ℝ (Fin d) ×
          (Fin (T k) → Fin (n k) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) |
        roundGood' k q.1 q.2} := fun k ↦ by
    let Pair := EuclideanSpace ℝ (Fin d) ×
      (Fin (T k) → Fin (n k) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise)
    have htr := measurable_zerothOrderTraj_pair (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k)
      (radGrad k) (bCon k) (T k) (n k) (hstep_m k).1
    have h1 : MeasurableSet {q : Pair | ∀ t : Fin (T k), zerothOrderGoodStep P (O' k)
        (etaSchedule η₀ ω k) Kgrad (radVal k) (radGrad k) (bCon k) (etaSchedule η₀ ω k / (2 * R))
        (zerothOrderTraj (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
          q.1 (T k) (n k) q.2 t.1) (n k) (q.2 t)} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun t ↦ (hstep_m k).2.2.preimage
        ((htr t.1).prodMk ((measurable_pi_apply t).comp measurable_snd))
    have h2 : MeasurableSet {q : Pair | ∀ t ≤ T k,
        zerothOrderTraj (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
          q.1 (T k) (n k) q.2 t ∈ P.strictFeasibleSet ∧
        ∀ i, 2 * boundaryConstC l Kgrad m * etaSchedule η₀ ω k ≤ -P.con i
          (zerothOrderTraj (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
            q.1 (T k) (n k) q.2 t)} := by
      have hsub_m : ∀ t : ℕ, MeasurableSet {q : Pair |
          zerothOrderTraj (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
            q.1 (T k) (n k) q.2 t ∈ P.strictFeasibleSet ∧
          ∀ i, 2 * boundaryConstC l Kgrad m * etaSchedule η₀ ω k ≤ -P.con i
            (zerothOrderTraj (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
              q.1 (T k) (n k) q.2 t)} := fun t ↦ by
        simp only [Set.ofPred_and, Set.ofPred_forall]
        exact ((P.isOpen_strictFeasibleSet hcon_cont).measurableSet.preimage (htr t)).inter
          (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
            (measurable_neg.comp ((hcon_cont i).measurable.comp (htr t))))
      simpa only [Set.ofPred_forall] using
        MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun (_ : t ≤ T k) ↦ hsub_m t
    exact h1.inter h2
  have hgood_m : ∀ k : Fin (K + 1), MeasurableSet {W | roundGood' k (start' W k.1) (W k)} :=
    fun k ↦ (hround_pair_m k).preimage ((hstart_m k.1).prodMk (measurable_pi_apply k))
  have hinv_round : ∀ (W : ∀ k : Fin (K + 1), Fin (T k) → Fin (n k) → _) (k : Fin (K + 1)),
      (∀ r < k, roundGood' r (start' W r.1) (W r)) →
      ∀ i, (boundaryBarC l Kgrad m / 2) * etaSchedule η₀ ω k.1 ≤ -P.con i (start' W k.1) := by
    intro W k hpre
    rcases k with ⟨_ | r, hk⟩
    · dsimp only [start']
      rw [zerothOrderMultiRoundStart_zero, etaSchedule_zero]
      exact hx₀
    · have hr_lt : r < K + 1 := Nat.lt_of_succ_lt hk
      have hrg := hpre ⟨r, hr_lt⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      dsimp only [roundGood'] at hrg
      have hconv_end : ∀ i, 2 * boundaryConstC l Kgrad m * etaSchedule η₀ ω r ≤
          -P.con i (start' W (r + 1)) := by
        have hstart_eq : start' W (r + 1) = zerothOrderRoundEnd (O' r) (etaSchedule η₀ ω r) M₀ M
            (radVal r) (radGrad r) (bCon r) (T r) (n r) (start' W r) (W ⟨r, hr_lt⟩) := by
          dsimp only [start']; rw [zerothOrderMultiRoundStart_succ, dite_eq_left hr_lt]
        rw [hstart_eq, zerothOrderRoundEnd_apply]
        obtain ⟨_, hγ_bd⟩ := zerothOrder_step_gamma_traj (W ⟨r, hr_lt⟩) hls hM₀ hM (hηk_pos r)
          hmfcq.2.2.1 hKgrad hrg.1 hrg.2
        have hC_pos := gammaLowerConst_pos (m := m) hc_pos hKgrad (hls.2.1.le.trans hM₀)
          (hηk_pos r).le
        let xr := zerothOrderTraj (O' r) (etaSchedule η₀ ω r) M₀ M (radVal r) (radGrad r) (bCon r)
          (start' W r) (T r) (n r) (W ⟨r, hr_lt⟩)
        let γr : ℕ → ℝ := fun t ↦ if ht : t < T r then
          let g := oracleLBGradEst (O' r) (etaSchedule η₀ ω r) (xr t) (n r) (W ⟨r, hr_lt⟩ ⟨t, ht⟩)
          adaptiveGamma (etaSchedule η₀ ω r) M₀ M
            (fun i ↦ -batchAvgScalar ((O' r).valCon i (xr t)) (n r) (W ⟨r, hr_lt⟩ ⟨t, ht⟩) -
              radVal r i)
            (fun i ↦ |dirProj (batchAvgVec ((O' r).gradCon i (xr t)) (n r) (W ⟨r, hr_lt⟩ ⟨t, ht⟩))
              g| + bCon r i + radGrad r i) g else 0
        have hγ_pos : ∀ t < T r, 0 < γr t := fun t ht ↦
          lt_of_lt_of_le (mul_pos hC_pos (hηk_pos r))
            (by simpa only [γr, xr, ht, ↓reduceDIte] using (hγ_bd t ht).1)
        have hsum_pos : 0 < ∑ t ∈ Finset.range (T r), γr t :=
          Finset.sum_pos (fun t ht ↦ hγ_pos t (Finset.mem_range.mp ht))
            ⟨0, Finset.mem_range.mpr (hT_pos r (by omega))⟩
        intro i; have hconc := hconv.2 i
        have hw_nn : ∀ t ∈ Finset.range (T r), (0 : ℝ) ≤ γr t :=
          fun t ht ↦ (hγ_pos t (Finset.mem_range.mp ht)).le
        have hwt_sum : ∑ t ∈ Finset.range (T r),
            ((∑ s ∈ Finset.range (T r), γr s)⁻¹ * γr t) = 1 := by
          rw [← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']
        have hcomb := hconc.map_sum_le (t := Finset.range (T r))
          (w := fun t ↦ (∑ s ∈ Finset.range (T r), γr s)⁻¹ * γr t)
          (p := fun t ↦ xr (t + 1))
          (fun t ht ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hw_nn t ht)) hwt_sum
          (fun _ _ ↦ Set.mem_univ _)
        simp_rw [smul_eq_mul] at hcomb
        change -P.con i (weightedAvgIterate γr (fun t ↦ xr (t + 1)) (T r)) ≥ _
        rw [weightedAvgIterate_apply, Finset.smul_sum]
        have heq_cm : ∑ t ∈ Finset.range (T r),
            ((∑ s ∈ Finset.range (T r), γr s)⁻¹ * γr t) • xr (t + 1) =
            ∑ t ∈ Finset.range (T r),
              (∑ s ∈ Finset.range (T r), γr s)⁻¹ • (γr t • xr (t + 1)) :=
          Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
        rw [← heq_cm]
        have hterm : ∀ t ∈ Finset.range (T r),
            P.con i (xr (t + 1)) ≤ -(2 * boundaryConstC l Kgrad m * etaSchedule η₀ ω r) :=
          fun t ht ↦ by
            have h := (hrg.2 (t + 1) (Finset.mem_range.mp ht)).2 i
            dsimp only [xr] at h ⊢; linarith
        have hle_neg : P.con i _ ≤ -(2 * boundaryConstC l Kgrad m * etaSchedule η₀ ω r) :=
          hcomb.trans ((Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hterm t ht)
            (mul_nonneg (inv_nonneg.mpr hsum_pos.le) (hw_nn t ht))).trans_eq
            (by rw [← Finset.sum_mul, hwt_sum, one_mul]))
        linarith
      intro i
      rw [show etaSchedule η₀ ω (r + 1) = ω * etaSchedule η₀ ω r by
        simp [etaSchedule_apply, pow_succ]; ring]
      exact (two_mul_boundaryConstC_ge_of_le_strConvexRoundSlackBound hmfcq.2.2.1 hKgrad
        (hηk_pos r).le hω_le).trans (hconv_end i)
  have hbad_round : ∀ (k : Fin (K + 1)) (z : EuclideanSpace ℝ (Fin d)),
      (∀ i, (boundaryBarC l Kgrad m / 2) * etaSchedule η₀ ω k.1 ≤ -P.con i z) →
      (zerothOrderTrajMeasure d μNoise (T k) (n k)).real {b | ¬ roundGood' k z b} ≤
        (T k : ℝ) * δStep k := fun k z hz ↦ by
    have hgood_sub : MeasurableSet {b | roundGood' k z b} :=
      (hround_pair_m k).preimage (measurable_const.prodMk measurable_id)
    have hstep_p' : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ P.strictFeasibleSet →
        (∀ i, 2 * boundaryConstC l Kgrad m * etaSchedule η₀ ω k ≤ -P.con i y) →
        1 - δStep k ≤ (batchMeasure (uniformSphereNoiseMeasure d μNoise) (n k)).real
          {b | zerothOrderGoodStep P (O' k) (etaSchedule η₀ ω k) Kgrad (radVal k) (radGrad k)
            (bCon k) (etaSchedule η₀ ω k / (2 * R)) y (n k) b} := fun y hy hslack ↦ by
      have hae_b := ae_eq_batch_noise (d := d) hξObjP.ae_eq_mk hξObjM.ae_eq_mk
        (fun i ↦ (hξConP i).ae_eq_mk) (fun i ↦ (hξConM i).ae_eq_mk) (n k)
      have hcongr : {b | zerothOrderGoodStep P (O k) (etaSchedule η₀ ω k) Kgrad (radVal k)
            (radGrad k) (bCon k) (etaSchedule η₀ ω k / (2 * R)) y (n k) b} =ᵐ[
            batchMeasure (uniformSphereNoiseMeasure d μNoise) (n k)]
          {b | zerothOrderGoodStep P (O' k) (etaSchedule η₀ ω k) Kgrad (radVal k)
            (radGrad k) (bCon k) (etaSchedule η₀ ω k / (2 * R)) y (n k) b} :=
        hae_b.mono fun b hb ↦ by
          simp only [Set.mem_ofPred_eq]
          exact zerothOrderGoodStep_congr rfl fun j ↦
            zerothOrderOracle_point_congr rfl ⟨rfl, hb j⟩
      exact (hstep_prob k (Nat.lt_succ_iff.mp k.2) y hy hslack).trans
        (le_of_eq (measureReal_congr hcongr))
    have hprob := probReal_zerothOrder_round_goodSteps_ge
      (hT_pos k (Nat.lt_succ_iff.mp k.2)) hobj_cont hcon_cont hls hmfcq (hηk_pos k)
      ((hηk_le_η₀ k).trans hη₀ρ) hKgrad hlK hL_K (hδ_nn k (Nat.lt_succ_iff.mp k.2))
      hξObjP.measurable_mk.aemeasurable hξObjM.measurable_mk.aemeasurable
      (fun i ↦ (hξConP i).measurable_mk.aemeasurable)
      (fun i ↦ (hξConM i).measurable_mk.aemeasurable) hz hstep_p'
    rw [show {b | ¬ roundGood' k z b} = {b | roundGood' k z b}ᶜ by rfl,
      probReal_compl_eq_one_sub hgood_sub]; linarith
  have hpi := probReal_pi_stopped_good_ge start' roundGood'
    (fun k z ↦ ∀ i, (boundaryBarC l Kgrad m / 2) * etaSchedule η₀ ω k ≤ -P.con i z)
    hinv_round
    (fun k W₁ W₂ hW s hs ↦ zerothOrderMultiRoundStart_indep_of_le O' η₀ ω M₀ M radVal radGrad
      bCon T n K x₀ hW s hs)
    hgood_m (fun k ↦ (T k : ℝ) * δStep k)
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hδ_nn k (Nat.lt_succ_iff.mp k.2))) hbad_round
  let multiEvent (O₀ : ℕ → StochasticOracle d m (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        ΩNoise))
      (st : (∀ k : Fin (K + 1), Fin (T k) → Fin (n k) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) → ℕ →
        EuclideanSpace ℝ (Fin d)) :
      Set (∀ k : Fin (K + 1), Fin (T k) → Fin (n k) →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ΩNoise) :=
    {W | (∀ k : Fin (K + 1),
        let ηk := etaSchedule η₀ ω k
        let xk := zerothOrderTraj (O₀ k) ηk M₀ M (radVal k) (radGrad k) (bCon k)
          (st W k.1) (T k) (n k) (W k)
        let xHat := zerothOrderRoundEnd (O₀ k) ηk M₀ M (radVal k) (radGrad k) (bCon k)
          (T k) (n k) (st W k.1) (W k)
        (∀ t ≤ T k, xk t ∈ P.strictFeasibleSet ∧
          ∀ i, 2 * boundaryConstC l Kgrad m * ηk ≤ -P.con i (xk t)) ∧
        (∀ t ≤ T k, ∀ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          xk t + ν k • (s : EuclideanSpace ℝ (Fin d)) ∈ P.strictFeasibleSet ∧
            xk t + ν k • (s : EuclideanSpace ℝ (Fin d)) ∈ P.feasibleSet) ∧
        xHat ∈ P.strictFeasibleSet ∧
        (∀ i, 2 * boundaryConstC l Kgrad m * ηk ≤ -P.con i xHat) ∧
        P.logBarrier ηk xHat - P.logBarrier ηk (xEta k) ≤ ηk) ∧
      (let ηK := etaSchedule η₀ ω K
       let xHatK := zerothOrderRoundEnd (O₀ K) ηK M₀ M (radVal K) (radGrad K) (bCon K)
         (T K) (n K) (st W K) (W ⟨K, Nat.lt_succ_self K⟩)
       P.obj xHatK - P.obj xStar ≤ ηK * ((m : ℝ) + 1) +
         ηK * (m : ℝ) * Real.log (2 * (m : ℝ) * Lmax * R * βHat / (ηK * β)))}
  have hsub_all : {W | ∀ k : Fin (K + 1), roundGood' k (start' W k.1) (W k)} ⊆
      multiEvent O' start' := by
    intro W hW; dsimp only [multiEvent]
    let x2 : ℕ → ℕ → EuclideanSpace ℝ (Fin d) := fun k t ↦
      if hk : k < K + 1 then zerothOrderTraj (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k)
        (radGrad k) (bCon k) (start' W k) (T k) (n k) (W ⟨k, hk⟩) t else x₀
    let g₀2 : ℕ → ℕ → EuclideanSpace ℝ (Fin d) := fun k t ↦
      if hk : k < K + 1 then if ht : t < T k then
        batchAvgVec ((O' k).gradObj (x2 k t)) (n k) (W ⟨k, hk⟩ ⟨t, ht⟩) else 0 else 0
    let gCon2 : ℕ → ℕ → Fin m → EuclideanSpace ℝ (Fin d) := fun k t i ↦
      if hk : k < K + 1 then if ht : t < T k then
        batchAvgVec ((O' k).gradCon i (x2 k t)) (n k) (W ⟨k, hk⟩ ⟨t, ht⟩) else 0 else 0
    let barAlpha2 : ℕ → ℕ → Fin m → ℝ := fun k t i ↦
      if hk : k < K + 1 then if ht : t < T k then
        -batchAvgScalar ((O' k).valCon i (x2 k t)) (n k) (W ⟨k, hk⟩ ⟨t, ht⟩) else 0 else 0
    let alphaLow2 : ℕ → ℕ → Fin m → ℝ := fun k t i ↦ barAlpha2 k t i - radVal k i
    let g2 : ℕ → ℕ → EuclideanSpace ℝ (Fin d) :=
      fun k t ↦ lbGradEst (etaSchedule η₀ ω k) (g₀2 k t) (gCon2 k t) (barAlpha2 k t)
    let thetaHat2 : ℕ → ℕ → Fin m → ℝ := fun k t i ↦
      |dirProj (gCon2 k t i) (g2 k t)| + bCon k i + radGrad k i
    have hx2_0 : ∀ k ≤ K, x2 k 0 = start' W k := fun k hk ↦ by
      have hk1 : k < K + 1 := Nat.lt_succ_of_le hk; dsimp only [x2]; rw [dite_eq_left hk1]; rfl
    have hx2_init : x2 0 0 = x₀ := by
      rw [hx2_0 0 (Nat.zero_le K)]; dsimp only [start']; rw [zerothOrderMultiRoundStart_zero]
    have hrestart2 : ∀ k < K,
        let ηk := etaSchedule η₀ ω k
        let γk := fun t ↦ adaptiveGamma ηk M₀ M (alphaLow2 k t) (thetaHat2 k t) (g2 k t)
        x2 (k + 1) 0 = weightedAvgIterate γk (fun t ↦ x2 k (t + 1)) (T k) := fun k hk ↦ by
      have hk1 : k < K + 1 := Nat.lt_succ_of_lt hk
      rw [hx2_0 (k + 1) hk, show start' W (k + 1) = zerothOrderRoundEnd (O' k)
        (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k) (T k) (n k) (start' W k)
        (W ⟨k, hk1⟩) by dsimp only [start']; rw [zerothOrderMultiRoundStart_succ,
          dite_eq_left hk1], zerothOrderRoundEnd_apply]
      let xk := zerothOrderTraj (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
        (start' W k) (T k) (n k) (W ⟨k, hk1⟩)
      change weightedAvgIterate _ _ _ = weightedAvgIterate _ _ _
      rw [weightedAvgIterate_apply, weightedAvgIterate_apply]
      have hγ_eq : ∀ t ∈ Finset.range (T k),
          (if ht : t < T k then
            let g := oracleLBGradEst (O' k) (etaSchedule η₀ ω k) (xk t) (n k) (W ⟨k, hk1⟩ ⟨t, ht⟩)
            adaptiveGamma (etaSchedule η₀ ω k) M₀ M
              (fun i ↦ -batchAvgScalar ((O' k).valCon i (xk t)) (n k) (W ⟨k, hk1⟩ ⟨t, ht⟩) -
                radVal k i)
              (fun i ↦ |dirProj (batchAvgVec ((O' k).gradCon i (xk t)) (n k)
                (W ⟨k, hk1⟩ ⟨t, ht⟩)) g| + bCon k i + radGrad k i) g else 0) =
          adaptiveGamma (etaSchedule η₀ ω k) M₀ M (alphaLow2 k t) (thetaHat2 k t) (g2 k t) :=
        fun t ht ↦ by
          have hlt := Finset.mem_range.mp ht
          rw [dite_eq_left hlt]
          simp only [alphaLow2, thetaHat2, g2, g₀2, gCon2, barAlpha2, x2, xk, hk1, hlt,
            ↓reduceDIte, oracleLBGradEst_apply]
      congr 1
      · congr 1; exact Finset.sum_congr rfl hγ_eq
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hγ_eq t ht]; dsimp only [x2, xk]; rw [dite_eq_left hk1]
    have hstep2 : ∀ k ≤ K, ∀ t < T k,
        let ηk := etaSchedule η₀ ω k
        x2 k (t + 1) = x2 k t -
          adaptiveGamma ηk M₀ M (alphaLow2 k t) (thetaHat2 k t) (g2 k t) • g2 k t :=
      fun k hk t ht ↦ by
        have hk1 : k < K + 1 := Nat.lt_succ_of_le hk
        dsimp only [x2]; rw [dite_eq_left hk1, dite_eq_left hk1]
        change (if _ : t < T k then _ else _) = _
        rw [dite_eq_left ht, zerothOrderStep_apply]
        simp only [alphaLow2, thetaHat2, g2, g₀2, gCon2, barAlpha2, x2, hk1, ht, ↓reduceDIte,
          oracleLBGradEst_apply]
    have hgood2 : ∀ k ≤ K, ∀ t < T k,
        let ηk := etaSchedule η₀ ω k
        (∀ i, (-P.con i (x2 k t)) / 2 ≤ alphaLow2 k t i ∧ alphaLow2 k t i ≤ -P.con i (x2 k t)) ∧
        (∀ i, |dirProj (∇ (P.con i) (x2 k t)) (g2 k t)| ≤ thetaHat2 k t i) ∧
        ‖g₀2 k t‖ ≤ Kgrad ∧ (∀ i, ‖gCon2 k t i‖ ≤ Kgrad) ∧
        (∀ i ∈ P.approxActiveSet ρ (x2 k t),
          ‖gCon2 k t i - ∇ (P.con i) (x2 k t)‖ ≤ (-P.con i (x2 k t)) * Kgrad / ηk) ∧
        (∀ i, |barAlpha2 k t i - (-P.con i (x2 k t))| ≤
          min ((-P.con i (x2 k t)) / 2) ((-P.con i (x2 k t)) ^ 2 / (2 * ηk))) ∧
        (∀ i, |thetaHat2 k t i| ≤ Kgrad) ∧
        ‖g2 k t - P.logBarrierGrad ηk (x2 k t)‖ ≤ ηk / (2 * R) := fun k hk t ht ↦ by
      have hk1 : k < K + 1 := Nat.lt_succ_of_le hk
      have hgt := (hW ⟨k, hk1⟩).1 ⟨t, ht⟩
      simp only [zerothOrderGoodStep_iff] at hgt
      simp only [alphaLow2, thetaHat2, g2, g₀2, gCon2, barAlpha2, x2, hk1, ht, ↓reduceDIte,
        oracleLBGradEst_apply] at hgt ⊢
      exact ⟨hgt.1, hgt.2.1, hgt.2.2.1, hgt.2.2.2.1, fun i _ ↦ hgt.2.2.2.2.1 i, hgt.2.2.2.2.2.1,
        hgt.2.2.2.2.2.2.1, hgt.2.2.2.2.2.2.2⟩
    have hrounds := strConvex_rounds_convergence_of_good xEta x2 g2 g₀2 gCon2 barAlpha2 alphaLow2
      thetaHat2 T K hdiam hcon_cont hls hsafe hmfcq hconv hL₀ hL hM₀ hM hβHat hKgrad hlK hL_K
      hη₀_pos hη₀ρ hη₀_le hω_pos hω_le hμ hstrong hxEta_mem hxEta_min hT_pos
      (by rw [hx2_init]; exact hx₀) hrestart2 hstep2
      (fun _ _ _ _ ↦ rfl) hgood2 (by rw [hx2_init]; exact hT0) hTk
    have hxHat_eq : ∀ k : Fin (K + 1),
        zerothOrderRoundEnd (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
          (T k) (n k) (start' W k.1) (W k) =
        weightedAvgIterate
          (fun t ↦ adaptiveGamma (etaSchedule η₀ ω k) M₀ M (alphaLow2 k t) (thetaHat2 k t)
            (g2 k t))
          (fun t ↦ x2 k (t + 1)) (T k) := fun k ↦ by
      rw [zerothOrderRoundEnd_apply]
      let xk := zerothOrderTraj (O' k) (etaSchedule η₀ ω k) M₀ M (radVal k) (radGrad k) (bCon k)
        (start' W k.1) (T k) (n k) (W k)
      change weightedAvgIterate _ _ _ = weightedAvgIterate _ _ _
      rw [weightedAvgIterate_apply, weightedAvgIterate_apply]
      have hγ_eq : ∀ t ∈ Finset.range (T k),
          (if ht : t < T k then
            let g := oracleLBGradEst (O' k) (etaSchedule η₀ ω k) (xk t) (n k) (W k ⟨t, ht⟩)
            adaptiveGamma (etaSchedule η₀ ω k) M₀ M
              (fun i ↦ -batchAvgScalar ((O' k).valCon i (xk t)) (n k) (W k ⟨t, ht⟩) - radVal k i)
              (fun i ↦ |dirProj (batchAvgVec ((O' k).gradCon i (xk t)) (n k) (W k ⟨t, ht⟩)) g| +
                bCon k i + radGrad k i) g else 0) =
          adaptiveGamma (etaSchedule η₀ ω k) M₀ M (alphaLow2 k t) (thetaHat2 k t) (g2 k t) :=
        fun t ht ↦ by
          have hlt := Finset.mem_range.mp ht
          rw [dite_eq_left hlt]
          simp only [alphaLow2, thetaHat2, g2, g₀2, gCon2, barAlpha2, x2, xk, k.2, hlt,
            ↓reduceDIte, oracleLBGradEst_apply]
      congr 1
      · congr 1; exact Finset.sum_congr rfl hγ_eq
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [hγ_eq t ht]; dsimp only [x2, xk]; rw [dite_eq_left k.2]
    have hK_res := hrounds K le_rfl
    refine ⟨fun k ↦ ?_, ?_⟩
    · have hkK : k.1 ≤ K := Nat.lt_succ_iff.mp k.2
      have hrk := hrounds k.1 hkK
      rw [hxHat_eq k]
      exact ⟨(hW k).2, forall_zerothOrder_queries_strictFeasible hcon_cont hls hL hM hc_pos
        (hηk_pos k) (hν_nn k hkK) ((hν_le k hkK).trans
          (safeSampleRadius_le_stepSafetyBound m (boundaryConstC l Kgrad m) (etaSchedule η₀ ω k)
            R Lmax Kgrad Mmax)) (hW k).2, hrk.1, hrk.2.1, hrk.2.2⟩
    · rw [hxHat_eq ⟨K, Nat.lt_succ_self K⟩]
      exact P.obj_sub_min_le_of_logBarrier_sub_le hdiam hls hsafe hconv hcon_cont hL₀ hL hβHat_pos
        hβHat (hηk_pos K) ((hηk_le_η₀ K).trans hη₀_le) (hxEta_mem K le_rfl) (hxEta_min K le_rfl)
        hxStar_mem hK_res.1 hK_res.2.2
  have hmain : 1 - ∑ k : Fin (K + 1), (T k : ℝ) * δStep k ≤
      (zerothOrderMultiRoundMeasure d μNoise T n K).real (multiEvent O' start') := by
    rw [zerothOrderMultiRoundMeasure_def]
    exact hpi.trans (measureReal_mono hsub_all (measure_ne_top _ _))
  have hae_multi : ∀ᵐ W ∂(zerothOrderMultiRoundMeasure d μNoise T n K), ∀ k : Fin (K + 1),
      ∀ t : Fin (T k), ∀ j : Fin (n k),
        ξObjPlus (W k t j).2 = ξObjP' (W k t j).2 ∧ ξObjMinus (W k t j).2 = ξObjM' (W k t j).2 ∧
        (∀ i, ξConPlus i (W k t j).2 = ξConP' i (W k t j).2 ∧
          ξConMinus i (W k t j).2 = ξConM' i (W k t j).2) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro t
    rw [zerothOrderMultiRoundMeasure_def]
    have hqmp : QuasiMeasurePreserving
        (fun W : ∀ r : Fin (K + 1), Fin (T r) → Fin (n r) → _ ↦ W k t)
        (Measure.pi fun r : Fin (K + 1) ↦ zerothOrderTrajMeasure d μNoise (T r) (n r))
        (batchMeasure (uniformSphereNoiseMeasure d μNoise) (n k)) :=
      (measurePreserving_eval
        (fun _ : Fin (T k) ↦ batchMeasure (uniformSphereNoiseMeasure d μNoise) (n k))
        t).quasiMeasurePreserving.comp
        (measurePreserving_eval
          (fun r : Fin (K + 1) ↦ zerothOrderTrajMeasure d μNoise (T r) (n r))
          k).quasiMeasurePreserving
    exact hqmp.ae (ae_eq_batch_noise (d := d) hξObjP.ae_eq_mk hξObjM.ae_eq_mk
      (fun i ↦ (hξConP i).ae_eq_mk) (fun i ↦ (hξConM i).ae_eq_mk) (n k))
  have hset_multi : multiEvent O start =ᵐ[zerothOrderMultiRoundMeasure d μNoise T n K]
      multiEvent O' start' :=
    hae_multi.mono fun W hW ↦ by
      have hst := zerothOrderMultiRoundStart_congr (O₁ := O) (O₂ := O') (η₀ := η₀) (ω := ω)
        (M₀ := M₀) (M := M) (radVal := radVal) (radGrad := radGrad) (bCon := bCon) (T := T)
        (n := n) (K := K) (x₁ := x₀) (x₂ := x₀) rfl fun k t j z ↦
          zerothOrderOracle_point_congr rfl ⟨rfl, hW k t j⟩
      have htr : ∀ k : Fin (K + 1), _ = _ := fun k ↦ funext (zerothOrderTraj_congr
        (O₁ := O k) (O₂ := O' k) (η := etaSchedule η₀ ω k) (M₀ := M₀) (M := M)
        (radVal := radVal k) (radGrad := radGrad k) (bCon := bCon k) (T := T k) (n := n k)
        (hst k.1) fun t j z ↦ zerothOrderOracle_point_congr rfl ⟨rfl, hW k t j⟩)
      have hend : ∀ k : Fin (K + 1), _ = _ := fun k ↦ zerothOrderRoundEnd_congr
        (O₁ := O k) (O₂ := O' k) (η := etaSchedule η₀ ω k) (M₀ := M₀) (M := M)
        (radVal := radVal k) (radGrad := radGrad k) (bCon := bCon k) (T := T k) (n := n k)
        (hst k.1) fun t j z ↦ zerothOrderOracle_point_congr rfl ⟨rfl, hW k t j⟩
      have hendK : zerothOrderRoundEnd (O K) (etaSchedule η₀ ω K) M₀ M (radVal K) (radGrad K)
          (bCon K) (T K) (n K) (start W K) (W ⟨K, Nat.lt_succ_self K⟩) = _ :=
        hend ⟨K, Nat.lt_succ_self K⟩
      change (W ∈ multiEvent O start) ↔ (W ∈ multiEvent O' start')
      simp only [multiEvent, Set.mem_ofPred_eq, start, start', htr, hend, hendK]
  change 1 - _ ≤ (zerothOrderMultiRoundMeasure d μNoise T n K).real (multiEvent O start)
  rw [measureReal_congr hset_multi]; exact hmain

end TrajectoryLifting

end Papers.arxiv_2207_10415
