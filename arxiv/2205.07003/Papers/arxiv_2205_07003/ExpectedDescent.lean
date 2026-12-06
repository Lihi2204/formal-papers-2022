/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongyu Wang, Peng Yi, Jie Chen, "An Optimal
   Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games",
   arXiv:2205.07003, https://arxiv.org/abs/2205.07003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07003.StochasticOracle

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Expected Bregman Descent and Complete-Graph Specialization

Proposition 1 (expected Bregman descent recursion, Eq. (17)) and Remark 1 (complete-graph
specialization recovering Kotsalis et al. 2020, Theorem 3.3) for `arXiv:2205.07003v1`.

## Main declarations

- Expected Bregman descent & complete-graph specialization: `proposition1_expected_bregman_bound`,
  `completeGraph_isValidGraphSequence`, `completeGraph_selfLoop_ge`,
  `remark1_complete_graph_bound`.

## Source correspondence

- `Automatica_OE_AggregativeGame_0301.tex` (`arXiv:2205.07003v1`):
  - Section 3.2 & Section 4.2 (`Automatica_OE_AggregativeGame_0301.tex:486-519`, Proposition 1,
    Eq. (17), Remark 1): `proposition1_expected_bregman_bound`,
    `completeGraph_isValidGraphSequence`, `completeGraph_selfLoop_ge`,
    `remark1_complete_graph_bound`.

## Formalization Notes

`proposition1_expected_bregman_bound` takes the Nedić–Ozdaglar self-loop lower bound
`hself : ∀ k i, η ≤ W k i i` explicitly alongside `IsValidGraphSequence W η B`;
`remark1_complete_graph_bound` discharges it internally via `completeGraph_selfLoop_ge`.
-/

public section

open Filter Set MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2205_07003

private lemma integrable_and_integral_finset_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type} (s : Finset ι) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
      ∫ ω, ∑ i ∈ s, g i ω ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hint_a := hg a (Finset.mem_insert_self a s)
    rw [h1]
    exact ⟨hint_a.add hint_s, by rw [integral_add hint_a hint_s, Finset.sum_insert ha, heq_s]⟩

private lemma integral_finset_sum_of_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type} (s : Finset ι) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, ∑ i ∈ s, g i ω ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P :=
  (integrable_and_integral_finset_sum s g hg).2

private lemma continuous_jointBregmanDiv {N m : ℕ} {h : StrategySpace m → ℝ}
    (hh_diff : ContDiff ℝ 1 h) :
    Continuous (fun p : JointStrategy N m × JointStrategy N m ↦ jointBregmanDiv h p.1 p.2) := by
  simp only [jointBregmanDiv_def]
  have hterm : ∀ i : Fin N, Continuous (fun p : JointStrategy N m × JointStrategy N m ↦
      bregmanDiv h (p.1 i) (p.2 i)) := by
    intro i
    simp only [bregmanDiv_def, bregmanDivergence_def]
    have hc1 : Continuous (fun p : JointStrategy N m × JointStrategy N m ↦ p.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ StrategySpace m) i).comp continuous_fst
    have hc2 : Continuous (fun p : JointStrategy N m × JointStrategy N m ↦ p.2 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ StrategySpace m) i).comp continuous_snd
    refine ((hh_diff.continuous.comp hc2).sub (hh_diff.continuous.comp hc1)).sub ?_
    exact ((hh_diff.continuous_fderiv one_ne_zero).comp hc1).clm_apply (hc2.sub hc1)
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun p : JointStrategy N m × JointStrategy N m ↦
        ∑ i ∈ insert a s, bregmanDiv h (p.1 i) (p.2 i)) =
        fun p ↦ bregmanDiv h (p.1 a) (p.2 a) + ∑ i ∈ s, bregmanDiv h (p.1 i) (p.2 i) :=
      funext fun p ↦ Finset.sum_insert ha
    rw [h1]
    exact (hterm a).add ih

private lemma integrable_jointBregmanDiv_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h)
    (r : ℕ) (xStar : JointStrategy N m) :
    Integrable (fun ω ↦ jointBregmanDiv h (x r ω) xStar) P := by
  let g : JointStrategy N m → ℝ := fun z ↦ jointBregmanDiv h z xStar
  have hg_cont : Continuous g :=
    (continuous_jointBregmanDiv hh_diff).comp (continuous_id.prodMk continuous_const)
  have hcomp := isCompact_jointStrategySet hgame.compact
  obtain ⟨M₁, hM₁⟩ := (hcomp.image hg_cont).bddAbove
  obtain ⟨M₂, hM₂⟩ := (hcomp.image hg_cont).bddBelow
  refine Integrable.of_bound (hg_cont.comp_aestronglyMeasurable (hmodel.aestronglyMeasurable_x r))
    (max |M₁| |M₂|) (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hx_mem := algTrajectory_mem_jointStrategySet (hmodel.traj ω) hgame hh_diff r
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlow : M₂ ≤ g (x r ω) := hM₂ ⟨x r ω, hx_mem, rfl⟩
    linarith [neg_abs_le M₂, le_max_right |M₁| |M₂|]
  · have hhigh : g (x r ω) ≤ M₁ := hM₁ ⟨x r ω, hx_mem, rfl⟩
    linarith [le_abs_self M₁, le_max_left |M₁| |M₂|]

private lemma integrable_jointBregmanDiv_step {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h) (k : ℕ) :
    Integrable (fun ω ↦ jointBregmanDiv h (x k ω) (x (k + 1) ω)) P := by
  have hg_cont : Continuous (fun p : JointStrategy N m × JointStrategy N m ↦
      jointBregmanDiv h p.1 p.2) := continuous_jointBregmanDiv hh_diff
  have hcomp := (isCompact_jointStrategySet hgame.compact).prod
    (isCompact_jointStrategySet hgame.compact)
  obtain ⟨M₁, hM₁⟩ := (hcomp.image hg_cont).bddAbove
  obtain ⟨M₂, hM₂⟩ := (hcomp.image hg_cont).bddBelow
  have haes : AEStronglyMeasurable (fun ω ↦ (x k ω, x (k + 1) ω)) P :=
    (hmodel.aestronglyMeasurable_x k).prodMk (hmodel.aestronglyMeasurable_x (k + 1))
  refine Integrable.of_bound (hg_cont.comp_aestronglyMeasurable haes) (max |M₁| |M₂|)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hk_mem : (x k ω, x (k + 1) ω) ∈ jointStrategySet X ×ˢ jointStrategySet X :=
    ⟨algTrajectory_mem_jointStrategySet (hmodel.traj ω) hgame hh_diff k,
      algTrajectory_mem_jointStrategySet (hmodel.traj ω) hgame hh_diff (k + 1)⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlow : M₂ ≤ jointBregmanDiv h (x k ω) (x (k + 1) ω) := hM₂ ⟨_, hk_mem, rfl⟩
    linarith [neg_abs_le M₂, le_max_right |M₁| |M₂|]
  · have hhigh : jointBregmanDiv h (x k ω) (x (k + 1) ω) ≤ M₁ := hM₁ ⟨_, hk_mem, rfl⟩
    linarith [le_abs_self M₁, le_max_left |M₁| |M₂|]

/-! ### 1. Proposition 1 and Complete-Graph Specialization -/

section Proposition1

/-- Expected Bregman descent inequality (Proposition 1, Eq. (17)). -/
theorem proposition1_expected_bregman_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    {L μ η : ℝ} {B : ℕ} {Lf : Fin N → ℝ} {xStar : JointStrategy N m}
    (hmodel : StochasticAlgModel P ℱ X f h W α lam d ψ law ξ qSample x v vHat ν)
    (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N η B (totalStrategyBound X) + totalStrategyBound X))
    (hh_sc : StrongConvexOn Set.univ 1 h) (hh_diff : ContDiff ℝ 1 h)
    (hxStar : xStar ∈ jointStrategySet X)
    (hmono : IsStronglyMonotoneGame X f h xStar μ)
    {t : ℕ} (ht : 1 ≤ t)
    {θ : ℕ → ℝ} (hθ0 : θ 0 = 0)
    (hθ_pos : ∀ k ≥ 1, 0 < θ k) (hα_pos : ∀ k ≥ 1, 0 < α k) (hlam_nonneg : ∀ k ≥ 1, 0 ≤ lam k)
    (hrela1 : ∀ k ≥ 1, θ (k + 1) * α (k + 1) * lam (k + 1) = θ k * α k)
    (hrela2 : ∀ k ≥ 2, 16 * α k ^ 2 * lam k ^ 2 * L ^ 2 * θ k ≤ θ (k - 1))
    (hθ_step : ∀ k ≥ 2, θ k ≤ θ (k - 1) * (2 * μ * α (k - 1) + 1))
    (hα_le : ∀ k ≥ 1, 8 * L ^ 2 * α k ^ 2 ≤ 1) :
    θ t * (2 * μ * α t + 1 / 2) * ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P +
      ∑ k ∈ Finset.Icc 1 (t - 1), (θ k / 4) * ∫ ω, jointBregmanDiv h (x k ω) (x (k + 1) ω) ∂P ≤
    θ 1 * ∫ ω, jointBregmanDiv h (x 1 ω) xStar ∂P +
      8 * (∑ i : Fin N, (ν i) ^ 2) * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 +
      2 * θ t * α t ^ 2 * ∑ i : Fin N, (ν i) ^ 2 +
      θ 1 * α 1 * lam 1 * ∫ ω, consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) 1 ∂P +
      2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k *
        ∫ ω, consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) (k + 1) ∂P := by
  have hN : 1 ≤ N := hgraph.one_le_N
  obtain ⟨MH, hMH_def⟩ : ∃ x, x = totalStrategyBound X := ⟨_, rfl⟩
  obtain ⟨Ctilde, hCtilde_def⟩ : ∃ x, x = consensusConstant N η B MH := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ x, x = (N : ℝ) * Ctilde + MH := ⟨_, rfl⟩
  obtain ⟨ζ, hζ_def⟩ : ∃ f', f' = fun r ω ↦
    gradNoise f (fun s ↦ x s ω) (fun s i ↦ vHat s ω i) (fun s i ↦ qSample s ω i) r := ⟨_, rfl⟩
  obtain ⟨ε, hε_def⟩ : ∃ f', f' = fun r ω ↦
    consensusError X Lf (fun s ↦ x s ω) (fun s i ↦ vHat s ω i) r := ⟨_, rfl⟩
  obtain ⟨νSq, hνSq_def⟩ : ∃ x, x = ∑ i : Fin N, (ν i) ^ 2 := ⟨_, rfl⟩
  have hC_nonneg : 0 ≤ Ctilde := by
    rw [hCtilde_def, hMH_def]
    exact consensusConstant_nonneg hgraph (totalStrategyBound_nonneg hgame)
  have hcons : ∀ ω r i, ‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖ ≤
      (N : ℝ) * Ctilde := by
    intro ω r i
    rw [hCtilde_def, hMH_def]
    exact norm_nsmul_vHat_sub_strategyAggregate_le (hmodel.traj ω) hgraph hself hgame hh_diff r i
  have hlip' : IsLipschitzGame X f L Lf R := by
    rwa [hR_def, hCtilde_def, hMH_def]
  have hD_const_int : ∀ r, Integrable (fun ω ↦ jointBregmanDiv h (x r ω) xStar) P :=
    fun r ↦ integrable_jointBregmanDiv_const hmodel hgame hh_diff r xStar
  have hD_step_int : ∀ k, Integrable (fun ω ↦ jointBregmanDiv h (x k ω) (x (k + 1) ω)) P :=
    fun k ↦ integrable_jointBregmanDiv_step hmodel hgame hh_diff k
  have hε_int : ∀ {r : ℕ}, 1 ≤ r → Integrable (fun ω ↦ ε r ω) P := by
    intro r hr
    rw [hε_def]
    exact integrable_consensusError hmodel hgraph hself hgame hlip hh_diff hr
  have hnorm_xStar_int : ∀ r, Integrable (fun ω ↦ ‖x r ω - xStar‖ ^ 2) P := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · have heq : (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) = fun ω ↦ ‖x 1 ω - xStar‖ ^ 2 :=
        funext fun ω ↦ by rw [(hmodel.traj ω).init_x]
      rw [heq]
      exact (hmodel.memLp_x_sub hgame hh_diff le_rfl xStar).norm.integrable_sq
    · exact (hmodel.memLp_x_sub hgame hh_diff
        (Nat.one_le_iff_ne_zero.mpr hr0) xStar).norm.integrable_sq
  -- Pointwise operator bound.
  have hF_bd : ∀ ω {r : ℕ}, 1 ≤ r →
      2 * μ * jointBregmanDiv h (x r ω) xStar - ε r ω ≤
        ∑ i : Fin N, inner ℝ (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i))
          (x r ω i - xStar i) := by
    intro ω r hr
    have hx_mem := algTrajectory_mem_jointStrategySet (hmodel.traj ω) hgame hh_diff r
    have hsplit : ∑ i : Fin N,
          inner ℝ (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i))
            (x r ω i - xStar i) =
        inner ℝ (pseudoGrad f (x r ω)) (x r ω - xStar) +
        ∑ i : Fin N, inner ℝ
          (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i) -
            pseudoGradComponent f (x r ω) i)
          (x r ω i - xStar i) := by
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, pseudoGrad_apply]
      rw [← inner_add_left, add_sub_cancel]
    have hz1 : ∀ i, ‖(N : ℝ) • vHat (r + 1) ω i‖ ≤ R := by
      intro i
      rw [hR_def, hMH_def]
      calc ‖(N : ℝ) • vHat (r + 1) ω i‖
          = ‖((N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)) +
              strategyAggregate (x r ω)‖ := by abel_nf
        _ ≤ ‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖ +
              ‖strategyAggregate (x r ω)‖ := norm_add_le _ _
        _ ≤ (N : ℝ) * Ctilde + totalStrategyBound X :=
            add_le_add (hcons ω r i) (norm_strategyAggregate_le hgame hx_mem)
    have hz2 : ‖strategyAggregate (x r ω)‖ ≤ R := by
      have : 0 ≤ (N : ℝ) * Ctilde := mul_nonneg (Nat.cast_nonneg N) hC_nonneg
      rw [hR_def, hMH_def]
      linarith [norm_strategyAggregate_le hgame hx_mem]
    have herr_le : - ε r ω ≤ ∑ i : Fin N, inner ℝ
        (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i) -
          pseudoGradComponent f (x r ω) i)
        (x r ω i - xStar i) := by
      have hcoord : ∀ i : Fin N,
          - (2 * Lf i * playerBound (X i) *
              (‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖ +
                ‖(N : ℝ) • vHat r ω i - strategyAggregate (x (r - 1) ω)‖)) ≤
            inner ℝ (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i) -
              pseudoGradComponent f (x r ω) i) (x r ω i - xStar i) := by
        intro i
        have hlip_i := hlip'.localAgg_lipschitz i (x r ω i) (mem_jointStrategySet.mp hx_mem i)
          ((N : ℝ) • vHat (r + 1) ω i) (strategyAggregate (x r ω)) (hz1 i) hz2
        have hxi_bd : ‖x r ω i - xStar i‖ ≤ 2 * playerBound (X i) := by
          calc ‖x r ω i - xStar i‖ ≤ ‖x r ω i‖ + ‖xStar i‖ := norm_sub_le _ _
            _ ≤ playerBound (X i) + playerBound (X i) :=
                add_le_add
                  (norm_le_playerBound (hgame.compact i) (mem_jointStrategySet.mp hx_mem i))
                  (norm_le_playerBound (hgame.compact i) (mem_jointStrategySet.mp hxStar i))
            _ = 2 * playerBound (X i) := by ring
        have hcs : - (‖localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i) -
              pseudoGradComponent f (x r ω) i‖ * ‖x r ω i - xStar i‖) ≤
            inner ℝ (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i) -
              pseudoGradComponent f (x r ω) i) (x r ω i - xStar i) :=
          neg_le_of_abs_le (abs_real_inner_le_norm _ _)
        have hmul_bd : ‖localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i) -
              pseudoGradComponent f (x r ω) i‖ * ‖x r ω i - xStar i‖ ≤
            2 * Lf i * playerBound (X i) *
              ‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖ := by
          rw [pseudoGradComponent_def]
          calc ‖localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i) -
                localAggOperator (f i) (x r ω i) (strategyAggregate (x r ω))‖ *
                ‖x r ω i - xStar i‖
              ≤ (Lf i * ‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖) *
                  (2 * playerBound (X i)) :=
                mul_le_mul hlip_i hxi_bd (norm_nonneg _)
                  (mul_nonneg (hlip'.Lf_nonneg i) (norm_nonneg _))
            _ = 2 * Lf i * playerBound (X i) *
                  ‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖ := by ring
        have hnonneg2 : 0 ≤ 2 * Lf i * playerBound (X i) *
            ‖(N : ℝ) • vHat r ω i - strategyAggregate (x (r - 1) ω)‖ :=
          mul_nonneg
            (mul_nonneg (mul_nonneg (by positivity) (hlip'.Lf_nonneg i))
              (playerBound_nonneg (hgame.nonempty i) (hgame.compact i)))
            (norm_nonneg _)
        linarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ ↦ hcoord i
      have heq : ∑ i : Fin N, -(2 * Lf i * playerBound (X i) *
          (‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖ +
            ‖(N : ℝ) • vHat r ω i - strategyAggregate (x (r - 1) ω)‖)) = - ε r ω := by
        simp only [hε_def, consensusError_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    linarith [hmono.monotone_ineq (x r ω) hx_mem]
  -- Expectation of inner product with qSample.
  have hsum_int_of_mem : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → Ω → ℝ),
      (∀ i ∈ s, Integrable (g i) P) → Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P :=
    fun s g hg ↦ (integrable_and_integral_finset_sum s g hg).1
  have hF_int : ∀ r ≥ 1, Integrable (fun ω ↦ ∑ i : Fin N, inner ℝ
      (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i))
      (x r ω i - xStar i)) P := by
    intro r hr
    refine hsum_int_of_mem (Finset.univ : Finset (Fin N))
      (fun i ω ↦ inner ℝ (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i))
        (x r ω i - xStar i)) fun i _ ↦ ?_
    have hv_m : Measurable (fun ω ↦ (N : ℝ) • vHat (r + 1) ω i) :=
      (((hmodel.vHat_adapted r hr i).mono (ℱ.le r)).measurable).const_smul (N : ℝ)
    have hx_m' : Measurable (fun ω ↦ x r ω i) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ StrategySpace m) i).comp_stronglyMeasurable
        ((hmodel.x_adapted r hr).mono (ℱ.le r))).measurable
    let Psub := {p : StrategySpace m × StrategySpace m // p.1 ∈ X i}
    have hF_sub_cont : Continuous (fun p : Psub ↦ localAggOperator (f i) p.1.1 p.1.2) :=
      (continuousOn_localAggOperator (hgame.contDiff_cost i)).comp_continuous
        continuous_subtype_val fun p ↦ ⟨p.2, Set.mem_univ _⟩
    let toPsub : Ω → Psub := fun ω ↦
      ⟨(x r ω i, (N : ℝ) • vHat (r + 1) ω i),
        mem_jointStrategySet.mp
          (algTrajectory_mem_jointStrategySet (hmodel.traj ω) hgame hh_diff r) i⟩
    have htoPsub : Measurable toPsub := (hx_m'.prodMk hv_m).subtype_mk
    have hF_aes : AEStronglyMeasurable (fun ω ↦
        localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i)) P :=
      (hF_sub_cont.measurable.comp htoPsub).aestronglyMeasurable
    have haes_F : AEStronglyMeasurable (fun ω ↦ inner ℝ
        (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i))
        (x r ω i - xStar i)) P :=
      hF_aes.inner (hx_m'.sub measurable_const).aestronglyMeasurable
    let B_i : ℝ := gradBound X f η B Lf i * (2 * playerBound (X i))
    refine Integrable.of_bound haes_F (max |B_i| 0) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hx_m := algTrajectory_mem_jointStrategySet (hmodel.traj ω) hgame hh_diff r
    have hC0 : 0 ≤ consensusConstant N η B (totalStrategyBound X) := by
      rwa [← hMH_def, ← hCtilde_def]
    have hcons0 : ‖(N : ℝ) • vHat (r + 1) ω i - strategyAggregate (x r ω)‖ ≤
        (N : ℝ) * consensusConstant N η B (totalStrategyBound X) := by
      simpa only [hCtilde_def, hMH_def] using hcons ω r i
    have hcons_div : ‖(N : ℝ)⁻¹ • strategyAggregate (x r ω) - vHat (r + 1) ω i‖ ≤
        consensusConstant N η B (totalStrategyBound X) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
      have heq : (N : ℝ)⁻¹ • strategyAggregate (x r ω) - vHat (r + 1) ω i =
          (N : ℝ)⁻¹ • (strategyAggregate (x r ω) - (N : ℝ) • vHat (r + 1) ω i) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), norm_sub_rev]
      exact (inv_mul_le_iff₀ hNpos).mpr hcons0
    have hFb := norm_localAggOperator_le_gradBound hgame hlip hC0 hx_m hcons_div hN
    have hxb : ‖x r ω i - xStar i‖ ≤ 2 * playerBound (X i) := by
      calc ‖x r ω i - xStar i‖ ≤ ‖x r ω i‖ + ‖xStar i‖ := norm_sub_le _ _
        _ ≤ playerBound (X i) + playerBound (X i) :=
            add_le_add (norm_le_playerBound (hgame.compact i) (mem_jointStrategySet.mp hx_m i))
              (norm_le_playerBound (hgame.compact i) (mem_jointStrategySet.mp hxStar i))
        _ = 2 * playerBound (X i) := by ring
    calc ‖inner ℝ (localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i))
          (x r ω i - xStar i)‖
        ≤ ‖localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i)‖ *
            ‖x r ω i - xStar i‖ := abs_real_inner_le_norm _ _
      _ ≤ B_i := mul_le_mul hFb hxb (norm_nonneg _)
            ((norm_nonneg _).trans hFb)
      _ ≤ max |B_i| 0 := (le_abs_self B_i).trans (le_max_left _ _)
  have hq_int : ∀ r ≥ 1, Integrable (fun ω ↦ ∑ i : Fin N, inner ℝ (qSample r ω i)
      (x r ω i - xStar i)) P := by
    intro r hr
    have heq : (fun ω ↦ ∑ i : Fin N, inner ℝ (qSample r ω i) (x r ω i - xStar i)) =
        fun ω ↦ (∑ i : Fin N, inner ℝ (localAggOperator (f i) (x r ω i)
          ((N : ℝ) • vHat (r + 1) ω i)) (x r ω i - xStar i)) +
          inner ℝ (ζ r ω) (x r ω - xStar) := by
      ext ω
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, hζ_def, gradNoise_apply]
      have hvec : qSample r ω i =
          localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i) +
          (qSample r ω i -
            localAggOperator (f i) (x r ω i) ((N : ℝ) • vHat (r + 1) ω i)) := by abel
      conv_lhs => rw [hvec]
      rw [inner_add_left]
    rw [heq]
    have hζ_mem : MemLp (fun ω ↦ ζ r ω) 2 P := by
      rw [hζ_def]; exact hmodel.memLp_gradNoise hgame hh_diff r
    exact (hF_int r hr).add (hζ_mem.integrable_inner
      (hmodel.memLp_x_sub hgame hh_diff hr xStar))
  have hq_exp : ∀ k ∈ Finset.Icc 1 t,
      2 * μ * ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P - ∫ ω, ε (k + 1) ω ∂P ≤
        ∫ ω, ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) ∂P := by
    intro k hk
    have hk1 : 1 ≤ k + 1 := by omega
    have heq : (fun ω ↦ ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i)) =
        fun ω ↦ (∑ i : Fin N, inner ℝ (localAggOperator (f i) (x (k + 1) ω i)
          ((N : ℝ) • vHat (k + 2) ω i)) (x (k + 1) ω i - xStar i)) +
          inner ℝ (ζ (k + 1) ω) (x (k + 1) ω - xStar) := by
      ext ω
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply, hζ_def, gradNoise_apply]
      have hvec : qSample (k + 1) ω i =
          localAggOperator (f i) (x (k + 1) ω i) ((N : ℝ) • vHat (k + 2) ω i) +
          (qSample (k + 1) ω i -
            localAggOperator (f i) (x (k + 1) ω i) ((N : ℝ) • vHat (k + 2) ω i)) := by abel
      conv_lhs => rw [hvec]
      rw [inner_add_left]
    have hζ_mem : MemLp (fun ω ↦ ζ (k + 1) ω) 2 P := by
      rw [hζ_def]; exact hmodel.memLp_gradNoise hgame hh_diff (k + 1)
    have hζ_orth : ∫ ω, inner ℝ (ζ (k + 1) ω) (x (k + 1) ω - xStar) ∂P = 0 := by
      rw [hζ_def]; exact hmodel.integral_inner_gradNoise_eq_zero hgame hh_diff hk1 xStar
    rw [heq, integral_add (hF_int (k + 1) hk1)
      (hζ_mem.integrable_inner (hmodel.memLp_x_sub hgame hh_diff hk1 xStar)),
      hζ_orth, add_zero]
    have hmono_int := integral_mono ((hD_const_int (k + 1)).const_mul (2 * μ) |>.sub
      (hε_int hk1)) (hF_int (k + 1) hk1) (fun ω ↦ hF_bd ω hk1)
    change (∫ ω, (2 * μ * jointBregmanDiv h (x (k + 1) ω) xStar - ε (k + 1) ω) ∂P) ≤ _
      at hmono_int
    rw [integral_sub ((hD_const_int (k + 1)).const_mul (2 * μ)) (hε_int hk1),
      integral_const_mul] at hmono_int
    exact hmono_int
  -- Noise difference second moment bound.
  have hζ_memLp : ∀ r, MemLp (fun ω ↦ ζ r ω) 2 P := fun r ↦ by
    rw [hζ_def]; exact hmodel.memLp_gradNoise hgame hh_diff r
  have hζ_sq_int : ∀ r, Integrable (fun ω ↦ ‖ζ r ω‖ ^ 2) P := fun r ↦ by
    rw [hζ_def]; exact hmodel.integrable_gradNoise_sq hgame hh_diff r
  have hζ_sq_le : ∀ r, ∫ ω, ‖ζ r ω‖ ^ 2 ∂P ≤ νSq := fun r ↦ by
    rw [hζ_def, hνSq_def]; exact hmodel.integral_gradNoise_sq_le hgame hh_diff r
  have hζ_diff_int : ∀ k, Integrable (fun ω ↦ ‖ζ k ω - ζ (k - 1) ω‖ ^ 2) P := by
    intro k
    exact ((hζ_memLp k).sub (hζ_memLp (k - 1))).norm.integrable_sq
  have hζ_diff_exp : ∀ k, ∫ ω, ‖ζ k ω - ζ (k - 1) ω‖ ^ 2 ∂P ≤ 4 * νSq := by
    intro k
    have hpt : ∀ ω, ‖ζ k ω - ζ (k - 1) ω‖ ^ 2 ≤ 2 * ‖ζ k ω‖ ^ 2 + 2 * ‖ζ (k - 1) ω‖ ^ 2 := by
      intro ω
      have htri : ‖ζ k ω - ζ (k - 1) ω‖ ≤ ‖ζ k ω‖ + ‖ζ (k - 1) ω‖ := norm_sub_le _ _
      have hsq : ‖ζ k ω - ζ (k - 1) ω‖ ^ 2 ≤ (‖ζ k ω‖ + ‖ζ (k - 1) ω‖) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (by positivity)]; exact htri)
      nlinarith [sq_nonneg (‖ζ k ω‖ - ‖ζ (k - 1) ω‖)]
    have hmono1 := integral_mono (hζ_diff_int k)
      (((hζ_sq_int k).const_mul 2).add ((hζ_sq_int (k - 1)).const_mul 2)) hpt
    dsimp only [Pi.add_apply] at hmono1
    rw [integral_add ((hζ_sq_int k).const_mul 2) ((hζ_sq_int (k - 1)).const_mul 2),
      integral_const_mul, integral_const_mul] at hmono1
    linarith [hζ_sq_le k, hζ_sq_le (k - 1)]
  -- Terminal cross-term bound.
  have hmem_dx : MemLp (fun ω ↦ x (t + 1) ω - x t ω) 2 P := by
    convert (hmodel.memLp_x_sub hgame hh_diff (by omega : 1 ≤ t + 1) 0).sub
      (hmodel.memLp_x_sub hgame hh_diff ht 0) using 1
    ext ω; simp
  have hterm_t_exp : - 2 * θ t * α t ^ 2 * νSq ≤
      (θ t / 4) * ∫ ω, jointBregmanDiv h (x t ω) (x (t + 1) ω) ∂P -
        α t * θ t * ∫ ω, inner ℝ (ζ (t + 1) ω - ζ t ω) (x (t + 1) ω - xStar) ∂P := by
    have hcross_eq : ∫ ω, inner ℝ (ζ (t + 1) ω - ζ t ω) (x (t + 1) ω - xStar) ∂P =
        - ∫ ω, inner ℝ (ζ t ω) (x (t + 1) ω - x t ω) ∂P := by
      have hid : (fun ω ↦ inner ℝ (ζ (t + 1) ω - ζ t ω) (x (t + 1) ω - xStar)) =
          fun ω ↦ inner ℝ (ζ (t + 1) ω) (x (t + 1) ω - xStar) -
            inner ℝ (ζ t ω) (x (t + 1) ω - x t ω) -
            inner ℝ (ζ t ω) (x t ω - xStar) := by
        ext ω
        have hxid : x (t + 1) ω - xStar = (x (t + 1) ω - x t ω) + (x t ω - xStar) := by abel
        rw [inner_sub_left, hxid, inner_add_right, inner_add_right]
        abel
      have hi1 : Integrable (fun ω ↦ inner ℝ (ζ (t + 1) ω) (x (t + 1) ω - xStar)) P :=
        (hζ_memLp (t + 1)).integrable_inner
          (hmodel.memLp_x_sub hgame hh_diff (by omega) xStar)
      have hi2 : Integrable (fun ω ↦ inner ℝ (ζ t ω) (x (t + 1) ω - x t ω)) P :=
        (hζ_memLp t).integrable_inner hmem_dx
      have hi3 : Integrable (fun ω ↦ inner ℝ (ζ t ω) (x t ω - xStar)) P :=
        (hζ_memLp t).integrable_inner (hmodel.memLp_x_sub hgame hh_diff ht xStar)
      have hs1 := integral_sub (hi1.sub hi2) hi3
      have hs2 := integral_sub hi1 hi2
      dsimp only [Pi.sub_apply] at hs1 hs2
      have ho1 : ∫ ω, inner ℝ (ζ (t + 1) ω) (x (t + 1) ω - xStar) ∂P = 0 := by
        rw [hζ_def]; exact hmodel.integral_inner_gradNoise_eq_zero hgame hh_diff (by omega) xStar
      have ho2 : ∫ ω, inner ℝ (ζ t ω) (x t ω - xStar) ∂P = 0 := by
        rw [hζ_def]; exact hmodel.integral_inner_gradNoise_eq_zero hgame hh_diff ht xStar
      rw [hid, hs1, hs2, ho1, ho2]
      ring
    have hpt_young : ∀ ω, - 2 * α t ^ 2 * ‖ζ t ω‖ ^ 2 ≤
        (1 / 4 : ℝ) * jointBregmanDiv h (x t ω) (x (t + 1) ω) +
          α t * inner ℝ (ζ t ω) (x (t + 1) ω - x t ω) := by
      intro ω
      have hquad := jointBregmanDiv_ge_half_norm_sq hh_sc hh_diff (x t ω) (x (t + 1) ω)
      rw [norm_sub_rev] at hquad
      have hcs : - (‖ζ t ω‖ * ‖x (t + 1) ω - x t ω‖) ≤
          inner ℝ (ζ t ω) (x (t + 1) ω - x t ω) :=
        neg_le_of_abs_le (abs_real_inner_le_norm _ _)
      have hsq : 0 ≤ (1 / 8 : ℝ) * (‖x (t + 1) ω - x t ω‖ - 4 * α t * ‖ζ t ω‖) ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      have hαt := (hα_pos t ht).le
      nlinarith [show (1 / 8 : ℝ) * (‖x (t + 1) ω - x t ω‖ - 4 * α t * ‖ζ t ω‖) ^ 2 =
        (1 / 8 : ℝ) * ‖x (t + 1) ω - x t ω‖ ^ 2 -
          α t * (‖ζ t ω‖ * ‖x (t + 1) ω - x t ω‖) + 2 * α t ^ 2 * ‖ζ t ω‖ ^ 2 by ring,
        mul_le_mul_of_nonneg_left hcs hαt]
    have hi2 : Integrable (fun ω ↦ inner ℝ (ζ t ω) (x (t + 1) ω - x t ω)) P :=
      (hζ_memLp t).integrable_inner hmem_dx
    have hmy := integral_mono ((hζ_sq_int t).const_mul (- 2 * α t ^ 2))
      (((hD_step_int t).const_mul (1 / 4)).add (hi2.const_mul (α t))) hpt_young
    dsimp only [Pi.add_apply] at hmy
    rw [integral_const_mul, integral_add ((hD_step_int t).const_mul (1 / 4))
        (hi2.const_mul (α t)), integral_const_mul, integral_const_mul] at hmy
    have hθt := (hθ_pos t ht).le
    have hνt := mul_le_mul_of_nonneg_left (hζ_sq_le t)
      (mul_nonneg hθt (by positivity : 0 ≤ 2 * α t ^ 2))
    rw [hcross_eq]
    nlinarith
  -- Integrate deterministic_oe_telescope samplewise.
  have hdet_int : ∫ ω,
      ((∑ k ∈ Finset.Icc 1 t, θ k *
          (α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) +
            jointBregmanDiv h (x (k + 1) ω) xStar +
            (1 / 4 : ℝ) * jointBregmanDiv h (x k ω) (x (k + 1) ω))) -
        2 * α t ^ 2 * θ t * L ^ 2 * ‖x (t + 1) ω - xStar‖ ^ 2 -
        α t * θ t * inner ℝ (ζ (t + 1) ω - ζ t ω) (x (t + 1) ω - xStar)) ∂P ≤
      ∫ ω,
        ((∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k ω) xStar) +
          (∑ k ∈ Finset.Icc 1 t, θ k * α k * lam k * ε k ω) +
          2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 * ‖ζ k ω - ζ (k - 1) ω‖ ^ 2 +
          α t * θ t * ε (t + 1) ω) ∂P := by
    refine integral_mono ?_ ?_ fun ω ↦ ?_
    · refine ((hsum_int_of_mem (Finset.Icc (1 : ℕ) t) (fun k ω ↦ θ k *
          (α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) +
            jointBregmanDiv h (x (k + 1) ω) xStar +
            (1 / 4 : ℝ) * jointBregmanDiv h (x k ω) (x (k + 1) ω))) fun k hk ↦ ?_).sub
          ((hnorm_xStar_int (t + 1)).const_mul _)).sub
        (((hζ_memLp (t + 1)).sub (hζ_memLp t)).integrable_inner
          (hmodel.memLp_x_sub hgame hh_diff (by omega) xStar) |>.const_mul _)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact (((hq_int (k + 1) (by omega)).const_mul _).add
        (hD_const_int (k + 1))).add ((hD_step_int k).const_mul _) |>.const_mul _
    · refine (((hsum_int_of_mem (Finset.Icc (1 : ℕ) t)
            (fun k ω ↦ θ k * jointBregmanDiv h (x k ω) xStar)
            fun k _ ↦ (hD_const_int k).const_mul _).add
          (hsum_int_of_mem (Finset.Icc (1 : ℕ) t)
            (fun k ω ↦ θ k * α k * lam k * ε k ω)
            fun k hk ↦ (hε_int (Finset.mem_Icc.mp hk).1).const_mul _)).add
        ((hsum_int_of_mem (Finset.Icc (1 : ℕ) t)
            (fun k ω ↦ θ k * α k ^ 2 * lam k ^ 2 * ‖ζ k ω - ζ (k - 1) ω‖ ^ 2)
            fun k _ ↦ (hζ_diff_int k).const_mul _).const_mul 2)).add
        ((hε_int (by omega)).const_mul _)
    · rw [hζ_def, hε_def]
      exact deterministic_oe_telescope (hmodel.traj ω) hgame hlip
        hh_sc hh_diff (by simpa only [← hMH_def, ← hCtilde_def] using hC_nonneg)
        (fun r i ↦ by simpa only [← hMH_def, ← hCtilde_def] using hcons ω r i)
        ht hxStar hθ0 hθ_pos hα_pos hlam_nonneg hrela1 hrela2
  -- Expand linearity of expectations on both sides.
  have hlhs_exp : ∫ ω,
      ((∑ k ∈ Finset.Icc 1 t, θ k *
          (α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) +
            jointBregmanDiv h (x (k + 1) ω) xStar +
            (1 / 4 : ℝ) * jointBregmanDiv h (x k ω) (x (k + 1) ω))) -
        2 * α t ^ 2 * θ t * L ^ 2 * ‖x (t + 1) ω - xStar‖ ^ 2 -
        α t * θ t * inner ℝ (ζ (t + 1) ω - ζ t ω) (x (t + 1) ω - xStar)) ∂P =
      (∑ k ∈ Finset.Icc 1 t, θ k * α k *
          ∫ ω, ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) ∂P) +
        (∑ k ∈ Finset.Icc 1 t, θ k * ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P) +
        (∑ k ∈ Finset.Icc 1 t, (θ k / 4) * ∫ ω, jointBregmanDiv h (x k ω) (x (k + 1) ω) ∂P) -
        2 * α t ^ 2 * θ t * L ^ 2 * ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂P -
        α t * θ t * ∫ ω, inner ℝ (ζ (t + 1) ω - ζ t ω) (x (t + 1) ω - xStar) ∂P := by
    have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 t, θ k *
        (α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) +
          jointBregmanDiv h (x (k + 1) ω) xStar +
          (1 / 4 : ℝ) * jointBregmanDiv h (x k ω) (x (k + 1) ω))) P := by
      refine hsum_int_of_mem (Finset.Icc (1 : ℕ) t) (fun k ω ↦ θ k *
          (α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) +
            jointBregmanDiv h (x (k + 1) ω) xStar +
            (1 / 4 : ℝ) * jointBregmanDiv h (x k ω) (x (k + 1) ω))) fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact (((hq_int (k + 1) (by omega)).const_mul _).add
        (hD_const_int (k + 1))).add ((hD_step_int k).const_mul _) |>.const_mul _
    have hB_int : Integrable (fun ω ↦
        (2 * α t ^ 2 * θ t * L ^ 2) * ‖x (t + 1) ω - xStar‖ ^ 2) P :=
      (hnorm_xStar_int (t + 1)).const_mul _
    have hce_int : Integrable (fun ω ↦
        (α t * θ t) * inner ℝ (ζ (t + 1) ω - ζ t ω) (x (t + 1) ω - xStar)) P :=
      (((hζ_memLp (t + 1)).sub (hζ_memLp t)).integrable_inner
        (hmodel.memLp_x_sub hgame hh_diff (by omega) xStar)).const_mul _
    have hs1 := integral_sub (hsum_int.sub hB_int) hce_int
    have hs2 := integral_sub hsum_int hB_int
    dsimp only [Pi.sub_apply] at hs1 hs2
    rw [hs1, hs2, integral_const_mul, integral_const_mul,
      integral_finset_sum_of_mem (Finset.Icc (1 : ℕ) t) _ fun k hk ↦ ?_]
    · congr 2
      have hterm_eq : ∀ k ∈ Finset.Icc 1 t,
          ∫ ω, θ k *
            (α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) +
              jointBregmanDiv h (x (k + 1) ω) xStar +
              (1 / 4 : ℝ) * jointBregmanDiv h (x k ω) (x (k + 1) ω)) ∂P =
          θ k * α k *
              (∫ ω, ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) ∂P) +
            θ k * (∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P) +
            (θ k / 4) * (∫ ω, jointBregmanDiv h (x k ω) (x (k + 1) ω) ∂P) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hi1 : Integrable (fun ω ↦
            α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i)) P :=
          (hq_int (k + 1) (by omega)).const_mul _
        have hi2 : Integrable (fun ω ↦ jointBregmanDiv h (x (k + 1) ω) xStar) P :=
          hD_const_int (k + 1)
        have hi12 : Integrable (fun ω ↦
            α k * ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) +
              jointBregmanDiv h (x (k + 1) ω) xStar) P :=
          hi1.add hi2
        have hi3 : Integrable (fun ω ↦
            (1 / 4 : ℝ) * jointBregmanDiv h (x k ω) (x (k + 1) ω)) P :=
          (hD_step_int k).const_mul _
        rw [integral_const_mul, integral_add hi12 hi3, integral_add hi1 hi2,
          integral_const_mul, integral_const_mul]
        ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact (((hq_int (k + 1) (by omega)).const_mul _).add
        (hD_const_int (k + 1))).add ((hD_step_int k).const_mul _) |>.const_mul _
  have hrhs_exp : ∫ ω,
      ((∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k ω) xStar) +
        (∑ k ∈ Finset.Icc 1 t, θ k * α k * lam k * ε k ω) +
        2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 * ‖ζ k ω - ζ (k - 1) ω‖ ^ 2 +
        α t * θ t * ε (t + 1) ω) ∂P =
      (∑ k ∈ Finset.Icc 1 t, θ k * ∫ ω, jointBregmanDiv h (x k ω) xStar ∂P) +
        (∑ k ∈ Finset.Icc 1 t, θ k * α k * lam k * ∫ ω, ε k ω ∂P) +
        2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 * ∫ ω, ‖ζ k ω - ζ (k - 1) ω‖ ^ 2 ∂P +
        α t * θ t * ∫ ω, ε (t + 1) ω ∂P := by
    have hiA : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 t, θ k * jointBregmanDiv h (x k ω) xStar) P :=
      hsum_int_of_mem (Finset.Icc (1 : ℕ) t) (fun k ω ↦ θ k * jointBregmanDiv h (x k ω) xStar)
        fun k _ ↦ (hD_const_int k).const_mul _
    have hiB : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 t, θ k * α k * lam k * ε k ω) P :=
      hsum_int_of_mem (Finset.Icc (1 : ℕ) t) (fun k ω ↦ θ k * α k * lam k * ε k ω)
        fun k hk ↦ (hε_int (Finset.mem_Icc.mp hk).1).const_mul _
    have hiC : Integrable (fun ω ↦
        2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 * ‖ζ k ω - ζ (k - 1) ω‖ ^ 2) P :=
      (hsum_int_of_mem (Finset.Icc (1 : ℕ) t)
        (fun k ω ↦ θ k * α k ^ 2 * lam k ^ 2 * ‖ζ k ω - ζ (k - 1) ω‖ ^ 2)
        fun k _ ↦ (hζ_diff_int k).const_mul _).const_mul 2
    have hiD : Integrable (fun ω ↦ (α t * θ t) * ε (t + 1) ω) P :=
      (hε_int (by omega)).const_mul _
    have ha1 := integral_add ((hiA.add hiB).add hiC) hiD
    have ha2 := integral_add (hiA.add hiB) hiC
    have ha3 := integral_add hiA hiB
    dsimp only [Pi.add_apply] at ha1 ha2 ha3
    rw [ha1, ha2, ha3,
      integral_finset_sum_of_mem (Finset.Icc (1 : ℕ) t) _ (fun k _ ↦ (hD_const_int k).const_mul _),
      integral_finset_sum_of_mem (Finset.Icc (1 : ℕ) t) _
        (fun k hk ↦ (hε_int (Finset.mem_Icc.mp hk).1).const_mul _),
      integral_const_mul,
      integral_finset_sum_of_mem (Finset.Icc (1 : ℕ) t) _ (fun k _ ↦ (hζ_diff_int k).const_mul _),
      integral_const_mul]
    simp only [integral_const_mul]
  -- Combine all algebraic inequalities.
  have hstep_split :
      ∑ k ∈ Finset.Icc 1 t, (θ k / 4) * ∫ ω, jointBregmanDiv h (x k ω) (x (k + 1) ω) ∂P =
      (∑ k ∈ Finset.Icc 1 (t - 1), (θ k / 4) * ∫ ω, jointBregmanDiv h (x k ω) (x (k + 1) ω) ∂P) +
        (θ t / 4) * ∫ ω, jointBregmanDiv h (x t ω) (x (t + 1) ω) ∂P := by
    have hnot : t ∉ Finset.Icc 1 (t - 1) := by simp; omega
    have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert hnot, add_comm]
  have hD_nonneg : ∀ r, 0 ≤ ∫ ω, jointBregmanDiv h (x r ω) xStar ∂P := fun r ↦
    integral_nonneg fun ω ↦ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg _)).trans
      (jointBregmanDiv_ge_half_norm_sq hh_sc hh_diff (x r ω) xStar)
  have htele_D : (∑ k ∈ Finset.Icc 1 t, θ k * (2 * μ * α k + 1) *
        ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P) -
      (∑ k ∈ Finset.Icc 1 t, θ k * ∫ ω, jointBregmanDiv h (x k ω) xStar ∂P) ≥
      θ t * (2 * μ * α t + 1) * ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P -
        θ 1 * ∫ ω, jointBregmanDiv h (x 1 ω) xStar ∂P := by
    have hnot1 : t ∉ Finset.Icc 1 (t - 1) := by simp; omega
    have hIcc1 : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : 1 ∉ Finset.Icc 2 t := by simp
    have hIcc2 : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    nth_rw 1 [hIcc1]
    rw [Finset.sum_insert hnot1, hIcc2, Finset.sum_insert hnot2]
    have hshift_D : ∑ k ∈ Finset.Icc 2 t, θ k * ∫ ω, jointBregmanDiv h (x k ω) xStar ∂P =
        ∑ k ∈ Finset.Icc 1 (t - 1), θ (k + 1) * ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k + 1, by simp; omega, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have heq : (k - 1) + 1 = k := by omega
        rw [heq]
    rw [hshift_D]
    have hle_sum : ∑ k ∈ Finset.Icc 1 (t - 1), θ (k + 1) *
          ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P ≤
        ∑ k ∈ Finset.Icc 1 (t - 1), θ k * (2 * μ * α k + 1) *
          ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hs := hθ_step (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hs
      exact mul_le_mul_of_nonneg_right hs (hD_nonneg (k + 1))
    linarith
  have hterm_last : θ t * (2 * μ * α t + 1 / 2) * ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P ≤
      θ t * (2 * μ * α t + 1) * ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P -
        2 * α t ^ 2 * θ t * L ^ 2 * ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂P := by
    have hpt : ∀ ω, 4 * α t ^ 2 * L ^ 2 * ‖x (t + 1) ω - xStar‖ ^ 2 ≤
        jointBregmanDiv h (x (t + 1) ω) xStar := by
      intro ω
      have hquad := jointBregmanDiv_ge_half_norm_sq hh_sc hh_diff (x (t + 1) ω) xStar
      have hα8 := hα_le t ht
      nlinarith [sq_nonneg ‖x (t + 1) ω - xStar‖]
    have hint_le := integral_mono ((hnorm_xStar_int (t + 1)).const_mul (4 * α t ^ 2 * L ^ 2))
      (hD_const_int (t + 1)) hpt
    rw [integral_const_mul] at hint_le
    have hθt := (hθ_pos t ht).le
    nlinarith
  have hq_sum : ∑ k ∈ Finset.Icc 1 t, θ k * α k *
        (2 * μ * ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P - ∫ ω, ε (k + 1) ω ∂P) ≤
      ∑ k ∈ Finset.Icc 1 t, θ k * α k *
        ∫ ω, ∑ i : Fin N, inner ℝ (qSample (k + 1) ω i) (x (k + 1) ω i - xStar i) ∂P := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact mul_le_mul_of_nonneg_left (hq_exp k hk)
      (mul_nonneg (hθ_pos k hk1).le (hα_pos k hk1).le)
  have hnoise_sum : ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 *
        ∫ ω, ‖ζ k ω - ζ (k - 1) ω‖ ^ 2 ∂P ≤
      ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 * (4 * νSq) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact mul_le_mul_of_nonneg_left (hζ_diff_exp k)
      (mul_nonneg (mul_nonneg (hθ_pos k hk1).le (sq_nonneg _)) (sq_nonneg _))
  have hε_tele : (∑ k ∈ Finset.Icc 1 t, θ k * α k * lam k * ∫ ω, ε k ω ∂P) +
      α t * θ t * ∫ ω, ε (t + 1) ω ∂P +
      (∑ k ∈ Finset.Icc 1 t, θ k * α k * ∫ ω, ε (k + 1) ω ∂P) =
      θ 1 * α 1 * lam 1 * ∫ ω, ε 1 ω ∂P +
        2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k * ∫ ω, ε (k + 1) ω ∂P := by
    have hnot1 : 1 ∉ Finset.Icc 2 t := by simp
    have hIcc1 : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : t ∉ Finset.Icc 1 (t - 1) := by simp; omega
    have hIcc2 : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert hnot1]
    have hshift_ε : ∑ k ∈ Finset.Icc 2 t, θ k * α k * lam k * ∫ ω, ε k ω ∂P =
        ∑ k ∈ Finset.Icc 1 (t - 1), θ k * α k * ∫ ω, ε (k + 1) ω ∂P := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k + 1, by simp; omega, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have heq : (k - 1) + 1 = k := by omega
        have hr := hrela1 (k - 1) (by omega)
        rw [heq] at hr ⊢
        rw [hr]
    rw [hshift_ε]
    have htail : (∑ k ∈ Finset.Icc 1 (t - 1), θ k * α k * ∫ ω, ε (k + 1) ω ∂P) +
        α t * θ t * ∫ ω, ε (t + 1) ω ∂P =
        ∑ k ∈ Finset.Icc 1 t, θ k * α k * ∫ ω, ε (k + 1) ω ∂P := by
      conv_rhs => rw [hIcc2, Finset.sum_insert hnot2]
      ring
    rw [← hIcc1]
    linarith
  have hsum_combine : (∑ k ∈ Finset.Icc 1 t, θ k * α k *
        (2 * μ * ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P - ∫ ω, ε (k + 1) ω ∂P)) +
      (∑ k ∈ Finset.Icc 1 t, θ k * ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P) =
      (∑ k ∈ Finset.Icc 1 t, θ k * (2 * μ * α k + 1) *
        ∫ ω, jointBregmanDiv h (x (k + 1) ω) xStar ∂P) -
      (∑ k ∈ Finset.Icc 1 t, θ k * α k * ∫ ω, ε (k + 1) ω ∂P) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hnoise_mul : 2 * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 * (4 * νSq) =
      8 * νSq * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hε_app : ∀ r ω, ε r ω =
      consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) r :=
    fun r ω ↦ congr_fun (congr_fun hε_def r) ω
  conv_rhs => simp only [← hε_app]
  rw [hνSq_def] at hterm_t_exp hnoise_sum hnoise_mul
  rw [hlhs_exp, hrhs_exp] at hdet_int
  linarith

private lemma completeGraph_doublyStochastic {N : ℕ} (hN : 1 ≤ N) :
    Matrix.of (fun _ _ : Fin N ↦ 1 / (N : ℝ)) ∈ doublyStochastic ℝ (Fin N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by simp only [Matrix.of_apply]; positivity, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [Matrix.of_apply, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']
  · simp [Matrix.of_apply, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']

/-- The complete-graph uniform averaging matrix $W_k = \frac{1}{N}\mathbf{1}_N\mathbf{1}_N^\top$
satisfies `IsValidGraphSequence` with $\eta = \frac{1}{2N}$ and $B = 1$ for every $N \ge 1$. -/
theorem completeGraph_isValidGraphSequence {N : ℕ} (hN : 1 ≤ N) :
    IsValidGraphSequence (fun _ : ℕ ↦ Matrix.of (fun _ _ : Fin N ↦ 1 / (N : ℝ)))
      (1 / (2 * (N : ℝ))) 1 where
  one_le_N := hN
  eta_pos := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    positivity
  eta_lt_one := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_lt_one (by positivity)]
    linarith
  one_le_B := le_rfl
  doublyStochastic := fun _ ↦ completeGraph_doublyStochastic hN
  pos_weight_ge := fun _ _ _ _ ↦ by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  union_stronglyConnected := fun k ↦ (isStronglyConnectedUnion_iff _ 1 k).mpr fun i j ↦ by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    refine ⟨1, ![i, j], rfl, rfl, fun _ ↦ ?_⟩
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp only [Matrix.of_apply]; positivity⟩

/-- Diagonal self-loop lower bound $\frac{1}{2N} \le \frac{1}{N}$ for the uniform
complete-graph matrix. -/
theorem completeGraph_selfLoop_ge {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (i : Fin N) :
    1 / (2 * (N : ℝ)) ≤
      (fun _ : ℕ ↦ Matrix.of (fun _ _ : Fin N ↦ 1 / (N : ℝ))) k i i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

/-- Complete-graph specialization of Proposition 1 (Remark 1, lines 512–519): when
$W_k = \frac{1}{N}\mathbf{1}_N\mathbf{1}_N^\top$, the consensus error vanishes ($\varepsilon_k = 0$
for all $k \ge 1$), recovering Kotsalis et al. (2020, Theorem 3.3). -/
theorem remark1_complete_graph_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {α lam : ℕ → ℝ}
    {d : Fin N → ℕ}
    {ψ : ∀ i : Fin N, StrategySpace m → StrategySpace m → EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {law : ∀ i : Fin N, Measure (EuclideanSpace ℝ (Fin (d i)))}
    {ξ : ℕ → ∀ i : Fin N, Ω → EuclideanSpace ℝ (Fin (d i))}
    {qSample : ℕ → Ω → Fin N → StrategySpace m} {x : ℕ → Ω → JointStrategy N m}
    {v vHat : ℕ → Ω → Fin N → StrategySpace m} {ν : Fin N → ℝ}
    {L μ : ℝ} {Lf : Fin N → ℝ} {xStar : JointStrategy N m}
    (hmodel : StochasticAlgModel P ℱ X f h
      (fun _ : ℕ ↦ Matrix.of (fun _ _ : Fin N ↦ 1 / (N : ℝ)))
      α lam d ψ law ξ qSample x v vHat ν)
    (hN : 1 ≤ N)
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N (1 / (2 * (N : ℝ))) 1 (totalStrategyBound X) +
        totalStrategyBound X))
    (hh_sc : StrongConvexOn Set.univ 1 h) (hh_diff : ContDiff ℝ 1 h)
    (hxStar : xStar ∈ jointStrategySet X)
    (hmono : IsStronglyMonotoneGame X f h xStar μ)
    {t : ℕ} (ht : 1 ≤ t)
    {θ : ℕ → ℝ} (hθ0 : θ 0 = 0)
    (hθ_pos : ∀ k ≥ 1, 0 < θ k) (hα_pos : ∀ k ≥ 1, 0 < α k) (hlam_nonneg : ∀ k ≥ 1, 0 ≤ lam k)
    (hrela1 : ∀ k ≥ 1, θ (k + 1) * α (k + 1) * lam (k + 1) = θ k * α k)
    (hrela2 : ∀ k ≥ 2, 16 * α k ^ 2 * lam k ^ 2 * L ^ 2 * θ k ≤ θ (k - 1))
    (hθ_step : ∀ k ≥ 2, θ k ≤ θ (k - 1) * (2 * μ * α (k - 1) + 1))
    (hα_le : ∀ k ≥ 1, 8 * L ^ 2 * α k ^ 2 ≤ 1) :
    θ t * (2 * μ * α t + 1 / 2) * ∫ ω, jointBregmanDiv h (x (t + 1) ω) xStar ∂P +
      ∑ k ∈ Finset.Icc 1 (t - 1), (θ k / 4) * ∫ ω, jointBregmanDiv h (x k ω) (x (k + 1) ω) ∂P ≤
    θ 1 * ∫ ω, jointBregmanDiv h (x 1 ω) xStar ∂P +
      8 * (∑ i : Fin N, (ν i) ^ 2) * ∑ k ∈ Finset.Icc 1 t, θ k * α k ^ 2 * lam k ^ 2 +
      2 * θ t * α t ^ 2 * ∑ i : Fin N, (ν i) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hgraph_complete :
      IsValidGraphSequence (fun _ : ℕ ↦ Matrix.of (fun _ _ : Fin N ↦ 1 / (N : ℝ)))
        (1 / (2 * (N : ℝ))) 1 :=
    completeGraph_isValidGraphSequence hN
  have hself : ∀ k i, 1 / (2 * (N : ℝ)) ≤
      (fun _ : ℕ ↦ Matrix.of (fun _ _ : Fin N ↦ 1 / (N : ℝ))) k i i :=
    completeGraph_selfLoop_ge hN
  have hvHat_exact : ∀ ω r i, (N : ℝ) • vHat (r + 1) ω i = strategyAggregate (x r ω) := by
    intro ω r i
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [zero_add, congrFun (hmodel.traj ω).init_vHat i,
        congrFun ((hmodel.traj ω).consensus_step 1 le_rfl) i, (hmodel.traj ω).init_x]
      simp only [algConsensus_def, Matrix.of_apply, ← Finset.smul_sum, smul_smul,
        mul_one_div_cancel hNpos.ne', one_smul]
      exact sum_v_eq_strategyAggregate (hmodel.traj ω) hgraph_complete.doublyStochastic le_rfl
    · have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      rw [congrFun ((hmodel.traj ω).consensus_step r hr) i]
      simp only [algConsensus_def, Matrix.of_apply, ← Finset.smul_sum, smul_smul,
        mul_one_div_cancel hNpos.ne', one_smul]
      exact sum_v_eq_strategyAggregate (hmodel.traj ω) hgraph_complete.doublyStochastic hr
  have herr_zero : ∀ ω {k : ℕ}, 1 ≤ k →
      consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) k = 0 := by
    intro ω k hk
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    simp only [consensusError_def]
    have hsum0 : ∑ i : Fin N, Lf i * playerBound (X i) *
        (‖(N : ℝ) • vHat (k + 1) ω i - strategyAggregate (x k ω)‖ +
          ‖(N : ℝ) • vHat k ω i - strategyAggregate (x (k - 1) ω)‖) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h1 := hvHat_exact ω k i
      have h2 := hvHat_exact ω (k - 1) i
      rw [hk_eq] at h2
      simp [h1, h2]
    rw [hsum0, mul_zero]
  have hprp := proposition1_expected_bregman_bound hmodel hgraph_complete hself hgame hlip hh_sc
    hh_diff hxStar hmono ht hθ0 hθ_pos hα_pos hlam_nonneg hrela1 hrela2 hθ_step hα_le
  have hε1 : ∫ ω, consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) 1 ∂P = 0 := by
    simp [herr_zero _ le_rfl]
  have hε_sum : ∑ k ∈ Finset.Icc 1 t, θ k * α k *
      ∫ ω, consensusError X Lf (fun r ↦ x r ω) (fun r i ↦ vHat r ω i) (k + 1) ∂P = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [herr_zero _ (by omega : 1 ≤ k + 1)]
  rw [hε1, hε_sum] at hprp
  linarith

end Proposition1

end Papers.arxiv_2205_07003
