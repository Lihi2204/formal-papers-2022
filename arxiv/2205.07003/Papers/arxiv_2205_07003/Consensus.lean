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

public import Papers.arxiv_2205_07003.BregmanAnalysis
public import Papers.arxiv_2205_07003.NedicConsensus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic Aggregative Games and Distributed Operator Extrapolation: Consensus Tracking Bounds

Section 4.3 consensus tracking error bounds (`Automatica_OE_AggregativeGame_0301.tex:912-929`)
and Proposition 2 (Eq. (19), `Automatica_OE_AggregativeGame_0301.tex:523-534`) for
`arXiv:2205.07003v1`.

## Main declarations

- State-transition expansion & tracking bounds: `vHat_eq_sum_transitionMatrix`,
  `norm_strategyAggregate_div_sub_vHat_le`,
  `norm_strategyAggregate_div_sub_vHat_le_consensusConstant`,
  `norm_nsmul_vHat_sub_strategyAggregate_le`, `algTrajectory_norm_localAggOperator_le_gradBound`.
- Proposition 2 (`Automatica_OE_AggregativeGame_0301.tex:523-534`, Eq. (19)):
  `proposition2_consensus_aggregate_bound`.

## Source correspondence

- `Automatica_OE_AggregativeGame_0301.tex` (`arXiv:2205.07003v1`):
  - Section 3.2 & Section 4.3 (`Automatica_OE_AggregativeGame_0301.tex:523-534,912-959`,
    Proposition 2, Eq. (19)): `vHat_eq_sum_transitionMatrix`,
    `norm_strategyAggregate_div_sub_vHat_le`,
    `norm_strategyAggregate_div_sub_vHat_le_consensusConstant`,
    `norm_nsmul_vHat_sub_strategyAggregate_le`, `algTrajectory_norm_localAggOperator_le_gradBound`,
    `proposition2_consensus_aggregate_bound`.

## Formalization Notes

Proposition 2 and the intermediate consensus bounds take the Nedić–Ozdaglar self-loop lower
bound `hself : ∀ k i, η ≤ W k i i` explicitly alongside `IsValidGraphSequence W η B`.
-/

public section

open Filter Set Finset Matrix
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2205_07003

/-! ### 1. State-Transition Expansion and Consensus Tracking Bounds -/

section ConsensusTracking

/-- Exact state-transition expansion of the consensus estimate $\hat{v}_{i,k+1}$ for $k \ge 1$
(Section 4.3, p. 9):
$$\hat{v}_{i,k+1} = \sum_{j=1}^N [\Phi(k, 1)]_{ij} v_{j,1} +
\sum_{s=1}^k \sum_{j=1}^N [\Phi(k, s)]_{ij} (x_{j,s} - x_{j,s-1}).$$ -/
theorem vHat_eq_sum_transitionMatrix {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {h : StrategySpace m → ℝ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    vHat (k + 1) i =
      (∑ j : Fin N, transitionMatrix W k 1 i j • v 1 j) +
        ∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N, transitionMatrix W k s i j • (x s j - x (s - 1) j) := by
  induction k, hk using Nat.le_induction generalizing i with
  | base =>
    rw [halg.consensus_step 1 le_rfl]
    simp only [algConsensus_def, Finset.Icc_self, Finset.sum_singleton, transitionMatrix_self,
      Nat.sub_self, halg.init_x, sub_self, smul_zero, Finset.sum_const_zero, add_zero]
  | succ k hk ih =>
    rw [halg.consensus_step (k + 1) (Nat.le_add_left 1 k)]
    simp only [algConsensus_def]
    have hv_step : ∀ a : Fin N, v (k + 1) a = vHat (k + 1) a + (x (k + 1) a - x k a) := by
      intro a
      rw [halg.average_step k hk, algAverageUpdate_def, add_sub_assoc]
    simp_rw [hv_step, smul_add, Finset.sum_add_distrib]
    have hfirst : ∑ a : Fin N, W (k + 1) i a • vHat (k + 1) a =
        (∑ j : Fin N, transitionMatrix W (k + 1) 1 i j • v 1 j) +
          ∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N,
            transitionMatrix W (k + 1) s i j • (x s j - x (s - 1) j) := by
      simp_rw [ih, smul_add, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul, transitionMatrix_succ_of_le W (Nat.le_add_left 1 k),
          Matrix.mul_apply]
      · simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk1 : s ≤ k + 1 := (Finset.mem_Icc.mp hs).2.trans (Nat.le_succ k)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul, transitionMatrix_succ_of_le W hsk1, Matrix.mul_apply]
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hfirst, hIcc, Finset.sum_insert hnot]
    simp only [Nat.add_sub_cancel, transitionMatrix_self]
    abel

private lemma strategyAggregate_eq_init_add_sum {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {h : StrategySpace m → ℝ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    {k : ℕ} (hk : 1 ≤ k) :
    strategyAggregate (x k) =
      (∑ j : Fin N, v 1 j) + ∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N, (x s j - x (s - 1) j) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, halg.init_x, sub_self,
      Finset.sum_const_zero, add_zero, halg.init_v, strategyAggregate_def]
  | succ k hk ih =>
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    simp only [Nat.add_sub_cancel]
    rw [add_comm (∑ j : Fin N, (x (k + 1) j - x k j)), ← add_assoc, ← ih]
    simp only [strategyAggregate_def, Finset.sum_sub_distrib]
    abel

/-- Consensus tracking error expansion (`Automatica_OE_AggregativeGame_0301.tex:912`) for $k \ge 1$:
$$\left\|\frac{\sigma(\mathbf{x}_k)}{N} - \hat{v}_{i,k+1}\right\| \le
\theta \beta^k \sum_{j=1}^N \|x_{j,1}\| +
\theta \sum_{s=1}^k \beta^{k-s} \sum_{j=1}^N \|x_{j,s} - x_{j,s-1}\|.$$ -/
theorem norm_strategyAggregate_div_sub_vHat_le {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {h : StrategySpace m → ℝ} {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m} {η : ℝ} {B : ℕ}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    ‖(N : ℝ)⁻¹ • strategyAggregate (x k) - vHat (k + 1) i‖ ≤
      nedicTheta N η * nedicBeta N η B ^ k * ∑ j : Fin N, ‖x 1 j‖ +
        nedicTheta N η * ∑ s ∈ Finset.Icc 1 k,
          nedicBeta N η B ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖ := by
  have havg : (N : ℝ)⁻¹ • strategyAggregate (x k) =
      (∑ j : Fin N, (1 / (N : ℝ)) • v 1 j) +
        ∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N, (1 / (N : ℝ)) • (x s j - x (s - 1) j) := by
    rw [strategyAggregate_eq_init_add_sum halg hk, ← one_div, smul_add,
      Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.smul_sum]
  have hdiff : (N : ℝ)⁻¹ • strategyAggregate (x k) - vHat (k + 1) i =
      (∑ j : Fin N, (1 / (N : ℝ) - transitionMatrix W k 1 i j) • v 1 j) +
        ∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N,
          (1 / (N : ℝ) - transitionMatrix W k s i j) • (x s j - x (s - 1) j) := by
    rw [havg, vHat_eq_sum_transitionMatrix halg hk i, add_sub_add_comm, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_smul]
  rw [hdiff]
  have h1 : ‖∑ j : Fin N, (1 / (N : ℝ) - transitionMatrix W k 1 i j) • v 1 j‖ ≤
      nedicTheta N η * nedicBeta N η B ^ k * ∑ j : Fin N, ‖x 1 j‖ := by
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    calc ‖∑ j : Fin N, (1 / (N : ℝ) - transitionMatrix W k 1 i j) • v 1 j‖
        ≤ ∑ j : Fin N, ‖(1 / (N : ℝ) - transitionMatrix W k 1 i j) • v 1 j‖ := norm_sum_le _ _
      _ = ∑ j : Fin N, |transitionMatrix W k 1 i j - 1 / (N : ℝ)| * ‖x 1 j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, halg.init_v j]
      _ ≤ ∑ j : Fin N, (nedicTheta N η * nedicBeta N η B ^ k) * ‖x 1 j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have htm := abs_transitionMatrix_sub_inv_le_of_one_le hgraph hself le_rfl hk i j
          rw [hk_eq] at htm
          exact mul_le_mul_of_nonneg_right htm (norm_nonneg _)
      _ = nedicTheta N η * nedicBeta N η B ^ k * ∑ j : Fin N, ‖x 1 j‖ := by
          rw [← Finset.mul_sum]
  have h2 : ‖∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N,
        (1 / (N : ℝ) - transitionMatrix W k s i j) • (x s j - x (s - 1) j)‖ ≤
      nedicTheta N η * ∑ s ∈ Finset.Icc 1 k,
        nedicBeta N η B ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖ := by
    calc ‖∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N,
          (1 / (N : ℝ) - transitionMatrix W k s i j) • (x s j - x (s - 1) j)‖
        ≤ ∑ s ∈ Finset.Icc 1 k, ‖∑ j : Fin N,
            (1 / (N : ℝ) - transitionMatrix W k s i j) • (x s j - x (s - 1) j)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N,
            ‖(1 / (N : ℝ) - transitionMatrix W k s i j) • (x s j - x (s - 1) j)‖ :=
          Finset.sum_le_sum fun s _ ↦ norm_sum_le _ _
      _ = ∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N,
            |transitionMatrix W k s i j - 1 / (N : ℝ)| * ‖x s j - x (s - 1) j‖ := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      _ ≤ ∑ s ∈ Finset.Icc 1 k, ∑ j : Fin N,
            (nedicTheta N η * nedicBeta N η B ^ (k - s)) * ‖x s j - x (s - 1) j‖ := by
          refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hsk : s ≤ k := (Finset.mem_Icc.mp hs).2
          exact mul_le_mul_of_nonneg_right (abs_transitionMatrix_sub_inv_le hgraph hself hsk i j)
            (norm_nonneg _)
      _ = nedicTheta N η * ∑ s ∈ Finset.Icc 1 k,
            nedicBeta N η B ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.mul_sum, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma sum_beta_pow_sub_le_inv_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) ≤ 1 / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hbij : ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) = ∑ r ∈ Finset.range k, β ^ r := by
    refine Finset.sum_bij (fun s _ ↦ k - s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      simp only [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ h
      simp only [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      exact ⟨k - r, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro _ _
      rfl
  rw [hbij]
  have hid : ∀ n : ℕ, (1 - β) * ∑ r ∈ Finset.range n, β ^ r = 1 - β ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hidk := hid k
  have hpow : 0 ≤ β ^ k := pow_nonneg hβ0 k
  rw [le_div_iff₀ h1β, mul_comm]
  linarith

private lemma norm_strategyAggregate_div_sub_vHat_le_consensusConstant_of_pos
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m} {η : ℝ} {B : ℕ}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    ‖(N : ℝ)⁻¹ • strategyAggregate (x k) - vHat (k + 1) i‖ ≤
      consensusConstant N η B (totalStrategyBound X) := by
  have hx_mem : ∀ r, x r ∈ jointStrategySet X :=
    algTrajectory_mem_jointStrategySet halg hgame hh_diff
  set θ := nedicTheta N η
  set β := nedicBeta N η B
  set MH := totalStrategyBound X
  have hθ_pos : 0 < θ := nedicTheta_pos hgraph
  have hβ_pos : 0 < β := nedicBeta_pos hgraph
  have hβ_lt : β < 1 := nedicBeta_lt_one hgraph
  have hMH_nn : 0 ≤ MH := totalStrategyBound_nonneg hgame
  have hinit_le : ∑ j : Fin N, ‖x 1 j‖ ≤ MH := by
    rw [show MH = ∑ j : Fin N, playerBound (X j) from totalStrategyBound_def X]
    exact Finset.sum_le_sum fun j _ ↦
      norm_le_playerBound (hgame.compact j) (mem_jointStrategySet.mp (hx_mem 1) j)
  have hstep_le : ∀ s ∈ Finset.Icc 1 k, ∑ j : Fin N, ‖x s j - x (s - 1) j‖ ≤ 2 * MH := by
    intro s _
    calc ∑ j : Fin N, ‖x s j - x (s - 1) j‖
        ≤ ∑ j : Fin N, (‖x s j‖ + ‖x (s - 1) j‖) :=
          Finset.sum_le_sum fun j _ ↦ norm_sub_le _ _
      _ ≤ ∑ j : Fin N, (playerBound (X j) + playerBound (X j)) :=
          Finset.sum_le_sum fun j _ ↦
            add_le_add
              (norm_le_playerBound (hgame.compact j) (mem_jointStrategySet.mp (hx_mem s) j))
              (norm_le_playerBound (hgame.compact j)
                (mem_jointStrategySet.mp (hx_mem (s - 1)) j))
      _ = 2 * MH := by
          simp only [← two_mul, ← Finset.mul_sum]
          dsimp only [MH]
          rw [totalStrategyBound_def]
  have hterm1 : θ * β ^ k * ∑ j : Fin N, ‖x 1 j‖ ≤ θ * MH := by
    have hpow : β ^ k ≤ 1 := pow_le_one₀ hβ_pos.le hβ_lt.le
    calc θ * β ^ k * ∑ j : Fin N, ‖x 1 j‖
        ≤ θ * 1 * MH :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hθ_pos.le) hinit_le
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (mul_nonneg hθ_pos.le zero_le_one)
      _ = θ * MH := by ring
  have hterm2 : θ * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖ ≤
      2 * θ * MH / (1 - β) := by
    have hsum : ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖ ≤
        (1 / (1 - β)) * (2 * MH) := by
      calc ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖
          ≤ ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * (2 * MH) := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            exact mul_le_mul_of_nonneg_left (hstep_le s hs) (pow_nonneg hβ_pos.le _)
        _ = (∑ s ∈ Finset.Icc 1 k, β ^ (k - s)) * (2 * MH) := by rw [← Finset.sum_mul]
        _ ≤ (1 / (1 - β)) * (2 * MH) :=
            mul_le_mul_of_nonneg_right (sum_beta_pow_sub_le_inv_one_sub hβ_pos.le hβ_lt k)
              (by positivity)
    calc θ * ∑ s ∈ Finset.Icc 1 k, β ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖
        ≤ θ * ((1 / (1 - β)) * (2 * MH)) := mul_le_mul_of_nonneg_left hsum hθ_pos.le
      _ = 2 * θ * MH / (1 - β) := by ring
  have hmain := norm_strategyAggregate_div_sub_vHat_le halg hgraph hself hk i
  rw [consensusConstant_def]
  change ‖(N : ℝ)⁻¹ • strategyAggregate (x k) - vHat (k + 1) i‖ ≤
    θ * MH + 2 * θ * MH / (1 - β)
  linarith

/-- Uniform consensus tracking bound (`Automatica_OE_AggregativeGame_0301.tex:917`) for all
$r \ge 0$ (including $r = 0$):
$\left\|\frac{\sigma(\mathbf{x}_r)}{N} - \hat{v}_{i,r+1}\right\| \le \tilde{C}$. -/
theorem norm_strategyAggregate_div_sub_vHat_le_consensusConstant
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m} {η : ℝ} {B : ℕ}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h)
    (r : ℕ) (i : Fin N) :
    ‖(N : ℝ)⁻¹ • strategyAggregate (x r) - vHat (r + 1) i‖ ≤
      consensusConstant N η B (totalStrategyBound X) := by
  cases r with
  | zero =>
    rw [halg.init_x, zero_add, halg.init_vHat]
    exact norm_strategyAggregate_div_sub_vHat_le_consensusConstant_of_pos
      halg hgraph hself hgame hh_diff le_rfl i
  | succ k =>
    exact norm_strategyAggregate_div_sub_vHat_le_consensusConstant_of_pos
      halg hgraph hself hgame hh_diff (Nat.le_add_left 1 k) i

/-- Scaled uniform consensus tracking bound (`Automatica_OE_AggregativeGame_0301.tex:917`) for
all $r \ge 0$: $\|N \hat{v}_{i,r+1} - \sigma(\mathbf{x}_r)\| \le N \tilde{C}$. -/
theorem norm_nsmul_vHat_sub_strategyAggregate_le
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m} {η : ℝ} {B : ℕ}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hgame : IsValidPayoffGame X f) (hh_diff : ContDiff ℝ 1 h)
    (r : ℕ) (i : Fin N) :
    ‖(N : ℝ) • vHat (r + 1) i - strategyAggregate (x r)‖ ≤
      (N : ℝ) * consensusConstant N η B (totalStrategyBound X) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hgraph.one_le_N)
  have hvec : (N : ℝ) • vHat (r + 1) i - strategyAggregate (x r) =
      (N : ℝ) • (vHat (r + 1) i - (N : ℝ)⁻¹ • strategyAggregate (x r)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  rw [hvec, norm_smul, Real.norm_of_nonneg hNpos.le, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left
    (norm_strategyAggregate_div_sub_vHat_le_consensusConstant halg hgraph hself hgame hh_diff r i)
    hNpos.le

/-- Uniform local operator norm bound (`Automatica_OE_AggregativeGame_0301.tex:929`) along any
`AlgTrajectory` for all $k \ge 0$: $\|F_i(x_{i,k}, N \hat{v}_{i,k+1})\| \le C_i$. -/
theorem algTrajectory_norm_localAggOperator_le_gradBound
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m} {L η : ℝ} {B : ℕ} {Lf : Fin N → ℝ}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N η B (totalStrategyBound X) + totalStrategyBound X))
    (hh_diff : ContDiff ℝ 1 h)
    (k : ℕ) (i : Fin N) :
    ‖localAggOperator (f i) (x k i) ((N : ℝ) • vHat (k + 1) i)‖ ≤ gradBound X f η B Lf i :=
  norm_localAggOperator_le_gradBound hgame hlip
    (consensusConstant_nonneg hgraph (totalStrategyBound_nonneg hgame))
    (algTrajectory_mem_jointStrategySet halg hgame hh_diff k)
    (norm_strategyAggregate_div_sub_vHat_le_consensusConstant halg hgraph hself hgame hh_diff k i)
    hgraph.one_le_N

end ConsensusTracking

/-! ### 2. Proposition 2: Consensus Error Bound in Terms of Step Sizes and Gradient Noise -/

section Proposition2

private lemma gradBound_nonneg {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {L η : ℝ} {B : ℕ} {Lf : Fin N → ℝ} {R : ℝ}
    (hgraph : IsValidGraphSequence W η B) (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf R) (j : Fin N) :
    0 ≤ gradBound X f η B Lf j := by
  have hC_nn := consensusConstant_nonneg hgraph (totalStrategyBound_nonneg hgame)
  rw [gradBound_def]
  have hx0 : WithLp.toLp 2 (fun l ↦ (hgame.nonempty l).some) ∈ jointStrategySet X :=
    mem_jointStrategySet.mpr fun l ↦ (hgame.nonempty l).some_mem
  have hpg : 0 ≤ sSup ((fun z ↦ ‖pseudoGradComponent f z j‖) '' jointStrategySet X) := by
    by_cases hb : BddAbove ((fun z ↦ ‖pseudoGradComponent f z j‖) '' jointStrategySet X)
    · exact (norm_nonneg _).trans (le_csSup hb ⟨_, hx0, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hb]
  have := mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hC_nn) (hlip.Lf_nonneg j)
  linarith

/-- Proposition 2 (Eq. (19), `Automatica_OE_AggregativeGame_0301.tex:523-534`): under Assumptions
1–3 together with the self-loop lower bound $w_{ii,k} \ge \eta$, for every $k \ge 1$ and player
$i \in \mathcal{N}$,
$$\|\sigma(\mathbf{x}_k) - N \hat{v}_{i,k+1}\| \le \theta M_H N \beta^k +
\theta N \sum_{s=1}^k \beta^{k-s} \alpha_{s-1} \sum_{j=1}^N
\big((1 + 2\lambda_{s-1}) C_j + \lambda_{s-1} \|\zeta_{j,s-2}\| +
(1 + \lambda_{s-1}) \|\zeta_{j,s-1}\|\big).$$ -/
theorem proposition2_consensus_aggregate_bound
    {N m : ℕ} {X : Fin N → Set (StrategySpace m)}
    {f : Fin N → StrategySpace m → StrategySpace m → ℝ} {h : StrategySpace m → ℝ}
    {W : ℕ → Matrix (Fin N) (Fin N) ℝ} {α lam : ℕ → ℝ}
    {qSample : ℕ → Fin N → StrategySpace m} {x : ℕ → JointStrategy N m}
    {v vHat : ℕ → Fin N → StrategySpace m} {L η : ℝ} {B : ℕ} {Lf : Fin N → ℝ}
    (halg : AlgTrajectory X h W α lam qSample x v vHat)
    (hgraph : IsValidGraphSequence W η B) (hself : ∀ k i, η ≤ W k i i)
    (hgame : IsValidPayoffGame X f)
    (hlip : IsLipschitzGame X f L Lf
      ((N : ℝ) * consensusConstant N η B (totalStrategyBound X) + totalStrategyBound X))
    (hh_sc : StrongConvexOn Set.univ 1 h) (hh_diff : ContDiff ℝ 1 h)
    (hα_pos : ∀ r, 0 < α r) (hlam_nonneg : ∀ r, 0 ≤ lam r)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    ‖strategyAggregate (x k) - (N : ℝ) • vHat (k + 1) i‖ ≤
      nedicTheta N η * totalStrategyBound X * (N : ℝ) * nedicBeta N η B ^ k +
        nedicTheta N η * (N : ℝ) * ∑ s ∈ Finset.Icc 1 k,
          nedicBeta N η B ^ (k - s) * α (s - 1) * ∑ j : Fin N,
            ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
              lam (s - 1) * ‖gradNoise f x vHat qSample (s - 2) j‖ +
              (1 + lam (s - 1)) * ‖gradNoise f x vHat qSample (s - 1) j‖) := by
  have hstep_norm : ∀ s ∈ Finset.Icc 1 k, ∀ j : Fin N,
      ‖x s j - x (s - 1) j‖ ≤
        α (s - 1) * ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
          lam (s - 1) * ‖gradNoise f x vHat qSample (s - 2) j‖ +
          (1 + lam (s - 1)) * ‖gradNoise f x vHat qSample (s - 1) j‖) := by
    intro s hs j
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rcases Nat.eq_or_lt_of_le hs1 with rfl | hs2
    · simp only [Nat.sub_self, halg.init_x, sub_self, norm_zero, Nat.reduceSubDiff]
      have hCj := gradBound_nonneg hgraph hgame hlip j
      have hlam0 := hlam_nonneg 0
      have hα0 := (hα_pos 0).le
      have hinner : 0 ≤ (1 + 2 * lam 0) * gradBound X f η B Lf j +
          lam 0 * ‖gradNoise f x vHat qSample 0 j‖ +
          (1 + lam 0) * ‖gradNoise f x vHat qSample 0 j‖ := by
        have := mul_nonneg (by linarith : 0 ≤ 1 + 2 * lam 0) hCj
        have := mul_nonneg hlam0 (norm_nonneg (gradNoise f x vHat qSample 0 j))
        have := mul_nonneg (by linarith : 0 ≤ 1 + lam 0)
          (norm_nonneg (gradNoise f x vHat qSample 0 j))
        linarith
      exact mul_nonneg hα0 hinner
    · have hr1 : 1 ≤ s - 1 := by omega
      have hrs : (s - 1) + 1 = s := by omega
      have hrs_prev : (s - 1 - 1) + 1 = s - 1 := by omega
      have hr2 : (s - 1) - 1 = s - 2 := by omega
      have hprev : ‖localAggOperator (f j) (x ((s - 1) - 1) j) ((N : ℝ) • vHat (s - 1) j)‖ ≤
          gradBound X f η B Lf j := by
        have h0 := algTrajectory_norm_localAggOperator_le_gradBound halg hgraph hself hgame hlip
          hh_diff ((s - 1) - 1) j
        rwa [hrs_prev] at h0
      have hbound := norm_x_sub_x_succ_le halg hgame hh_sc hh_diff hr1 (hα_pos (s - 1))
        (hlam_nonneg (s - 1)) j
        (algTrajectory_norm_localAggOperator_le_gradBound halg hgraph hself hgame hlip hh_diff
          (s - 1) j)
        hprev
      rw [hrs, hr2, norm_sub_rev] at hbound
      linarith [show α (s - 1) * ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
          (1 + lam (s - 1)) * ‖gradNoise f x vHat qSample (s - 1) j‖ +
          lam (s - 1) * ‖gradNoise f x vHat qSample (s - 2) j‖) =
        α (s - 1) * ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
          lam (s - 1) * ‖gradNoise f x vHat qSample (s - 2) j‖ +
          (1 + lam (s - 1)) * ‖gradNoise f x vHat qSample (s - 1) j‖) by ring]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hgraph.one_le_N)
  have hvec : strategyAggregate (x k) - (N : ℝ) • vHat (k + 1) i =
      (N : ℝ) • ((N : ℝ)⁻¹ • strategyAggregate (x k) - vHat (k + 1) i) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  rw [hvec, norm_smul, Real.norm_of_nonneg hNpos.le]
  have hdiv_le := norm_strategyAggregate_div_sub_vHat_le halg hgraph hself hk i
  have hinit_le : ∑ j : Fin N, ‖x 1 j‖ ≤ totalStrategyBound X := by
    rw [totalStrategyBound_def]
    exact Finset.sum_le_sum fun j _ ↦
      norm_le_playerBound (hgame.compact j)
        (mem_jointStrategySet.mp (algTrajectory_mem_jointStrategySet halg hgame hh_diff 1) j)
  have hθ_nn := (nedicTheta_pos hgraph).le
  have hβ_nn := (nedicBeta_pos hgraph).le
  have h1 : (N : ℝ) * (nedicTheta N η * nedicBeta N η B ^ k * ∑ j : Fin N, ‖x 1 j‖) ≤
      nedicTheta N η * totalStrategyBound X * (N : ℝ) * nedicBeta N η B ^ k := by
    calc (N : ℝ) * (nedicTheta N η * nedicBeta N η B ^ k * ∑ j : Fin N, ‖x 1 j‖)
        ≤ (N : ℝ) * (nedicTheta N η * nedicBeta N η B ^ k * totalStrategyBound X) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinit_le (mul_nonneg hθ_nn (pow_nonneg hβ_nn _)))
            hNpos.le
      _ = nedicTheta N η * totalStrategyBound X * (N : ℝ) * nedicBeta N η B ^ k := by ring
  have h2 : (N : ℝ) * (nedicTheta N η * ∑ s ∈ Finset.Icc 1 k,
        nedicBeta N η B ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖) ≤
      nedicTheta N η * (N : ℝ) * ∑ s ∈ Finset.Icc 1 k,
        nedicBeta N η B ^ (k - s) * α (s - 1) * ∑ j : Fin N,
          ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
            lam (s - 1) * ‖gradNoise f x vHat qSample (s - 2) j‖ +
            (1 + lam (s - 1)) * ‖gradNoise f x vHat qSample (s - 1) j‖) := by
    have hsum : ∑ s ∈ Finset.Icc 1 k,
          nedicBeta N η B ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖ ≤
        ∑ s ∈ Finset.Icc 1 k,
          nedicBeta N η B ^ (k - s) * α (s - 1) * ∑ j : Fin N,
            ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
              lam (s - 1) * ‖gradNoise f x vHat qSample (s - 2) j‖ +
              (1 + lam (s - 1)) * ‖gradNoise f x vHat qSample (s - 1) j‖) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ_nn _)
      exact (Finset.sum_le_sum fun j _ ↦ hstep_norm s hs j).trans_eq
        (Finset.mul_sum _ _ _).symm
    calc (N : ℝ) * (nedicTheta N η * ∑ s ∈ Finset.Icc 1 k,
          nedicBeta N η B ^ (k - s) * ∑ j : Fin N, ‖x s j - x (s - 1) j‖)
        ≤ (N : ℝ) * (nedicTheta N η * ∑ s ∈ Finset.Icc 1 k,
          nedicBeta N η B ^ (k - s) * α (s - 1) * ∑ j : Fin N,
            ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
              lam (s - 1) * ‖gradNoise f x vHat qSample (s - 2) j‖ +
              (1 + lam (s - 1)) * ‖gradNoise f x vHat qSample (s - 1) j‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hθ_nn) hNpos.le
      _ = nedicTheta N η * (N : ℝ) * ∑ s ∈ Finset.Icc 1 k,
          nedicBeta N η B ^ (k - s) * α (s - 1) * ∑ j : Fin N,
            ((1 + 2 * lam (s - 1)) * gradBound X f η B Lf j +
              lam (s - 1) * ‖gradNoise f x vHat qSample (s - 2) j‖ +
              (1 + lam (s - 1)) * ‖gradNoise f x vHat qSample (s - 1) j‖) := by ring
  nlinarith

end Proposition2

end Papers.arxiv_2205_07003
