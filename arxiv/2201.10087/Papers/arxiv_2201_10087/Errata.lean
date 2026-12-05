module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Lin Li, Yan-Xia Chang, Chi Zhang,
   "Tree Representation, Growth Rate of Blockchain and Reward Allocation in Ethereum with
   Multiple Mining Pools", arXiv:2201.10087 (v1), https://arxiv.org/abs/2201.10087. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10087.TreeExamples
public import Papers.arxiv_2201_10087.RewardAllocation
public import Papers.arxiv_2201_10087.TwoStageRenewal
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Coupled Pool Reward Limits, Source Discrepancy Counterexamples, and Three-Pool Model

This module completes the formalization of Quan-Lin Li, Yan-Xia Chang, and Chi Zhang,
*"Tree Representation, Growth Rate of Blockchain and Reward Allocation in Ethereum with
Multiple Mining Pools"* (`arXiv:2201.10087v1`), under standard Lean axioms:

1. **Coupled two-stage pool reward specializations** (Sections 8–9): Specializations of the
   1-dependent SLLN and renewal-reward rate theorems to `MiningRound.poolTotalReward` and
   `cumulativePoolReward` for general, honest, and dishonest pools.
2. **Concrete counterexamples for the four compiled-source discrepancies**
   (`README.md#formalization-notes`): Every
   discrepancy is witnessed on genuine `m = 2` (`BranchTree 2`, `TerminatedRound 2`,
   `MiningRound 2`, `Measure`) carriers with verified `ReachableBranchTree` derivations:
   - Pegged dishonest count bound `ω_2 + 2 ≤ φ_i ≤ l_i` vs `ω_2 + 2 ≤ k_i + φ_i` when `k_i ≥ 1`
     (`LiC-Tree-2022-0130.tex`, Section 2 `(6-b)` and `(7-b)`, lines 439–442 and 468–470).
   - Missing `+ 1` on `l_1` in Section 3.1 Tree three (`LiC-Tree-2022-0130.tex`, line 571).
   - Unconditional `/ N` means in Section 7 Lemma 1 vs conditional winning-subsequence means in
     Section 7 Theorem 5 (`LiC-Tree-2022-0130.tex`, lines 1173–1195 vs 1231–1233).
   - Double-counting of `p_w` inside `p_w ( ... + q_{w,p} \overline{R}_{w,p} )` in the
     `where`-clause of Section 9 Theorem 7 (`LiC-Tree-2022-0130.tex`, lines 1716–1737).
3. **Continuous-time three-pool exponential renewal-reward model**: A countable product
   probability space combining rate-`1` exponential waiting times with a 3-atom innovation law,
   simultaneously establishing positive pool win/uncle/nephew probabilities, inhabited block
   categories, and explicit rational almost-sure and expected growth and reward rates.

## Main declarations

- `ae_tendsto_coupled_poolTotalReward_avg`, `ae_tendsto_coupled_cumulativePoolReward_div`,
  `tendsto_integral_coupled_cumulativePoolReward_div` (and `.honest` / `.dishonest` forms).
- `errata1Tree`, `errata1_literal_phi_bound_impossible`, `errata1Round`, `errata2MissedTree`,
  `errata2MissedTree_not_printed_condition`, `errata2SpuriousTree`,
  `errata2SpuriousTree_satisfies_printed_condition`.
- `roundHonestWin`, `roundDishonest0Win`, `roundDishonest1Win`, `threePoolInnovationMeasure`,
  `threePoolSampleSpace`, `threePoolMeasure`, `errata3_unconditional_raw_ne_expected_mainChainLen`,
  `errata3_unconditional_gated_ne_expected_mainChainLen`,
  `errata4_printed_honest_formula_condWinner_ne`, `errata4_printed_honest_formula_condEvent_ne`,
  `errata4_printed_dishonest_formula_condWinner_ne`,
  `errata4_printed_dishonest_formula_condEvent_ne`, `threePoolEthereum_joint_nonvacuity`.
-/

public section

namespace Papers.arxiv_2201_10087

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-! ### Part 1: Coupled two-stage pool reward limits (Sections 8 and 9) -/

section CoupledPoolRewards

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : ℕ → Ω → TerminatedRound m × MiningPool m}

/-- Almost-sure strong law of large numbers for the per-round total reward allocated to mining
pool `p` along the 1-dependent coupled two-stage round process. -/
theorem ae_tendsto_coupled_poolTotalReward_avg [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m) (hξ_meas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (p : MiningPool m)
    (hint1 : Integrable (fun ω ↦ (coupledMiningRound initU initN ξ 1 ω).poolTotalReward p) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ r ∈ Finset.range N,
        (coupledMiningRound initU initN ξ r ω).poolTotalReward p) / (N : ℝ))
      atTop (𝓝 (∫ ω, (coupledMiningRound initU initN ξ 1 ω).poolTotalReward p ∂P)) :=
  ae_tendsto_coupledMiningRound_avg (f := fun x ↦ x.poolTotalReward p) initU initN hξ_meas hindep
    hid hint1

/-- Almost-sure strong law of large numbers for the honest mining pool's per-round total reward
along the coupled two-stage round process. -/
theorem ae_tendsto_coupled_honest_poolTotalReward_avg [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m) (hξ_meas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hint1 :
      Integrable (fun ω ↦ (coupledMiningRound initU initN ξ 1 ω).poolTotalReward .honest) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ r ∈ Finset.range N,
        (coupledMiningRound initU initN ξ r ω).poolTotalReward .honest) / (N : ℝ))
      atTop (𝓝 (∫ ω, (coupledMiningRound initU initN ξ 1 ω).poolTotalReward .honest ∂P)) :=
  ae_tendsto_coupled_poolTotalReward_avg initU initN hξ_meas hindep hid .honest hint1

/-- Almost-sure strong law of large numbers for dishonest mining pool `ζ`'s per-round total reward
along the coupled two-stage round process. -/
theorem ae_tendsto_coupled_dishonest_poolTotalReward_avg [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m) (hξ_meas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (ζ : Fin m)
    (hint1 : Integrable
      (fun ω ↦ (coupledMiningRound initU initN ξ 1 ω).poolTotalReward (.dishonest ζ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ r ∈ Finset.range N,
        (coupledMiningRound initU initN ξ r ω).poolTotalReward (.dishonest ζ)) / (N : ℝ))
      atTop
      (𝓝 (∫ ω, (coupledMiningRound initU initN ξ 1 ω).poolTotalReward (.dishonest ζ) ∂P)) :=
  ae_tendsto_coupled_poolTotalReward_avg initU initN hξ_meas hindep hid (.dishonest ζ) hint1

/-- Almost-sure long-run cumulative reward rate per unit time for mining pool `p` under the
1-dependent coupled two-stage renewal-reward blockchain process. -/
theorem ae_tendsto_coupled_cumulativePoolReward_div [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m) (hξ_meas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) {T : ℕ → Ω → ℝ≥0}
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P) (p : MiningPool m)
    (hint1 : Integrable (fun ω ↦ (coupledMiningRound initU initN ξ 1 ω).poolTotalReward p) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
        cumulativePoolReward T (coupledMiningRound initU initN ξ) p t ω / (t : ℝ))
      atTop (𝓝 ((∫ ω, (coupledMiningRound initU initN ξ 1 ω).poolTotalReward p ∂P) /
        (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  simpa only [cumulativePoolReward_apply] using
    ae_tendsto_completedRenewalReward_coupledMiningRound_div (f := fun x ↦ x.poolTotalReward p)
      initU initN hξ_meas hindep hid hindepT hidT hzero hintT hint1

/-- Almost-sure long-run cumulative reward rate per unit time for the honest mining pool under the
coupled two-stage renewal-reward blockchain process. -/
theorem ae_tendsto_coupled_honest_cumulativePoolReward_div [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m) (hξ_meas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) {T : ℕ → Ω → ℝ≥0}
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P) (hint1 :
      Integrable (fun ω ↦ (coupledMiningRound initU initN ξ 1 ω).poolTotalReward .honest) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
        cumulativePoolReward T (coupledMiningRound initU initN ξ) .honest t ω / (t : ℝ))
      atTop (𝓝 ((∫ ω, (coupledMiningRound initU initN ξ 1 ω).poolTotalReward .honest ∂P) /
        (∫ ω, (T 0 ω : ℝ) ∂P))) :=
  ae_tendsto_coupled_cumulativePoolReward_div initU initN hξ_meas hindep hid hindepT hidT hzero
    hintT .honest hint1

/-- Almost-sure long-run cumulative reward rate per unit time for dishonest mining pool `ζ` under
the coupled two-stage renewal-reward blockchain process. -/
theorem ae_tendsto_coupled_dishonest_cumulativePoolReward_div [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m) (hξ_meas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) {T : ℕ → Ω → ℝ≥0}
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P) (ζ : Fin m) (hint1 : Integrable
      (fun ω ↦ (coupledMiningRound initU initN ξ 1 ω).poolTotalReward (.dishonest ζ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
        cumulativePoolReward T (coupledMiningRound initU initN ξ) (.dishonest ζ) t ω / (t : ℝ))
      atTop (𝓝 ((∫ ω, (coupledMiningRound initU initN ξ 1 ω).poolTotalReward (.dishonest ζ) ∂P) /
        (∫ ω, (T 0 ω : ℝ) ∂P))) :=
  ae_tendsto_coupled_cumulativePoolReward_div initU initN hξ_meas hindep hid hindepT hidT hzero
    hintT (.dishonest ζ) hint1

/-- Expected long-run cumulative reward rate per unit time for mining pool `p` under the coupled
two-stage renewal-reward blockchain process when the round-duration sequence `T` is independent of
the round-innovation sequence `ξ`. -/
theorem tendsto_integral_coupled_cumulativePoolReward_div [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m) (hξ_meas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) {T : ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ k, Measurable (T k)) (hindepT : iIndepFun T P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hTξ : IndepFun (fun ω k ↦ T k ω) (fun ω k ↦ ξ k ω) P) (p : MiningPool m)
    (hint0 : Integrable (fun ω ↦ (coupledMiningRound initU initN ξ 0 ω).poolTotalReward p) P)
    (hint1 : Integrable (fun ω ↦ (coupledMiningRound initU initN ξ 1 ω).poolTotalReward p) P) :
    Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, cumulativePoolReward T (coupledMiningRound initU initN ξ) p t ω ∂P) / (t : ℝ))
      atTop (𝓝 ((∫ ω, (coupledMiningRound initU initN ξ 1 ω).poolTotalReward p ∂P) /
        (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  simpa only [cumulativePoolReward_apply] using
    tendsto_integral_completedRenewalReward_coupledMiningRound_div
      (f := fun x ↦ x.poolTotalReward p) initU initN hξ_meas hindep hid hT_meas hindepT hidT
      hzero hintT hTξ (fun x ↦ x.poolTotalReward_nonneg p) hint0 hint1

/-- Expected long-run cumulative reward rate per unit time for the honest mining pool under the
coupled two-stage renewal-reward blockchain process. -/
theorem tendsto_integral_coupled_honest_cumulativePoolReward_div [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m) (hξ_meas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) {T : ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ k, Measurable (T k)) (hindepT : iIndepFun T P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hTξ : IndepFun (fun ω k ↦ T k ω) (fun ω k ↦ ξ k ω) P)
    (hint0 : Integrable (fun ω ↦ (coupledMiningRound initU initN ξ 0 ω).poolTotalReward .honest) P)
    (hint1 :
      Integrable (fun ω ↦ (coupledMiningRound initU initN ξ 1 ω).poolTotalReward .honest) P) :
    Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, cumulativePoolReward T (coupledMiningRound initU initN ξ) .honest t ω ∂P) / (t : ℝ))
      atTop (𝓝 ((∫ ω, (coupledMiningRound initU initN ξ 1 ω).poolTotalReward .honest ∂P) /
        (∫ ω, (T 0 ω : ℝ) ∂P))) :=
  tendsto_integral_coupled_cumulativePoolReward_div initU initN hξ_meas hindep hid hT_meas
    hindepT hidT hzero hintT hTξ .honest hint0 hint1

/-- Expected long-run cumulative reward rate per unit time for dishonest mining pool `ζ` under the
coupled two-stage renewal-reward blockchain process. -/
theorem tendsto_integral_coupled_dishonest_cumulativePoolReward_div [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m) (hξ_meas : ∀ k, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) {T : ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ k, Measurable (T k)) (hindepT : iIndepFun T P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hTξ : IndepFun (fun ω k ↦ T k ω) (fun ω k ↦ ξ k ω) P) (ζ : Fin m) (hint0 : Integrable
      (fun ω ↦ (coupledMiningRound initU initN ξ 0 ω).poolTotalReward (.dishonest ζ)) P)
    (hint1 : Integrable
      (fun ω ↦ (coupledMiningRound initU initN ξ 1 ω).poolTotalReward (.dishonest ζ)) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω,
        cumulativePoolReward T (coupledMiningRound initU initN ξ) (.dishonest ζ) t ω ∂P) / (t : ℝ))
      atTop (𝓝 ((∫ ω, (coupledMiningRound initU initN ξ 1 ω).poolTotalReward (.dishonest ζ) ∂P) /
        (∫ ω, (T 0 ω : ℝ) ∂P))) :=
  tendsto_integral_coupled_cumulativePoolReward_div initU initN hξ_meas hindep hid hT_meas
    hindepT hidT hzero hintT hTξ (.dishonest ζ) hint0 hint1

end CoupledPoolRewards

/-! ### Internal reachability and tree-length helpers for three-pool (`m = 2`) trees -/

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hlt⟩; simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega

private lemma univ_fin_two : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact fin_two_cases i

private lemma univ_miningPool_two :
    (Finset.univ : Finset (MiningPool 2)) = {.honest, .dishonest 0, .dishonest 1} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases p with
  | honest => exact Or.inl rfl
  | dishonest i => rcases fin_two_cases i with rfl | rfl <;> simp

private lemma maxDishonest_two (T : BranchTree 2) :
    T.maxDishonestSubchainLen =
      max (T.forkPos 0 + T.dishonestLen 0) (T.forkPos 1 + T.dishonestLen 1) := by
  rw [T.maxDishonestSubchainLen_def, univ_fin_two, Finset.sup_insert, Finset.sup_singleton]

private def mkTree2 (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) : BranchTree 2 where
  honestLen := v
  forkPos i := if i = 0 then k0 else k1
  dishonestLen i := if i = 0 then l0 else l1
  forkPos_le i := by by_cases hi : i = 0 <;> simp [hi, hk0, hk1]
  forkPos_eq_zero_of_dishonestLen_eq_zero i h := by
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] at h ⊢
    · exact hz0 h
    · exact hz1 h

@[simp] private lemma mkTree2_honestLen (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) :
    (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1).honestLen = v := rfl
@[simp] private lemma mkTree2_forkPos (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) (i : Fin 2) :
    (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1).forkPos i = if i = 0 then k0 else k1 := rfl
@[simp] private lemma mkTree2_dishonestLen (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) (i : Fin 2) :
    (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1).dishonestLen i = if i = 0 then l0 else l1 := rfl

private lemma reachable_mkTree2_empty :
    ReachableBranchTree
      (mkTree2 0 0 0 0 0 (le_refl 0) (le_refl 0) (fun _ ↦ rfl) (fun _ ↦ rfl)) := by
  have heq : mkTree2 0 0 0 0 0 (le_refl 0) (le_refl 0) (fun _ ↦ rfl) (fun _ ↦ rfl) =
      BranchTree.empty 2 := by ext <;> simp [mkTree2]
  rw [heq]; exact ReachableBranchTree.empty 2

private lemma reachable_mkTree2_mineHonest {v k0 l0 k1 l1 : ℕ} {hk0 : k0 ≤ v} {hk1 : k1 ≤ v}
    {hz0 : l0 = 0 → k0 = 0} {hz1 : l1 = 0 → k1 = 0}
    (hT : ReachableBranchTree (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1))
    (hnot : max (k0 + l0) (k1 + l1) + 2 ≠ v) :
    ReachableBranchTree (mkTree2 (v + 1) k0 l0 k1 l1
      (Nat.le_succ_of_le hk0) (Nat.le_succ_of_le hk1) hz0 hz1) := by
  refine ReachableBranchTree.step .mineHonest hT (stepBranchTree_eq_some_iff.2 ⟨?_, rfl, rfl, rfl⟩)
  rw [honestTerminates_iff, maxDishonest_two]; simpa using hnot

private lemma reachable_mkTree2_mineHonest_add {v n k0 l0 k1 l1 : ℕ} {hk0 : k0 ≤ v} {hk1 : k1 ≤ v}
    {hz0 : l0 = 0 → k0 = 0} {hz1 : l1 = 0 → k1 = 0}
    (hT : ReachableBranchTree (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1))
    (hnot : ∀ j < n, max (k0 + l0) (k1 + l1) + 2 ≠ v + j) :
    ReachableBranchTree (mkTree2 (v + n) k0 l0 k1 l1
      (Nat.le_add_right_of_le hk0) (Nat.le_add_right_of_le hk1) hz0 hz1) := by
  induction n generalizing v with
  | zero => exact hT
  | succ n ih =>
    have h1 := reachable_mkTree2_mineHonest hT (hnot 0 (Nat.zero_lt_succ n))
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using ih h1 fun j hj ↦ by
      rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hnot (j + 1) (Nat.succ_lt_succ hj)

private lemma reachable_mkTree2_forkZero {v k1 l1 : ℕ} {hk1 : k1 ≤ v} {hz1 : l1 = 0 → k1 = 0}
    (k : ℕ) (hk : k ≤ v)
    (hT : ReachableBranchTree (mkTree2 v 0 0 k1 l1 (Nat.zero_le v) hk1 (fun _ ↦ rfl) hz1))
    (hnot : k1 + l1 + 2 ≠ v) :
    ReachableBranchTree (mkTree2 v k 1 k1 l1 hk hk1 (by intro h; cases h) hz1) := by
  refine ReachableBranchTree.step (.mineDishonest 0 k) hT (stepBranchTree_eq_some_iff.2 ⟨?_, ?_⟩)
  · rw [honestTerminates_iff, maxDishonest_two]; simp; omega
  · refine Or.inl ⟨by simp, hk, rfl, ?_, ?_⟩ <;>
      (funext j; rcases fin_two_cases j with rfl | rfl <;> simp [mkTree2])

private lemma reachable_mkTree2_extZero {v k0 l0 k1 l1 : ℕ} {hk0 : k0 ≤ v} {hk1 : k1 ≤ v}
    {hz0 : l0 = 0 → k0 = 0} {hz1 : l1 = 0 → k1 = 0} (hl0 : l0 ≠ 0)
    (hT : ReachableBranchTree (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1))
    (hnot : max (k0 + l0) (k1 + l1) + 2 ≠ v) :
    ReachableBranchTree (mkTree2 v k0 (l0 + 1) k1 l1 hk0 hk1 (by intro h; omega) hz1) := by
  refine ReachableBranchTree.step (.mineDishonest 0 k0) hT (stepBranchTree_eq_some_iff.2 ⟨?_, ?_⟩)
  · rw [honestTerminates_iff, maxDishonest_two]; simpa using hnot
  · refine Or.inr ⟨by simpa using hl0, by simp, rfl, rfl, ?_⟩
    funext j; rcases fin_two_cases j with rfl | rfl <;> simp [mkTree2]

private lemma reachable_mkTree2_forkOne {v k0 l0 : ℕ} {hk0 : k0 ≤ v} {hz0 : l0 = 0 → k0 = 0}
    (k : ℕ) (hk : k ≤ v)
    (hT : ReachableBranchTree (mkTree2 v k0 l0 0 0 hk0 (Nat.zero_le v) hz0 (fun _ ↦ rfl)))
    (hnot : k0 + l0 + 2 ≠ v) :
    ReachableBranchTree (mkTree2 v k0 l0 k 1 hk0 hk hz0 (by intro h; cases h)) := by
  refine ReachableBranchTree.step (.mineDishonest 1 k) hT (stepBranchTree_eq_some_iff.2 ⟨?_, ?_⟩)
  · rw [honestTerminates_iff, maxDishonest_two]; simp; omega
  · refine Or.inl ⟨by simp, hk, rfl, ?_, ?_⟩ <;>
      (funext j; rcases fin_two_cases j with rfl | rfl <;> simp [mkTree2])

private lemma reachable_mkTree2_extOne {v k0 l0 k1 l1 : ℕ} {hk0 : k0 ≤ v} {hk1 : k1 ≤ v}
    {hz0 : l0 = 0 → k0 = 0} {hz1 : l1 = 0 → k1 = 0} (hl1 : l1 ≠ 0)
    (hT : ReachableBranchTree (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1))
    (hnot : max (k0 + l0) (k1 + l1) + 2 ≠ v) :
    ReachableBranchTree (mkTree2 v k0 l0 k1 (l1 + 1) hk0 hk1 hz0 (by intro h; omega)) := by
  refine ReachableBranchTree.step (.mineDishonest 1 k1) hT (stepBranchTree_eq_some_iff.2 ⟨?_, ?_⟩)
  · rw [honestTerminates_iff, maxDishonest_two]; simpa using hnot
  · refine Or.inr ⟨by simpa using hl1, by simp, rfl, rfl, ?_⟩
    funext j; rcases fin_two_cases j with rfl | rfl <;> simp [mkTree2]

private lemma longestLen_two_eq (T : BranchTree 2) :
    T.longestLen =
      max T.honestLen (max (T.forkPos 0 + T.dishonestLen 0) (T.forkPos 1 + T.dishonestLen 1)) := by
  rw [T.longestLen_eq_sup, univ_miningPool_two]; simp

private lemma secondLongestLen_two_of_honest (T : BranchTree 2)
    (h : T.honestLen = T.longestLen) :
    T.secondLongestLen =
      max (T.forkPos 0 + T.dishonestLen 0) (T.forkPos 1 + T.dishonestLen 1) := by
  rw [← T.subchainLen_honest] at h
  rw [T.secondLongestLen_eq_sup_erase h, T.sup_erase_honest_eq_maxDishonestSubchainLen,
    maxDishonest_two]

private lemma secondLongestLen_two_of_dishonest_zero (T : BranchTree 2)
    (h : T.forkPos 0 + T.dishonestLen 0 = T.longestLen) :
    T.secondLongestLen = max T.honestLen (T.forkPos 1 + T.dishonestLen 1) := by
  rw [← T.subchainLen_dishonest 0] at h; rw [T.secondLongestLen_eq_sup_erase h]
  have herase : (Finset.univ : Finset (MiningPool 2)).erase (.dishonest 0) =
      {.honest, .dishonest 1} := by
    ext p; rw [univ_miningPool_two]
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩; exacts [Or.inl rfl, absurd rfl hne, Or.inr rfl]
    · rintro (rfl | rfl)
      · refine ⟨?_, Or.inl rfl⟩; intro hp; cases hp
      · exact ⟨fun hp ↦ by injection hp with hp; exact absurd hp (by decide), Or.inr (Or.inr rfl)⟩
  rw [herase]; simp

private lemma secondLongestLen_two_of_dishonest_one (T : BranchTree 2)
    (h : T.forkPos 1 + T.dishonestLen 1 = T.longestLen) :
    T.secondLongestLen = max T.honestLen (T.forkPos 0 + T.dishonestLen 0) := by
  rw [← T.subchainLen_dishonest 1] at h; rw [T.secondLongestLen_eq_sup_erase h]
  have herase : (Finset.univ : Finset (MiningPool 2)).erase (.dishonest 1) =
      {.honest, .dishonest 0} := by
    ext p; rw [univ_miningPool_two]
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl, absurd rfl hne]
    · rintro (rfl | rfl)
      · refine ⟨?_, Or.inl rfl⟩; intro hp; cases hp
      · exact ⟨fun hp ↦ by injection hp with hp; exact absurd hp (by decide), Or.inr (Or.inl rfl)⟩
  rw [herase]; simp

/-! ### Part 2.1: Discrepancy 1 — Pegged dishonest count `φ_i` bound when `k_i ≥ 1`
(`LiC-Tree-2022-0130.tex`, Section 2 `(6-b)` and `(7-b)`, lines 439–442 and 468–470) -/

/-- Reachable three-pool round tree where dishonest pool `0` forks after the first honest block
(`honestLen = 1`, `forkPos 0 = 1`, `dishonestLen 0 = 2`, `forkPos 1 = 0`, `dishonestLen 1 = 0`)
and achieves a two-block lead with `longestLen = 3` and `secondLongestLen = 1`. -/
def errata1Tree : BranchTree 2 :=
  mkTree2 1 1 2 0 0 (le_refl 1) (Nat.zero_le 1) (by intro h; cases h) (fun _ ↦ rfl)

private lemma errata1Tree_eq : errata1Tree =
    mkTree2 1 1 2 0 0 (le_refl 1) (Nat.zero_le 1) (by intro h; cases h) (fun _ ↦ rfl) := rfl

/-- `errata1Tree` is reachable from the empty round tree in three valid block-mining steps. -/
theorem reachable_errata1Tree : ReachableBranchTree errata1Tree :=
  reachable_mkTree2_extZero (by omega)
    (reachable_mkTree2_forkZero 1 (le_refl 1)
      (reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)) (by omega)) (by omega)

/-- Dishonest mining pool `0` satisfies the two-block leading termination criterion on
`errata1Tree`. -/
theorem dishonestCanTerminate_errata1Tree : DishonestCanTerminate errata1Tree 0 := by
  rw [dishonestCanTerminate_iff, errata1Tree_eq]; refine ⟨by simp, fun j hj ↦ ?_⟩
  rcases fin_two_cases j with rfl | rfl; exacts [absurd rfl hj, by simp]

/-- The longest generalized sub-chain length on `errata1Tree` is `3`. -/
theorem longestLen_errata1Tree : errata1Tree.longestLen = 3 := by
  rw [longestLen_two_eq, errata1Tree_eq]; simp

/-- The second-longest generalized sub-chain length on `errata1Tree` is `1`. -/
theorem secondLongestLen_errata1Tree : errata1Tree.secondLongestLen = 1 := by
  rw [secondLongestLen_two_of_dishonest_zero errata1Tree
      (by rw [longestLen_errata1Tree, errata1Tree_eq]; simp),
    errata1Tree_eq]; simp

/-- On `errata1Tree`, no natural number `φ` can simultaneously satisfy `φ ≤ dishonestLen 0` (`= 2`)
and `secondLongestLen + 2 ≤ φ` (`3 ≤ φ`), whereas pegging `φ = 2` dishonest blocks after `forkPos 0
= 1` yields a main chain of length `forkPos 0 + 2 = 3 ≥ secondLongestLen + 2`. -/
theorem errata1_literal_phi_bound_impossible :
    ¬ ∃ φ : ℕ, φ ≤ errata1Tree.dishonestLen 0 ∧ errata1Tree.secondLongestLen + 2 ≤ φ := by
  rw [secondLongestLen_errata1Tree, errata1Tree_eq]
  simp only [mkTree2_dishonestLen, ↓reduceIte, Nat.reduceAdd]
  rintro ⟨φ, hle, hge⟩; omega

/-- Valid terminated round on `errata1Tree` won by dishonest pool `0` with `peggedDishonest = 2`,
satisfying `secondLongestLen + 2 ≤ forkPos 0 + 2` and `2 ≤ dishonestLen 0`. -/
def errata1Round : TerminatedRound 2 :=
  TerminatedRound.ofDishonest errata1Tree 0 2 dishonestCanTerminate_errata1Tree
    (by rw [secondLongestLen_errata1Tree, errata1Tree_eq]; simp) (by rw [errata1Tree_eq]; simp)

/-- `errata1Round` pegs `1 + 2 = 3` regular blocks onto the main chain. -/
theorem errata1Round_mainChainLen : errata1Round.mainChainLen = 3 := by
  simp [errata1Round, errata1Tree_eq]

/-! ### Part 2.2: Discrepancy 2 — Symmetric `+ 1` omission in Section 3.1 Tree three
(`LiC-Tree-2022-0130.tex`, line 571) -/

/-- Reachable three-pool round tree (`honestLen = 5`, `forkPos 0 = 1`, `dishonestLen 0 = 1`,
`forkPos 1 = 1`, `dishonestLen 1 = 2`) where the honest pool terminates the round with a two-block
lead (`max (1 + 1) (1 + 2) + 2 = 5`), yet `2 ≤ dishonestLen 0` fails. -/
def errata2MissedTree : BranchTree 2 :=
  mkTree2 5 1 1 1 2 (by omega) (by omega) (by intro h; cases h) (by intro h; cases h)

private lemma errata2MissedTree_eq : errata2MissedTree =
    mkTree2 5 1 1 1 2 (by omega) (by omega) (by intro h; cases h) (by intro h; cases h) := rfl

/-- `errata2MissedTree` is reachable from the empty round tree under valid single-block steps. -/
theorem reachable_errata2MissedTree : ReachableBranchTree errata2MissedTree := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 1 (le_refl 1) h1 (by omega)
  have h3 := reachable_mkTree2_forkOne 1 (le_refl 1) h2 (by omega)
  exact reachable_mkTree2_mineHonest_add (n := 4)
    (reachable_mkTree2_extOne (by omega) h3 (by omega)) (fun j hj ↦ by simp; omega)

/-- The honest mining pool satisfies `HonestTerminates` on `errata2MissedTree`. -/
theorem honestTerminates_errata2MissedTree : HonestTerminates errata2MissedTree := by
  rw [honestTerminates_iff, maxDishonest_two, errata2MissedTree_eq]; simp

/-- `errata2MissedTree` fails the asymmetric disjunction lacking `+ 1` on `dishonestLen 0` in the
second clause. -/
theorem errata2MissedTree_not_printed_condition :
    ¬ ((errata2MissedTree.dishonestLen 0 + 1 = errata2MissedTree.honestLen - 2 ∧
          2 ≤ errata2MissedTree.dishonestLen 1 + 1 ∧
          errata2MissedTree.dishonestLen 1 + 1 ≤ errata2MissedTree.honestLen - 2) ∨
        (errata2MissedTree.dishonestLen 1 + 1 = errata2MissedTree.honestLen - 2 ∧
          2 ≤ errata2MissedTree.dishonestLen 0 ∧
          errata2MissedTree.dishonestLen 0 ≤ errata2MissedTree.honestLen - 2)) := by
  rw [errata2MissedTree_eq]; simp

/-- Reachable three-pool round tree (`honestLen = 5`, `forkPos 0 = 1`, `dishonestLen 0 = 3`,
`forkPos 1 = 1`, `dishonestLen 1 = 2`) where the honest sub-chain leads `L_1` by only one block
(`5 - (1 + 3) = 1`), so the round cannot terminate yet despite `dishonestLen 0 ≤ 5 - 2`. -/
def errata2SpuriousTree : BranchTree 2 :=
  mkTree2 5 1 3 1 2 (by omega) (by omega) (by intro h; cases h) (by intro h; cases h)

private lemma errata2SpuriousTree_eq : errata2SpuriousTree =
    mkTree2 5 1 3 1 2 (by omega) (by omega) (by intro h; cases h) (by intro h; cases h) := rfl

/-- `errata2SpuriousTree` is reachable from the empty round tree under valid single-block steps. -/
theorem reachable_errata2SpuriousTree : ReachableBranchTree errata2SpuriousTree := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 1 (le_refl 1) h1 (by omega)
  have h3 := reachable_mkTree2_forkOne 1 (le_refl 1) h2 (by omega)
  have h4 := reachable_mkTree2_extOne (by omega) h3 (by omega)
  have h5 := reachable_mkTree2_extZero (by omega) h4 (by omega)
  exact reachable_mkTree2_mineHonest_add (n := 4)
    (reachable_mkTree2_extZero (by omega) h5 (by omega)) (fun j hj ↦ by simp; omega)

/-- `errata2SpuriousTree` satisfies the unshifted bound `dishonestLen 1 + 1 = honestLen - 2 ∧
2 ≤ dishonestLen 0 ∧ dishonestLen 0 ≤ honestLen - 2`. -/
theorem errata2SpuriousTree_satisfies_printed_condition :
    errata2SpuriousTree.dishonestLen 1 + 1 = errata2SpuriousTree.honestLen - 2 ∧
      2 ≤ errata2SpuriousTree.dishonestLen 0 ∧
      errata2SpuriousTree.dishonestLen 0 ≤ errata2SpuriousTree.honestLen - 2 := by
  rw [errata2SpuriousTree_eq]; simp

/-- Despite satisfying the unshifted inequality, `errata2SpuriousTree` does not satisfy
`HonestTerminates`. -/
theorem not_honestTerminates_errata2SpuriousTree : ¬ HonestTerminates errata2SpuriousTree := by
  rw [honestTerminates_iff, maxDishonest_two, errata2SpuriousTree_eq]; simp

/-- On `errata2SpuriousTree`, `longestLen = 5` and `secondLongestLen = 4`, so `CannotTerminate`
holds (`longestLen ≤ secondLongestLen + 1`). -/
theorem cannotTerminate_errata2SpuriousTree : CannotTerminate errata2SpuriousTree := by
  rw [cannotTerminate_def]
  have hlong : errata2SpuriousTree.longestLen = 5 := by
    rw [longestLen_two_eq, errata2SpuriousTree_eq]; simp
  have hsec : errata2SpuriousTree.secondLongestLen = 4 := by
    rw [secondLongestLen_two_of_honest errata2SpuriousTree
        (by rw [hlong, errata2SpuriousTree_eq]; simp),
      errata2SpuriousTree_eq]; simp
  omega

/-! ### Reachable three-pool (`m = 2`) terminated rounds and block-category inhabitation -/

/-- Reachable three-pool round tree won by `.honest` (`honestLen = 4`, `forkPos 0 = 0`,
`dishonestLen 0 = 2`, `forkPos 1 = 1`, `dishonestLen 1 = 1`), exhibiting two uncle blocks
(`D_{0, 1}^{(0)}` and `D_{1, 1}^{(1)}`) and one stale orphan block (`D_{0, 2}^{(0)}`). -/
def treeHonestWin : BranchTree 2 :=
  mkTree2 4 0 2 1 1 (Nat.zero_le 4) (by omega) (by intro h; cases h) (by intro h; cases h)

private lemma treeHonestWin_eq : treeHonestWin =
    mkTree2 4 0 2 1 1 (Nat.zero_le 4) (by omega) (by intro h; cases h) (by intro h; cases h) := rfl

/-- `treeHonestWin` is reachable from the empty round tree. -/
theorem reachable_treeHonestWin : ReachableBranchTree treeHonestWin := by
  have h1 := reachable_mkTree2_forkZero 0 (le_refl 0) reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_extZero (by omega) h1 (by omega)
  have h3 := reachable_mkTree2_mineHonest h2 (by omega)
  exact reachable_mkTree2_mineHonest_add (n := 3)
    (reachable_mkTree2_forkOne 1 (le_refl 1) h3 (by omega)) (fun j hj ↦ by simp; omega)

/-- The honest mining pool terminates the round on `treeHonestWin`. -/
theorem honestTerminates_treeHonestWin : HonestTerminates treeHonestWin := by
  rw [honestTerminates_iff, maxDishonest_two, treeHonestWin_eq]; simp

/-- Terminated three-pool round won by `.honest` on `treeHonestWin`. -/
def roundHonestWin : TerminatedRound 2 :=
  TerminatedRound.ofHonest treeHonestWin honestTerminates_treeHonestWin

/-- Reachable three-pool round tree won by `.dishonest 0` (`honestLen = 2`, `forkPos 0 = 1`,
`dishonestLen 0 = 4`, `forkPos 1 = 0`, `dishonestLen 1 = 0`). -/
def treeDishonest0Win : BranchTree 2 :=
  mkTree2 2 1 4 0 0 (by omega) (Nat.zero_le 2) (by intro h; cases h) (fun _ ↦ rfl)

private lemma treeDishonest0Win_eq : treeDishonest0Win =
    mkTree2 2 1 4 0 0 (by omega) (Nat.zero_le 2) (by intro h; cases h) (fun _ ↦ rfl) := rfl

/-- `treeDishonest0Win` is reachable from the empty round tree. -/
theorem reachable_treeDishonest0Win : ReachableBranchTree treeDishonest0Win := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 1 (le_refl 1) h1 (by omega)
  have h3 := reachable_mkTree2_extZero (by omega) h2 (by omega)
  have h4 := reachable_mkTree2_extZero (by omega) h3 (by omega)
  exact reachable_mkTree2_mineHonest (reachable_mkTree2_extZero (by omega) h4 (by omega)) (by omega)

/-- Dishonest pool `0` satisfies `DishonestCanTerminate` on `treeDishonest0Win`. -/
theorem dishonestCanTerminate_treeDishonest0Win : DishonestCanTerminate treeDishonest0Win 0 := by
  rw [dishonestCanTerminate_iff, treeDishonest0Win_eq]; refine ⟨by simp, fun j hj ↦ ?_⟩
  rcases fin_two_cases j with rfl | rfl; exacts [absurd rfl hj, by simp]

private lemma secondLongestLen_treeDishonest0Win : treeDishonest0Win.secondLongestLen = 2 := by
  have hlong : treeDishonest0Win.longestLen = 5 := by
    rw [longestLen_two_eq, treeDishonest0Win_eq]; simp
  rw [secondLongestLen_two_of_dishonest_zero treeDishonest0Win
      (by rw [hlong, treeDishonest0Win_eq]; simp),
    treeDishonest0Win_eq]; simp

/-- Terminated three-pool round won by `.dishonest 0` on `treeDishonest0Win` with `peggedDishonest
= 3 < 4 = dishonestLen 0`, reserving block `D_{1, 4}^{(0)}` for the next round while `.honest`
contributes uncle block `H_2`. -/
def roundDishonest0Win : TerminatedRound 2 :=
  TerminatedRound.ofDishonest treeDishonest0Win 0 3 dishonestCanTerminate_treeDishonest0Win
    (by rw [secondLongestLen_treeDishonest0Win, treeDishonest0Win_eq]; simp)
    (by rw [treeDishonest0Win_eq]; simp)

/-- Reachable three-pool round tree won by `.dishonest 1` (`honestLen = 1`, `forkPos 0 = 0`,
`dishonestLen 0 = 1`, `forkPos 1 = 1`, `dishonestLen 1 = 3`), where `.dishonest 0` contributes
uncle block `D_{0, 1}^{(0)}`. -/
def treeDishonest1Win : BranchTree 2 :=
  mkTree2 1 0 1 1 3 (Nat.zero_le 1) (le_refl 1) (by intro h; cases h) (by intro h; cases h)

private lemma treeDishonest1Win_eq : treeDishonest1Win =
    mkTree2 1 0 1 1 3 (Nat.zero_le 1) (le_refl 1) (by intro h; cases h) (by intro h; cases h) := rfl

/-- `treeDishonest1Win` is reachable from the empty round tree. -/
theorem reachable_treeDishonest1Win : ReachableBranchTree treeDishonest1Win := by
  have h1 := reachable_mkTree2_forkZero 0 (le_refl 0) reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_mineHonest h1 (by omega)
  have h3 := reachable_mkTree2_forkOne 1 (le_refl 1) h2 (by omega)
  exact reachable_mkTree2_extOne (by omega) (reachable_mkTree2_extOne (by omega) h3 (by omega))
    (by omega)

/-- Dishonest pool `1` satisfies `DishonestCanTerminate` on `treeDishonest1Win`. -/
theorem dishonestCanTerminate_treeDishonest1Win : DishonestCanTerminate treeDishonest1Win 1 := by
  rw [dishonestCanTerminate_iff, treeDishonest1Win_eq]; refine ⟨by simp, fun j hj ↦ ?_⟩
  rcases fin_two_cases j with rfl | rfl; exacts [by simp, absurd rfl hj]

private lemma secondLongestLen_treeDishonest1Win : treeDishonest1Win.secondLongestLen = 1 := by
  have hlong : treeDishonest1Win.longestLen = 4 := by
    rw [longestLen_two_eq, treeDishonest1Win_eq]; simp
  rw [secondLongestLen_two_of_dishonest_one treeDishonest1Win
      (by rw [hlong, treeDishonest1Win_eq]; simp),
    treeDishonest1Win_eq]; simp

/-- Terminated three-pool round won by `.dishonest 1` on `treeDishonest1Win` with `peggedDishonest
= 3`. -/
def roundDishonest1Win : TerminatedRound 2 :=
  TerminatedRound.ofDishonest treeDishonest1Win 1 3 dishonestCanTerminate_treeDishonest1Win
    (by rw [secondLongestLen_treeDishonest1Win, treeDishonest1Win_eq]; simp)
    (by rw [treeDishonest1Win_eq]; simp)

/-! ### Private `@[simp]` evaluation rules for the three reference rounds -/

@[simp] private lemma roundHonestWin_winner : roundHonestWin.winner = .honest := by
  rw [roundHonestWin, TerminatedRound.ofHonest_winner]
@[simp] private lemma roundDishonest0Win_winner : roundDishonest0Win.winner = .dishonest 0 := by
  rw [roundDishonest0Win, TerminatedRound.ofDishonest_winner]
@[simp] private lemma roundDishonest1Win_winner : roundDishonest1Win.winner = .dishonest 1 := by
  rw [roundDishonest1Win, TerminatedRound.ofDishonest_winner]
@[simp] private lemma roundHonestWin_tree_eq : roundHonestWin.tree = treeHonestWin := by
  rw [roundHonestWin, TerminatedRound.ofHonest_tree]
@[simp] private lemma roundDishonest0Win_tree_eq : roundDishonest0Win.tree = treeDishonest0Win := by
  rw [roundDishonest0Win, TerminatedRound.ofDishonest_tree]
@[simp] private lemma roundDishonest1Win_tree_eq : roundDishonest1Win.tree = treeDishonest1Win := by
  rw [roundDishonest1Win, TerminatedRound.ofDishonest_tree]
@[simp] private lemma treeHonestWin_hl : treeHonestWin.honestLen = 4 := rfl
@[simp] private lemma treeDishonest0Win_hl : treeDishonest0Win.honestLen = 2 := rfl
@[simp] private lemma treeDishonest1Win_hl : treeDishonest1Win.honestLen = 1 := rfl
@[simp] private lemma treeHonestWin_fp (i : Fin 2) :
    treeHonestWin.forkPos i = if i = 0 then 0 else 1 := rfl
@[simp] private lemma treeDishonest0Win_fp (i : Fin 2) :
    treeDishonest0Win.forkPos i = if i = 0 then 1 else 0 := rfl
@[simp] private lemma treeDishonest1Win_fp (i : Fin 2) :
    treeDishonest1Win.forkPos i = if i = 0 then 0 else 1 := rfl
@[simp] private lemma treeHonestWin_dl (i : Fin 2) :
    treeHonestWin.dishonestLen i = if i = 0 then 2 else 1 := rfl
@[simp] private lemma treeDishonest0Win_dl (i : Fin 2) :
    treeDishonest0Win.dishonestLen i = if i = 0 then 4 else 0 := rfl
@[simp] private lemma treeDishonest1Win_dl (i : Fin 2) :
    treeDishonest1Win.dishonestLen i = if i = 0 then 1 else 3 := rfl
@[simp] private lemma roundHonestWin_pegged : roundHonestWin.peggedDishonest = 0 := by
  rw [roundHonestWin, TerminatedRound.ofHonest_peggedDishonest]
@[simp] private lemma roundDishonest0Win_pegged : roundDishonest0Win.peggedDishonest = 3 := by
  rw [roundDishonest0Win, TerminatedRound.ofDishonest_peggedDishonest]
@[simp] private lemma roundDishonest1Win_pegged : roundDishonest1Win.peggedDishonest = 3 := by
  rw [roundDishonest1Win, TerminatedRound.ofDishonest_peggedDishonest]
private lemma roundHonestWin_mainChainLen : roundHonestWin.mainChainLen = 4 := by simp
private lemma roundDishonest0Win_mainChainLen : roundDishonest0Win.mainChainLen = 4 := by simp
private lemma roundDishonest1Win_mainChainLen : roundDishonest1Win.mainChainLen = 4 := by simp
private lemma roundHonestWin_ub_honest : roundHonestWin.poolUncleBlock .honest = none := by
  simp
private lemma roundHonestWin_ub_0 :
    roundHonestWin.poolUncleBlock (.dishonest 0) = some (.dishonest 0 0 1) := by simp
private lemma roundHonestWin_ub_1 :
    roundHonestWin.poolUncleBlock (.dishonest 1) = some (.dishonest 1 1 1) := by simp
private lemma roundDishonest0Win_ub_honest :
    roundDishonest0Win.poolUncleBlock .honest = some (.honest 2) := by simp
private lemma roundDishonest0Win_ub_dis (i : Fin 2) :
    roundDishonest0Win.poolUncleBlock (.dishonest i) = none := by
  rcases fin_two_cases i with rfl | rfl <;> simp
private lemma roundDishonest1Win_ub_honest :
    roundDishonest1Win.poolUncleBlock .honest = none := by simp
private lemma roundDishonest1Win_ub_0 :
    roundDishonest1Win.poolUncleBlock (.dishonest 0) = some (.dishonest 0 0 1) := by simp
private lemma roundDishonest1Win_ub_1 :
    roundDishonest1Win.poolUncleBlock (.dishonest 1) = none := by simp

private lemma uncleCount_eq_card_filter (r : TerminatedRound 2) (S : Finset (MiningPool 2))
    (hS : ∀ p, p ∈ S ↔ (r.poolUncleBlock p).isSome) : r.uncleCount = S.card := by
  rw [r.card_uncleBlocks_eq_filter_isSome]; congr 1
  ext p; simp [Finset.mem_filter, hS p]

@[simp] private lemma roundHonestWin_uncleCount : roundHonestWin.uncleCount = 2 := by
  rw [uncleCount_eq_card_filter _ {.dishonest 0, .dishonest 1} (fun p ↦ by
      rcases p with _ | i <;> [simp; (rcases fin_two_cases i with rfl | rfl <;> simp)]),
    Finset.card_pair (by simp)]
@[simp] private lemma roundDishonest0Win_uncleCount : roundDishonest0Win.uncleCount = 1 := by
  rw [uncleCount_eq_card_filter _ {.honest} (fun p ↦ by
      rcases p with _ | i <;> [simp; (rcases fin_two_cases i with rfl | rfl <;> simp)]),
    Finset.card_singleton]
@[simp] private lemma roundDishonest1Win_uncleCount : roundDishonest1Win.uncleCount = 1 := by
  rw [uncleCount_eq_card_filter _ {.dishonest 0} (fun p ↦ by
      rcases p with _ | i <;> [simp; (rcases fin_two_cases i with rfl | rfl <;> simp)]),
    Finset.card_singleton]
private lemma effectiveNephewMiner_roundHonestWin (p : MiningPool 2) :
    effectiveNephewMiner roundHonestWin p = p := by simp
private lemma effectiveNephewMiner_roundDishonest0Win (p : MiningPool 2) :
    effectiveNephewMiner roundDishonest0Win p = .dishonest 0 := by simp
private lemma effectiveNephewMiner_roundDishonest1Win (p : MiningPool 2) :
    effectiveNephewMiner roundDishonest1Win p = p := by simp

private lemma poolUncleReward_of_some {r : TerminatedRound 2} {p : MiningPool 2} {b : TreeBlock 2}
    (hb : r.poolUncleBlock p = some b) :
    r.poolUncleReward p = uncleDistanceReward (r.mainChainLen + 1 - b.height) := by
  rw [TerminatedRound.poolUncleReward_apply, hb, TerminatedRound.nephewHeight_def]

@[simp] private lemma roundHonestWin_ur_honest : roundHonestWin.poolUncleReward .honest = 0 := by
  simp [TerminatedRound.poolUncleReward_apply]
@[simp] private lemma roundHonestWin_ur_0 :
    roundHonestWin.poolUncleReward (.dishonest 0) = 1 / 2 := by
  rw [poolUncleReward_of_some roundHonestWin_ub_0]; norm_num [uncleDistanceReward_apply]
@[simp] private lemma roundHonestWin_ur_1 :
    roundHonestWin.poolUncleReward (.dishonest 1) = 5 / 8 := by
  rw [poolUncleReward_of_some roundHonestWin_ub_1]; norm_num [uncleDistanceReward_apply]
@[simp] private lemma roundDishonest0Win_ur_honest :
    roundDishonest0Win.poolUncleReward .honest = 5 / 8 := by
  rw [poolUncleReward_of_some roundDishonest0Win_ub_honest, roundDishonest0Win_mainChainLen]
  norm_num [uncleDistanceReward_apply]
@[simp] private lemma roundDishonest0Win_ur_dis (i : Fin 2) :
    roundDishonest0Win.poolUncleReward (.dishonest i) = 0 := by
  rw [TerminatedRound.poolUncleReward_apply, roundDishonest0Win_ub_dis i]
@[simp] private lemma roundDishonest1Win_ur_honest :
    roundDishonest1Win.poolUncleReward .honest = 0 := by
  simp [TerminatedRound.poolUncleReward_apply]
@[simp] private lemma roundDishonest1Win_ur_0 :
    roundDishonest1Win.poolUncleReward (.dishonest 0) = 1 / 2 := by
  rw [poolUncleReward_of_some roundDishonest1Win_ub_0, roundDishonest1Win_mainChainLen]
  norm_num [uncleDistanceReward_apply]
@[simp] private lemma roundDishonest1Win_ur_1 :
    roundDishonest1Win.poolUncleReward (.dishonest 1) = 0 := by
  simp [TerminatedRound.poolUncleReward_apply]

/-- `roundHonestWin` has nonempty regular main-chain blocks (`card = 4`). -/
theorem roundHonestWin_regularBlocks_nonempty : roundHonestWin.regularBlocks.Nonempty := by
  rw [← Finset.card_pos, roundHonestWin.card_regularBlocks, roundHonestWin_mainChainLen]; omega

/-- `roundHonestWin` has nonempty orphan blocks (`card = 3`). -/
theorem roundHonestWin_orphanBlocks_nonempty : roundHonestWin.orphanBlocks.Nonempty := by
  rw [← Finset.card_pos, roundHonestWin.card_orphanBlocks_of_honest roundHonestWin_winner,
    univ_fin_two]; simp

/-- `roundHonestWin` has nonempty uncle blocks (`D_{0, 1}^{(0)}` and `D_{1, 1}^{(1)}`). -/
theorem roundHonestWin_uncleBlocks_nonempty : roundHonestWin.uncleBlocks.Nonempty :=
  ⟨.dishonest 0 0 1,
    (roundHonestWin.mem_uncleBlocks_iff _).2 ⟨.dishonest 0, roundHonestWin_ub_0⟩⟩

/-- `roundHonestWin` has nonempty stale blocks (`card = 1`, since `3` orphan blocks split into `2`
uncle blocks and `1` stale block). -/
theorem roundHonestWin_staleBlocks_nonempty : roundHonestWin.staleBlocks.Nonempty := by
  rw [← Finset.card_pos]
  have hunion := congrArg Finset.card roundHonestWin.uncleBlocks_union_staleBlocks
  rw [Finset.card_union_of_disjoint roundHonestWin.disjoint_uncle_stale,
    roundHonestWin.card_orphanBlocks_of_honest roundHonestWin_winner, univ_fin_two] at hunion
  have huncle : roundHonestWin.uncleBlocks = {.dishonest 0 0 1, .dishonest 1 1 1} := by
    ext b; rw [roundHonestWin.mem_uncleBlocks_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp⟩; rcases p with _ | i
      · simp at hp
      · rcases fin_two_cases i with rfl | rfl <;> [exact Or.inl (by simpa using hp.symm);
          exact Or.inr (by simpa using hp.symm)]
    · rintro (rfl | rfl)
      · exact ⟨.dishonest 0, roundHonestWin_ub_0⟩
      · exact ⟨.dishonest 1, roundHonestWin_ub_1⟩
  have hucard : roundHonestWin.uncleBlocks.card = 2 := by rw [huncle, Finset.card_pair (by simp)]
  have horph : ∑ i ∈ ({0, 1} : Finset (Fin 2)), roundHonestWin.tree.dishonestLen i = 3 := by simp
  rw [hucard, horph] at hunion; omega

/-- `roundDishonest0Win` carries reserved nephew block `D_{1, 4}^{(0)}` for the opening of the next
round. -/
theorem roundDishonest0Win_reservedNephewBlock :
    roundDishonest0Win.reservedNephewBlock = some (.dishonest 0 1 4) := by
  rw [roundDishonest0Win.reservedNephewBlock_of_dishonest roundDishonest0Win_winner]; simp

/-- `roundDishonest0Win` withholds a nonempty set of mined tree blocks from the observable tree
(`6` total blocks vs `5` observable blocks). -/
theorem roundDishonest0Win_withheldBlocks_nonempty :
    (roundDishonest0Win.tree.treeBlocks \ roundDishonest0Win.observableBlocks).Nonempty := by
  rw [← Finset.card_pos,
    Finset.card_sdiff_of_subset roundDishonest0Win.observableBlocks_subset_treeBlocks,
    roundDishonest0Win.tree.card_treeBlocks,
    roundDishonest0Win.card_observableBlocks_of_dishonest roundDishonest0Win_winner, univ_fin_two]
  have herase : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [herase]; simp

/-! ### Three-atom innovation law and continuous-time three-pool product probability space -/

private def innovAtom0 : TerminatedRound 2 × MiningPool 2 := (roundHonestWin, .honest)
private def innovAtom1 : TerminatedRound 2 × MiningPool 2 := (roundDishonest0Win, .dishonest 0)
private def innovAtom2 : TerminatedRound 2 × MiningPool 2 := (roundDishonest1Win, .dishonest 1)

/-- Three-atom innovation probability measure on `TerminatedRound 2 × MiningPool 2` assigning
probability `1 / 2` to `(roundHonestWin, .honest)`, `1 / 4` to `(roundDishonest0Win, .dishonest 0)`,
and `1 / 4` to `(roundDishonest1Win, .dishonest 1)`. -/
noncomputable def threePoolInnovationMeasure : Measure (TerminatedRound 2 × MiningPool 2) :=
  (1 / 2 : ℝ≥0) • Measure.dirac (roundHonestWin, .honest) +
    (1 / 4 : ℝ≥0) • Measure.dirac (roundDishonest0Win, .dishonest 0) +
    (1 / 4 : ℝ≥0) • Measure.dirac (roundDishonest1Win, .dishonest 1)

/-- Definitional equation for `threePoolInnovationMeasure`. -/
theorem threePoolInnovationMeasure_def :
    threePoolInnovationMeasure =
      (1 / 2 : ℝ≥0) • Measure.dirac (roundHonestWin, .honest) +
        (1 / 4 : ℝ≥0) • Measure.dirac (roundDishonest0Win, .dishonest 0) +
        (1 / 4 : ℝ≥0) • Measure.dirac (roundDishonest1Win, .dishonest 1) := by
  rfl

private lemma threePoolInnovationMeasure_apply (S : Set (TerminatedRound 2 × MiningPool 2)) :
    threePoolInnovationMeasure S =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * S.indicator 1 innovAtom0 +
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) * S.indicator 1 innovAtom1 +
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) * S.indicator 1 innovAtom2 := by
  rw [threePoolInnovationMeasure_def, FunLike.coe_add, FunLike.coe_add, Pi.add_apply,
    Pi.add_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]; rfl

/-- `threePoolInnovationMeasure` is a probability measure (`1 / 2 + 1 / 4 + 1 / 4 = 1`). -/
instance instIsProbabilityMeasureThreePoolInnovationMeasure :
    IsProbabilityMeasure threePoolInnovationMeasure where
  measure_univ := by
    rw [threePoolInnovationMeasure_apply]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 4 + 1 / 4 = 1)

private lemma integrable_threePoolInnovationMeasure (g : TerminatedRound 2 × MiningPool 2 → ℝ) :
    Integrable g threePoolInnovationMeasure := by
  rw [threePoolInnovationMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top) |>.add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)

/-- Closed-form expectation of any real observable `g` under `threePoolInnovationMeasure`. -/
theorem integral_threePoolInnovationMeasure (g : TerminatedRound 2 × MiningPool 2 → ℝ) :
    ∫ x, g x ∂threePoolInnovationMeasure = (1 / 2 : ℝ) * g (roundHonestWin, .honest) +
      (1 / 4 : ℝ) * g (roundDishonest0Win, .dishonest 0) +
      (1 / 4 : ℝ) * g (roundDishonest1Win, .dishonest 1) := by
  have hi0 : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac (roundHonestWin, .honest)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hi1 : Integrable g ((1 / 4 : ℝ≥0) • Measure.dirac (roundDishonest0Win, .dishonest 0)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hi2 : Integrable g ((1 / 4 : ℝ≥0) • Measure.dirac (roundDishonest1Win, .dishonest 1)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [threePoolInnovationMeasure_def, integral_add_measure (hi0.add_measure hi1) hi2,
    integral_add_measure hi0 hi1, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

/-- Coordinate fiber for the countable product probability space of the three-pool continuous-time
model: `.inl k` carries the `k`-th nonnegative round duration in `ℝ≥0` and `.inr k` carries the
`k`-th round innovation in `TerminatedRound 2 × MiningPool 2`. -/
abbrev ThreePoolCoord : ℕ ⊕ ℕ → Type :=
  Sum.elim (fun _ : ℕ ↦ ℝ≥0) (fun _ : ℕ ↦ TerminatedRound 2 × MiningPool 2)

instance instMeasurableSpaceThreePoolCoord : ∀ s : ℕ ⊕ ℕ, MeasurableSpace (ThreePoolCoord s)
  | .inl _ => inferInstanceAs (MeasurableSpace ℝ≥0)
  | .inr _ => inferInstanceAs (MeasurableSpace (TerminatedRound 2 × MiningPool 2))

/-- Sample space `∀ s : ℕ ⊕ ℕ, ThreePoolCoord s` realizing independent sequences of rate-`1`
exponential round durations and 3-atom three-pool round innovations. -/
abbrev threePoolSampleSpace : Type := ∀ s : ℕ ⊕ ℕ, ThreePoolCoord s

private noncomputable def threePoolCoordMeasure : ∀ s : ℕ ⊕ ℕ, Measure (ThreePoolCoord s)
  | .inl _ => TauCeti.Probability.nnrealExpMeasure 1
  | .inr _ => threePoolInnovationMeasure

private instance instIsProbThreePoolCoordMeasure (s : ℕ ⊕ ℕ) :
    IsProbabilityMeasure (threePoolCoordMeasure s) := by
  cases s with
  | inl _ => exact TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  | inr _ => exact instIsProbabilityMeasureThreePoolInnovationMeasure

/-- Countable product probability measure on `threePoolSampleSpace` combining rate-`1` exponential
waiting times with `threePoolInnovationMeasure`. -/
noncomputable def threePoolMeasure : Measure threePoolSampleSpace :=
  Measure.infinitePi threePoolCoordMeasure

/-- `threePoolMeasure` is a probability measure. -/
instance instIsProbabilityMeasureThreePoolMeasure : IsProbabilityMeasure threePoolMeasure := by
  unfold threePoolMeasure; infer_instance

/-- Waiting-time sequence `T_k(ω) = ω (.inl k)` on `threePoolSampleSpace`. -/
def threePoolWait (k : ℕ) (ω : threePoolSampleSpace) : ℝ≥0 := ω (.inl k)

/-- Per-round innovation sequence `ξ_k(ω) = ω (.inr k)` on `threePoolSampleSpace`. -/
def threePoolInnov (k : ℕ) (ω : threePoolSampleSpace) : TerminatedRound 2 × MiningPool 2 :=
  ω (.inr k)

/-- Coupled two-stage round process `coupledMiningRound 0 .honest threePoolInnov` on
`threePoolSampleSpace`. -/
abbrev threePoolCoupledRound : ℕ → threePoolSampleSpace → MiningRound 2 :=
  coupledMiningRound 0 .honest threePoolInnov

/-- Positive-index stationary shift `r ↦ threePoolCoupledRound (r + 1)` whose single-round
marginals all share the stationary coupled law of round `1`. -/
abbrev threePoolStationaryRound (r : ℕ) (ω : threePoolSampleSpace) : MiningRound 2 :=
  threePoolCoupledRound (r + 1) ω

private lemma measurable_threePoolWait (k : ℕ) : Measurable (threePoolWait k) :=
  measurable_pi_apply (Sum.inl k)
private lemma measurable_threePoolInnov (k : ℕ) : Measurable (threePoolInnov k) :=
  measurable_pi_apply (Sum.inr k)
private lemma iIndepFun_threePoolWait : iIndepFun threePoolWait threePoolMeasure := by
  unfold threePoolMeasure threePoolWait
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi threePoolCoordMeasure).precomp
    Sum.inl_injective
private lemma iIndepFun_threePoolInnov : iIndepFun threePoolInnov threePoolMeasure := by
  unfold threePoolMeasure threePoolInnov
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi threePoolCoordMeasure).precomp
    Sum.inr_injective
private lemma indepFun_threePoolWait_threePoolInnov :
    IndepFun (fun ω k ↦ threePoolWait k ω) (fun ω k ↦ threePoolInnov k ω) threePoolMeasure := by
  unfold threePoolMeasure threePoolWait threePoolInnov
  have h := TauCeti.Probability.indepFun_domRestrict_infinitePi threePoolCoordMeasure
    (S := Set.range Sum.inl) (T := Set.range Sum.inr) Set.isCompl_range_inl_range_inr.disjoint
  let φ : (∀ s : Set.range Sum.inl, ThreePoolCoord s.1) → (ℕ → ℝ≥0) :=
    fun z i ↦ z ⟨Sum.inl i, Set.mem_range_self i⟩
  let ψ :
      (∀ s : Set.range Sum.inr, ThreePoolCoord s.1) → (ℕ → TerminatedRound 2 × MiningPool 2) :=
    fun z j ↦ z ⟨Sum.inr j, Set.mem_range_self j⟩
  have hφ : Measurable φ := measurable_pi_iff.2 fun i ↦
    measurable_pi_apply (a := (⟨Sum.inl i, Set.mem_range_self i⟩ : Set.range Sum.inl))
  have hψ : Measurable ψ := measurable_pi_iff.2 fun j ↦
    measurable_pi_apply (a := (⟨Sum.inr j, Set.mem_range_self j⟩ : Set.range Sum.inr))
  exact h.comp hφ hψ
private lemma map_threePoolWait (k : ℕ) :
    threePoolMeasure.map (threePoolWait k) = TauCeti.Probability.nnrealExpMeasure 1 := by
  unfold threePoolMeasure threePoolWait
  exact Measure.infinitePi_map_eval threePoolCoordMeasure (.inl k)
private lemma map_threePoolInnov (k : ℕ) :
    threePoolMeasure.map (threePoolInnov k) = threePoolInnovationMeasure := by
  unfold threePoolMeasure threePoolInnov
  exact Measure.infinitePi_map_eval threePoolCoordMeasure (.inr k)
private lemma identDistrib_threePoolWait (k : ℕ) :
    IdentDistrib (threePoolWait k) (threePoolWait 0) threePoolMeasure threePoolMeasure :=
  ⟨(measurable_threePoolWait k).aemeasurable, (measurable_threePoolWait 0).aemeasurable,
    (map_threePoolWait k).trans (map_threePoolWait 0).symm⟩
private lemma identDistrib_threePoolInnov (k : ℕ) :
    IdentDistrib (threePoolInnov k) (threePoolInnov 0) threePoolMeasure threePoolMeasure :=
  ⟨(measurable_threePoolInnov k).aemeasurable, (measurable_threePoolInnov 0).aemeasurable,
    (map_threePoolInnov k).trans (map_threePoolInnov 0).symm⟩
private lemma map_coe_nnrealExpMeasure_one :
    (TauCeti.Probability.nnrealExpMeasure 1).map ((↑) : ℝ≥0 → ℝ) =
      ProbabilityTheory.expMeasure 1 := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  have hae : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[ProbabilityTheory.expMeasure 1] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]
private lemma hasLaw_threePoolWait_expMeasure (k : ℕ) :
    ProbabilityTheory.HasLaw (fun ω ↦ (threePoolWait k ω : ℝ))
      (ProbabilityTheory.expMeasure 1) threePoolMeasure where
  aemeasurable := (measurable_coe_nnreal_real.comp (measurable_threePoolWait k)).aemeasurable
  map_eq := by
    change (threePoolMeasure.map (((↑) : ℝ≥0 → ℝ) ∘ threePoolWait k)) = _
    rw [← Measure.map_map measurable_coe_nnreal_real (measurable_threePoolWait k),
      map_threePoolWait k, map_coe_nnrealExpMeasure_one]
private lemma measure_threePoolWait_zero_lt_one :
    threePoolMeasure {ω | threePoolWait 0 ω = 0} < 1 :=
  TauCeti.Probability.measure_eq_zero_lt_one_of_hasLaw_expMeasure
    (hasLaw_threePoolWait_expMeasure 0)
private lemma integrable_threePoolWait_zero :
    Integrable (fun ω ↦ (threePoolWait 0 ω : ℝ)) threePoolMeasure := by
  have hint : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure 1) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
  exact (hasLaw_threePoolWait_expMeasure 0).integrable_comp hint
private lemma integral_threePoolWait_zero :
    ∫ ω, (threePoolWait 0 ω : ℝ) ∂threePoolMeasure = 1 := by
  rw [(hasLaw_threePoolWait_expMeasure 0).integral_eq,
    TauCeti.Probability.integral_id_expMeasure zero_lt_one, inv_one]

/-! ### Exact single-innovation and 9-atom coupled-pair expectation formulas -/

private lemma integrable_comp_threePoolInnov (k : ℕ) (g : TerminatedRound 2 × MiningPool 2 → ℝ) :
    Integrable (fun ω ↦ g (threePoolInnov k ω)) threePoolMeasure := by
  have hmap : Integrable g (threePoolMeasure.map (threePoolInnov k)) := by
    rw [map_threePoolInnov k]; exact integrable_threePoolInnovationMeasure g
  exact (integrable_map_measure (Measurable.of_discrete (f := g)).aestronglyMeasurable
    (measurable_threePoolInnov k).aemeasurable).1 hmap

private lemma map_pair_threePoolInnov_zero_one :
    threePoolMeasure.map (fun ω ↦ (threePoolInnov 0 ω, threePoolInnov 1 ω)) =
      threePoolInnovationMeasure.prod threePoolInnovationMeasure := by
  have hind : IndepFun (threePoolInnov 0) (threePoolInnov 1) threePoolMeasure :=
    iIndepFun_threePoolInnov.indepFun (by decide : (0 : ℕ) ≠ 1)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_threePoolInnov 0).aemeasurable
      (measurable_threePoolInnov 1).aemeasurable).1 hind,
    map_threePoolInnov 0, map_threePoolInnov 1]

private lemma ae_mem_prod_support_threePoolInnovationMeasure :
    ∀ᵐ p ∂(threePoolInnovationMeasure.prod threePoolInnovationMeasure),
      (p.1 = innovAtom0 ∨ p.1 = innovAtom1 ∨ p.1 = innovAtom2) ∧
        (p.2 = innovAtom0 ∨ p.2 = innovAtom1 ∨ p.2 = innovAtom2) := by
  let S : Set (TerminatedRound 2 × MiningPool 2) :=
    {x | x = innovAtom0 ∨ x = innovAtom1 ∨ x = innovAtom2}
  have hSc : threePoolInnovationMeasure Sᶜ = 0 := by rw [threePoolInnovationMeasure_apply]; simp [S]
  rw [ae_iff]
  refine measure_mono_null
    (s := {p : (TerminatedRound 2 × MiningPool 2) × (TerminatedRound 2 × MiningPool 2) |
      ¬ (p.1 ∈ S ∧ p.2 ∈ S)}) (t := Sᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Sᶜ) (fun p hp ↦ by
      simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true, true_and]
      tauto) ?_
  exact measure_union_null (by rw [Measure.prod_prod, hSc, zero_mul])
    (by rw [Measure.prod_prod, hSc, mul_zero])

private lemma integrable_prod_threePoolInnovationMeasure
    (F : (TerminatedRound 2 × MiningPool 2) × (TerminatedRound 2 × MiningPool 2) → ℝ) :
    Integrable F (threePoolInnovationMeasure.prod threePoolInnovationMeasure) := by
  let S : Finset ((TerminatedRound 2 × MiningPool 2) × (TerminatedRound 2 × MiningPool 2)) :=
    {innovAtom0, innovAtom1, innovAtom2} ×ˢ {innovAtom0, innovAtom1, innovAtom2}
  refine (integrable_const (∑ q ∈ S, ‖F q‖)).mono'
    (Measurable.of_discrete (f := F)).aestronglyMeasurable ?_
  filter_upwards [ae_mem_prod_support_threePoolInnovationMeasure] with ⟨x, y⟩ ⟨hx, hy⟩
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_product.2 ⟨by simpa using hx, by simpa using hy⟩)

private lemma integrable_pair_threePoolInnov
    (F : (TerminatedRound 2 × MiningPool 2) × (TerminatedRound 2 × MiningPool 2) → ℝ) :
    Integrable (fun ω ↦ F (threePoolInnov 0 ω, threePoolInnov 1 ω)) threePoolMeasure := by
  have hpair : Measurable fun ω ↦ (threePoolInnov 0 ω, threePoolInnov 1 ω) :=
    (measurable_threePoolInnov 0).prodMk (measurable_threePoolInnov 1)
  have hmap : Integrable F
      (threePoolMeasure.map fun ω ↦ (threePoolInnov 0 ω, threePoolInnov 1 ω)) :=
    map_pair_threePoolInnov_zero_one ▸ integrable_prod_threePoolInnovationMeasure F
  exact (integrable_map_measure (Measurable.of_discrete (f := F)).aestronglyMeasurable
    hpair.aemeasurable).1 hmap

private lemma integral_pair_threePoolInnov
    (F : (TerminatedRound 2 × MiningPool 2) × (TerminatedRound 2 × MiningPool 2) → ℝ) :
    ∫ ω, F (threePoolInnov 0 ω, threePoolInnov 1 ω) ∂threePoolMeasure =
      (1 / 4 : ℝ) * F (innovAtom0, innovAtom0) + (1 / 8 : ℝ) * F (innovAtom0, innovAtom1) +
        (1 / 8 : ℝ) * F (innovAtom0, innovAtom2) + (1 / 8 : ℝ) * F (innovAtom1, innovAtom0) +
        (1 / 16 : ℝ) * F (innovAtom1, innovAtom1) + (1 / 16 : ℝ) * F (innovAtom1, innovAtom2) +
        (1 / 8 : ℝ) * F (innovAtom2, innovAtom0) + (1 / 16 : ℝ) * F (innovAtom2, innovAtom1) +
        (1 / 16 : ℝ) * F (innovAtom2, innovAtom2) := by
  have hpair : Measurable fun ω ↦ (threePoolInnov 0 ω, threePoolInnov 1 ω) :=
    (measurable_threePoolInnov 0).prodMk (measurable_threePoolInnov 1)
  rw [← integral_map hpair.aemeasurable (Measurable.of_discrete (f := F)).aestronglyMeasurable,
    map_pair_threePoolInnov_zero_one,
    integral_prod F (integrable_prod_threePoolInnovationMeasure F)]
  simp only [integral_threePoolInnovationMeasure]
  change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * F (innovAtom0, innovAtom0) +
        (1 / 4 : ℝ) * F (innovAtom0, innovAtom1) + (1 / 4 : ℝ) * F (innovAtom0, innovAtom2)) +
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) * F (innovAtom1, innovAtom0) +
        (1 / 4 : ℝ) * F (innovAtom1, innovAtom1) + (1 / 4 : ℝ) * F (innovAtom1, innovAtom2)) +
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) * F (innovAtom2, innovAtom0) +
        (1 / 4 : ℝ) * F (innovAtom2, innovAtom1) + (1 / 4 : ℝ) * F (innovAtom2, innovAtom2)) = _
  ring

private def evalCoupledPair
    (q : (TerminatedRound 2 × MiningPool 2) × (TerminatedRound 2 × MiningPool 2)) :
    MiningRound 2 where
  round := q.2.1
  prevUncleCount := q.1.1.uncleCount
  nephewMiner := effectiveNephewMiner q.1.1 q.2.2

private noncomputable def nineAtomSum (g : MiningRound 2 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * g (evalCoupledPair (innovAtom0, innovAtom0)) +
    (1 / 8 : ℝ) * g (evalCoupledPair (innovAtom0, innovAtom1)) +
    (1 / 8 : ℝ) * g (evalCoupledPair (innovAtom0, innovAtom2)) +
    (1 / 8 : ℝ) * g (evalCoupledPair (innovAtom1, innovAtom0)) +
    (1 / 16 : ℝ) * g (evalCoupledPair (innovAtom1, innovAtom1)) +
    (1 / 16 : ℝ) * g (evalCoupledPair (innovAtom1, innovAtom2)) +
    (1 / 8 : ℝ) * g (evalCoupledPair (innovAtom2, innovAtom0)) +
    (1 / 16 : ℝ) * g (evalCoupledPair (innovAtom2, innovAtom1)) +
    (1 / 16 : ℝ) * g (evalCoupledPair (innovAtom2, innovAtom2))

private lemma threePoolStationaryRound_zero_eq (ω : threePoolSampleSpace) :
    threePoolStationaryRound 0 ω = evalCoupledPair (threePoolInnov 0 ω, threePoolInnov 1 ω) := by
  simp only [threePoolStationaryRound, threePoolCoupledRound, coupledMiningRound_succ,
    evalCoupledPair]

private lemma measurable_threePoolStationaryRound_zero :
    Measurable (threePoolStationaryRound 0) :=
  measurable_coupledMiningRound 0 .honest measurable_threePoolInnov 1

private lemma integral_stationaryRound_zero (g : MiningRound 2 → ℝ) :
    ∫ ω, g (threePoolStationaryRound 0 ω) ∂threePoolMeasure = nineAtomSum g := by
  simp_rw [threePoolStationaryRound_zero_eq]
  exact integral_pair_threePoolInnov (fun q ↦ g (evalCoupledPair q))

private lemma measureReal_stationaryRound_zero (P_pred : MiningRound 2 → Prop)
    [DecidablePred P_pred] :
    threePoolMeasure.real {ω | P_pred (threePoolStationaryRound 0 ω)} =
      nineAtomSum (fun x ↦ if P_pred x then 1 else 0) := by
  have hm : MeasurableSet {ω | P_pred (threePoolStationaryRound 0 ω)} :=
    measurable_threePoolStationaryRound_zero (MeasurableSet.of_discrete (s := {x | P_pred x}))
  have hind : ∀ ω, {ω | P_pred (threePoolStationaryRound 0 ω)}.indicator
      (1 : threePoolSampleSpace → ℝ) ω = if P_pred (threePoolStationaryRound 0 ω) then 1 else 0 :=
    fun ω ↦ Set.indicator_apply _ _ ω
  rw [← integral_indicator_one hm]; simp_rw [hind]
  exact integral_stationaryRound_zero (fun x ↦ if P_pred x then (1 : ℝ) else 0)

private lemma condMean_stationaryRound_zero (P_pred : MiningRound 2 → Prop)
    [DecidablePred P_pred] (g : MiningRound 2 → ℝ) :
    condMean threePoolMeasure {ω | P_pred (threePoolStationaryRound 0 ω)}
        (fun ω ↦ g (threePoolStationaryRound 0 ω)) =
      nineAtomSum (fun x ↦ if P_pred x then g x else 0) /
        nineAtomSum (fun x ↦ if P_pred x then 1 else 0) := by
  have hm : MeasurableSet {ω | P_pred (threePoolStationaryRound 0 ω)} :=
    measurable_threePoolStationaryRound_zero (MeasurableSet.of_discrete (s := {x | P_pred x}))
  have hind : ∀ ω, {ω | P_pred (threePoolStationaryRound 0 ω)}.indicator
      (fun ω ↦ g (threePoolStationaryRound 0 ω)) ω =
      if P_pred (threePoolStationaryRound 0 ω) then g (threePoolStationaryRound 0 ω) else 0 :=
    fun ω ↦ Set.indicator_apply _ _ ω
  rw [condMean_apply, measureReal_stationaryRound_zero, ← integral_indicator hm]; simp_rw [hind]
  rw [integral_stationaryRound_zero (fun x ↦ if P_pred x then g x else 0)]

/-! ### Exact closed-form expectations on `threePoolStationaryRound` -/

private lemma eval_winProb (p : MiningPool 2) :
    winProb threePoolMeasure threePoolStationaryRound p =
      nineAtomSum (fun x ↦ if x.round.winner = p then 1 else 0) := by
  rw [winProb_apply, measureReal_stationaryRound_zero (fun x ↦ x.round.winner = p)]
private lemma eval_uncleJointProb (w p : MiningPool 2) :
    uncleJointProb threePoolMeasure threePoolStationaryRound w p =
      nineAtomSum (fun x ↦ if x.round.winner = w ∧ (x.round.poolUncleBlock p).isSome then 1
        else 0) := by
  rw [uncleJointProb_apply, measureReal_stationaryRound_zero
    (fun x ↦ x.round.winner = w ∧ (x.round.poolUncleBlock p).isSome)]
private lemma eval_nephewJointProb (w p : MiningPool 2) :
    nephewJointProb threePoolMeasure threePoolStationaryRound w p =
      nineAtomSum (fun x ↦ if x.round.winner = w ∧ x.nephewMiner = p then 1 else 0) := by
  rw [nephewJointProb_apply,
    measureReal_stationaryRound_zero (fun x ↦ x.round.winner = w ∧ x.nephewMiner = p)]
private lemma integral_mainChainLen_threePool :
    ∫ ω, ((threePoolStationaryRound 0 ω).round.mainChainLen : ℝ) ∂threePoolMeasure = 4 := by
  rw [integral_stationaryRound_zero (fun x ↦ (x.round.mainChainLen : ℝ))]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num
private lemma integral_poolTotalReward_honest_threePool :
    ∫ ω, (threePoolStationaryRound 0 ω).poolTotalReward .honest ∂threePoolMeasure = 685 / 256 := by
  rw [integral_stationaryRound_zero (fun x ↦ x.poolTotalReward .honest)]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num
private lemma integral_poolTotalReward_zero_threePool :
    ∫ ω, (threePoolStationaryRound 0 ω).poolTotalReward (.dishonest 0) ∂threePoolMeasure =
      585 / 512 := by
  rw [integral_stationaryRound_zero (fun x ↦ x.poolTotalReward (.dishonest 0))]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num
private lemma integral_poolTotalReward_one_threePool :
    ∫ ω, (threePoolStationaryRound 0 ω).poolTotalReward (.dishonest 1) ∂threePoolMeasure =
      549 / 512 := by
  rw [integral_stationaryRound_zero (fun x ↦ x.poolTotalReward (.dishonest 1))]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num

/-! ### Part 2.3: Discrepancy 3 — Unconditional `/ N` means vs conditional means in `E[M_1]`
(`LiC-Tree-2022-0130.tex`, Section 7 Lemma 1 lines 1173–1195 vs Theorem 5 lines 1231–1233) -/

/-- Replacing the conditional winning-round means in `E[M_1]` by the unconditional single-round
expectations of `honestLen`, `forkPos i`, and `peggedDishonest` produces `19 / 8` rather than the
true expected main-chain length `4` on the non-degenerate three-pool model. -/
theorem errata3_unconditional_raw_ne_expected_mainChainLen :
    winProb threePoolMeasure threePoolStationaryRound .honest *
        (∫ ω, ((threePoolStationaryRound 0 ω).round.tree.honestLen : ℝ) ∂threePoolMeasure) +
      ∑ i : Fin 2, winProb threePoolMeasure threePoolStationaryRound (.dishonest i) *
        ((∫ ω, ((threePoolStationaryRound 0 ω).round.tree.forkPos i : ℝ) ∂threePoolMeasure) +
          (∫ ω, ((threePoolStationaryRound 0 ω).round.peggedDishonest : ℝ) ∂threePoolMeasure)) ≠
      ∫ ω, ((threePoolStationaryRound 0 ω).round.mainChainLen : ℝ) ∂threePoolMeasure := by
  rw [univ_fin_two, Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Finset.sum_singleton, eval_winProb .honest, eval_winProb (.dishonest 0),
    eval_winProb (.dishonest 1), integral_mainChainLen_threePool,
    integral_stationaryRound_zero (fun x ↦ (x.round.tree.honestLen : ℝ)),
    integral_stationaryRound_zero (fun x ↦ (x.round.tree.forkPos 0 : ℝ)),
    integral_stationaryRound_zero (fun x ↦ (x.round.tree.forkPos 1 : ℝ)),
    integral_stationaryRound_zero (fun x ↦ (x.round.peggedDishonest : ℝ))]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num

/-- Replacing the conditional winning-round means in `E[M_1]` by winner-gated unconditional
expectations (`𝔼[1_{winner = w} X]`) double-counts the winning probabilities (`3 / 2 ≠ 4`) on the
non-degenerate three-pool model. -/
theorem errata3_unconditional_gated_ne_expected_mainChainLen :
    winProb threePoolMeasure threePoolStationaryRound .honest *
        (∫ ω, (if (threePoolStationaryRound 0 ω).round.winner = .honest then
            ((threePoolStationaryRound 0 ω).round.tree.honestLen : ℝ) else 0)
          ∂threePoolMeasure) +
      ∑ i : Fin 2, winProb threePoolMeasure threePoolStationaryRound (.dishonest i) *
        ((∫ ω, (if (threePoolStationaryRound 0 ω).round.winner = .dishonest i then
              ((threePoolStationaryRound 0 ω).round.tree.forkPos i : ℝ) else 0)
            ∂threePoolMeasure) +
          (∫ ω, (if (threePoolStationaryRound 0 ω).round.winner = .dishonest i then
              ((threePoolStationaryRound 0 ω).round.peggedDishonest : ℝ) else 0)
            ∂threePoolMeasure)) ≠
      ∫ ω, ((threePoolStationaryRound 0 ω).round.mainChainLen : ℝ) ∂threePoolMeasure := by
  rw [univ_fin_two, Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Finset.sum_singleton, eval_winProb .honest, eval_winProb (.dishonest 0),
    eval_winProb (.dishonest 1), integral_mainChainLen_threePool,
    integral_stationaryRound_zero
      (fun x ↦ if x.round.winner = .honest then (x.round.tree.honestLen : ℝ) else 0),
    integral_stationaryRound_zero
      (fun x ↦ if x.round.winner = .dishonest 0 then (x.round.tree.forkPos 0 : ℝ) else 0),
    integral_stationaryRound_zero
      (fun x ↦ if x.round.winner = .dishonest 0 then (x.round.peggedDishonest : ℝ) else 0),
    integral_stationaryRound_zero
      (fun x ↦ if x.round.winner = .dishonest 1 then (x.round.tree.forkPos 1 : ℝ) else 0),
    integral_stationaryRound_zero
      (fun x ↦ if x.round.winner = .dishonest 1 then (x.round.peggedDishonest : ℝ) else 0)]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num

/-! ### Part 2.4: Discrepancy 4 — Double-counting of `p_w` in `E[R_H^{(1)}]` and `E[R_ζ^{(1)}]`
(`LiC-Tree-2022-0130.tex`, Section 9 Theorem 7 `where`-clause, lines 1716–1737) -/

private lemma eval_condHonestLen : condHonestLen threePoolMeasure threePoolStationaryRound = 4 := by
  rw [condHonestLen_apply, condMean_stationaryRound_zero
    (fun x ↦ x.round.winner = .honest) (fun x ↦ (x.round.tree.honestLen : ℝ))]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num
private lemma eval_condForkPos (i : Fin 2) :
    condForkPos threePoolMeasure threePoolStationaryRound i = 1 := by
  rw [condForkPos_apply, condMean_stationaryRound_zero
    (fun x ↦ x.round.winner = .dishonest i) (fun x ↦ (x.round.tree.forkPos i : ℝ))]
  rcases fin_two_cases i with rfl | rfl <;>
    (simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num)
private lemma eval_condPeggedDishonest_zero :
    condPeggedDishonest threePoolMeasure threePoolStationaryRound 0 = 3 := by
  rw [condPeggedDishonest_apply, condMean_stationaryRound_zero
    (fun x ↦ x.round.winner = .dishonest 0) (fun x ↦ (x.round.peggedDishonest : ℝ))]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num
private lemma eval_condUncleReward (w p : MiningPool 2) :
    condUncleReward threePoolMeasure threePoolStationaryRound w p =
      nineAtomSum (fun x ↦ if x.round.winner = w then x.round.poolUncleReward p else 0) /
        nineAtomSum (fun x ↦ if x.round.winner = w then 1 else 0) :=
  (condUncleReward_apply _ _ w p).trans (condMean_stationaryRound_zero
    (fun x ↦ x.round.winner = w) (fun x ↦ x.round.poolUncleReward p))
private lemma eval_condNephewReward (w p : MiningPool 2) :
    condNephewReward threePoolMeasure threePoolStationaryRound w p =
      nineAtomSum (fun x ↦ if x.round.winner = w then x.poolNephewReward p else 0) /
        nineAtomSum (fun x ↦ if x.round.winner = w then 1 else 0) :=
  (condNephewReward_apply _ _ w p).trans (condMean_stationaryRound_zero
    (fun x ↦ x.round.winner = w) (fun x ↦ x.poolNephewReward p))
private lemma eval_condUncleRewardGivenUncle (w p : MiningPool 2) :
    condUncleRewardGivenUncle threePoolMeasure threePoolStationaryRound w p =
      nineAtomSum (fun x ↦ if x.round.winner = w ∧ (x.round.poolUncleBlock p).isSome
          then x.round.poolUncleReward p else 0) /
        nineAtomSum (fun x ↦ if x.round.winner = w ∧ (x.round.poolUncleBlock p).isSome
          then 1 else 0) :=
  (condUncleRewardGivenUncle_apply _ _ w p).trans (condMean_stationaryRound_zero
    (fun x ↦ x.round.winner = w ∧ (x.round.poolUncleBlock p).isSome)
    (fun x ↦ x.round.poolUncleReward p))
private lemma eval_condNephewRewardGivenNephew (w p : MiningPool 2) :
    condNephewRewardGivenNephew threePoolMeasure threePoolStationaryRound w p =
      nineAtomSum (fun x ↦ if x.round.winner = w ∧ x.nephewMiner = p
          then x.poolNephewReward p else 0) /
        nineAtomSum (fun x ↦ if x.round.winner = w ∧ x.nephewMiner = p then 1 else 0) :=
  (condNephewRewardGivenNephew_apply _ _ w p).trans (condMean_stationaryRound_zero
    (fun x ↦ x.round.winner = w ∧ x.nephewMiner = p) (fun x ↦ x.poolNephewReward p))

/-- Multiplying `uncleJointProb` and `nephewJointProb` inside `winProb` alongside the
winner-conditioned reward means `condUncleReward` and `condNephewReward` yields `5215 / 2048`
instead of the true honest single-round expected reward `685 / 256` on the three-pool model. -/
theorem errata4_printed_honest_formula_condWinner_ne :
    winProb threePoolMeasure threePoolStationaryRound .honest *
        (condHonestLen threePoolMeasure threePoolStationaryRound +
          nephewJointProb threePoolMeasure threePoolStationaryRound .honest .honest *
            condNephewReward threePoolMeasure threePoolStationaryRound .honest .honest) +
      ∑ ζ : Fin 2, winProb threePoolMeasure threePoolStationaryRound (.dishonest ζ) *
        (condForkPos threePoolMeasure threePoolStationaryRound ζ +
          uncleJointProb threePoolMeasure threePoolStationaryRound (.dishonest ζ) .honest *
            condUncleReward threePoolMeasure threePoolStationaryRound (.dishonest ζ) .honest +
          nephewJointProb threePoolMeasure threePoolStationaryRound (.dishonest ζ) .honest *
            condNephewReward threePoolMeasure threePoolStationaryRound (.dishonest ζ) .honest) ≠
      ∫ ω, (threePoolStationaryRound 0 ω).poolTotalReward .honest ∂threePoolMeasure := by
  rw [univ_fin_two, Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Finset.sum_singleton, integral_poolTotalReward_honest_threePool, eval_condHonestLen,
    eval_condForkPos 0, eval_condForkPos 1]
  simp only [eval_winProb, eval_uncleJointProb, eval_nephewJointProb, eval_condUncleReward,
    eval_condNephewReward]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num

/-- Multiplying `uncleJointProb` and `nephewJointProb` inside `winProb` alongside the
joint-event-conditioned reward means `condUncleRewardGivenUncle` and `condNephewRewardGivenNephew`
yields `1305 / 512` instead of the true honest single-round expected reward `685 / 256` on the
three-pool model. -/
theorem errata4_printed_honest_formula_condEvent_ne :
    winProb threePoolMeasure threePoolStationaryRound .honest *
        (condHonestLen threePoolMeasure threePoolStationaryRound +
          nephewJointProb threePoolMeasure threePoolStationaryRound .honest .honest *
            condNephewRewardGivenNephew threePoolMeasure threePoolStationaryRound .honest
              .honest) +
      ∑ ζ : Fin 2, winProb threePoolMeasure threePoolStationaryRound (.dishonest ζ) *
        (condForkPos threePoolMeasure threePoolStationaryRound ζ +
          uncleJointProb threePoolMeasure threePoolStationaryRound (.dishonest ζ) .honest *
            condUncleRewardGivenUncle threePoolMeasure threePoolStationaryRound (.dishonest ζ)
              .honest +
          nephewJointProb threePoolMeasure threePoolStationaryRound (.dishonest ζ) .honest *
            condNephewRewardGivenNephew threePoolMeasure threePoolStationaryRound (.dishonest ζ)
              .honest) ≠
      ∫ ω, (threePoolStationaryRound 0 ω).poolTotalReward .honest ∂threePoolMeasure := by
  rw [univ_fin_two, Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Finset.sum_singleton, integral_poolTotalReward_honest_threePool, eval_condHonestLen,
    eval_condForkPos 0, eval_condForkPos 1]
  simp only [eval_winProb, eval_uncleJointProb, eval_nephewJointProb,
    eval_condUncleRewardGivenUncle, eval_condNephewRewardGivenNephew]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num

/-- Multiplying `uncleJointProb` and `nephewJointProb` inside `winProb` alongside
`condUncleReward` and `condNephewReward` for dishonest pool `0` yields `7453 / 8192` instead of
its true single-round expected reward `585 / 512` on the three-pool model. -/
theorem errata4_printed_dishonest_formula_condWinner_ne :
    winProb threePoolMeasure threePoolStationaryRound (.dishonest 0) *
        (condPeggedDishonest threePoolMeasure threePoolStationaryRound 0 +
          nephewJointProb threePoolMeasure threePoolStationaryRound (.dishonest 0) (.dishonest 0) *
            condNephewReward threePoolMeasure threePoolStationaryRound (.dishonest 0)
              (.dishonest 0)) +
      winProb threePoolMeasure threePoolStationaryRound .honest *
        (uncleJointProb threePoolMeasure threePoolStationaryRound .honest (.dishonest 0) *
            condUncleReward threePoolMeasure threePoolStationaryRound .honest (.dishonest 0) +
          nephewJointProb threePoolMeasure threePoolStationaryRound .honest (.dishonest 0) *
            condNephewReward threePoolMeasure threePoolStationaryRound .honest (.dishonest 0)) +
      (∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 0,
        winProb threePoolMeasure threePoolStationaryRound (.dishonest k) *
          (uncleJointProb threePoolMeasure threePoolStationaryRound (.dishonest k) (.dishonest 0) *
              condUncleReward threePoolMeasure threePoolStationaryRound (.dishonest k)
                (.dishonest 0) +
            nephewJointProb threePoolMeasure threePoolStationaryRound (.dishonest k)
                (.dishonest 0) *
              condNephewReward threePoolMeasure threePoolStationaryRound (.dishonest k)
                (.dishonest 0))) ≠
      ∫ ω, (threePoolStationaryRound 0 ω).poolTotalReward (.dishonest 0) ∂threePoolMeasure := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by rw [univ_fin_two]; decide
  rw [herase, Finset.sum_singleton, integral_poolTotalReward_zero_threePool,
    eval_condPeggedDishonest_zero]
  simp only [eval_winProb, eval_uncleJointProb, eval_nephewJointProb, eval_condUncleReward,
    eval_condNephewReward]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num

/-- Multiplying `uncleJointProb` and `nephewJointProb` inside `winProb` alongside
`condUncleRewardGivenUncle` and `condNephewRewardGivenNephew` for dishonest pool `0` yields
`1867 / 2048` instead of its true single-round expected reward `585 / 512` on the three-pool model.
-/
theorem errata4_printed_dishonest_formula_condEvent_ne :
    winProb threePoolMeasure threePoolStationaryRound (.dishonest 0) *
        (condPeggedDishonest threePoolMeasure threePoolStationaryRound 0 +
          nephewJointProb threePoolMeasure threePoolStationaryRound (.dishonest 0) (.dishonest 0) *
            condNephewRewardGivenNephew threePoolMeasure threePoolStationaryRound (.dishonest 0)
              (.dishonest 0)) +
      winProb threePoolMeasure threePoolStationaryRound .honest *
        (uncleJointProb threePoolMeasure threePoolStationaryRound .honest (.dishonest 0) *
            condUncleRewardGivenUncle threePoolMeasure threePoolStationaryRound .honest
              (.dishonest 0) +
          nephewJointProb threePoolMeasure threePoolStationaryRound .honest (.dishonest 0) *
            condNephewRewardGivenNephew threePoolMeasure threePoolStationaryRound .honest
              (.dishonest 0)) +
      (∑ k ∈ (Finset.univ : Finset (Fin 2)).erase 0,
        winProb threePoolMeasure threePoolStationaryRound (.dishonest k) *
          (uncleJointProb threePoolMeasure threePoolStationaryRound (.dishonest k) (.dishonest 0) *
              condUncleRewardGivenUncle threePoolMeasure threePoolStationaryRound (.dishonest k)
                (.dishonest 0) +
            nephewJointProb threePoolMeasure threePoolStationaryRound (.dishonest k)
                (.dishonest 0) *
              condNephewRewardGivenNephew threePoolMeasure threePoolStationaryRound (.dishonest k)
                (.dishonest 0))) ≠
      ∫ ω, (threePoolStationaryRound 0 ω).poolTotalReward (.dishonest 0) ∂threePoolMeasure := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by rw [univ_fin_two]; decide
  rw [herase, Finset.sum_singleton, integral_poolTotalReward_zero_threePool,
    eval_condPeggedDishonest_zero]
  simp only [eval_winProb, eval_uncleJointProb, eval_nephewJointProb,
    eval_condUncleRewardGivenUncle, eval_condNephewRewardGivenNephew]
  simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num

/-! ### Part 3: Full continuous-time three-pool exponential-renewal joint theorem -/

private lemma integrable_coupledRound_obs (r : ℕ) (hr : r = 0 ∨ r = 1) (f : MiningRound 2 → ℝ) :
    Integrable (fun ω ↦ f (threePoolCoupledRound r ω)) threePoolMeasure := by
  rcases hr with rfl | rfl
  · simp_rw [threePoolCoupledRound, coupledMiningRound_zero]
    exact integrable_comp_threePoolInnov 0 fun z ↦
      f { round := z.1, prevUncleCount := 0, nephewMiner := .honest }
  · change Integrable (fun ω ↦ f (threePoolStationaryRound 0 ω)) threePoolMeasure
    simp_rw [threePoolStationaryRound_zero_eq]
    exact integrable_pair_threePoolInnov fun q ↦ f (evalCoupledPair q)

private lemma threePool_ae_limit (f : MiningRound 2 → ℝ) {L : ℝ}
    (hL : ∫ ω, f (threePoolStationaryRound 0 ω) ∂threePoolMeasure = L) :
    ∀ᵐ ω ∂threePoolMeasure, Tendsto (fun t : ℝ≥0 ↦
        TauCeti.Probability.completedRenewalReward threePoolWait
          (fun r ω ↦ f (threePoolCoupledRound r ω)) t ω / (t : ℝ))
      atTop (𝓝 L) := by
  have hindT : Pairwise fun i j ↦ IndepFun (threePoolWait i) (threePoolWait j) threePoolMeasure :=
    fun _ _ hij ↦ iIndepFun_threePoolWait.indepFun hij
  have hlim := ae_tendsto_completedRenewalReward_coupledMiningRound_div (f := f) 0 .honest
    measurable_threePoolInnov iIndepFun_threePoolInnov identDistrib_threePoolInnov hindT
    identDistrib_threePoolWait measure_threePoolWait_zero_lt_one integrable_threePoolWait_zero
    (integrable_coupledRound_obs 1 (Or.inr rfl) f)
  have heq : (∫ ω, f (threePoolCoupledRound 1 ω) ∂threePoolMeasure) /
      (∫ ω, (threePoolWait 0 ω : ℝ) ∂threePoolMeasure) = L := by
    rw [← hL, integral_threePoolWait_zero, div_one]
  rwa [heq] at hlim

private lemma threePool_integral_limit (f : MiningRound 2 → ℝ) (hf : ∀ x, 0 ≤ f x) {L : ℝ}
    (hL : ∫ ω, f (threePoolStationaryRound 0 ω) ∂threePoolMeasure = L) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω,
        TauCeti.Probability.completedRenewalReward threePoolWait
          (fun r ω ↦ f (threePoolCoupledRound r ω)) t ω ∂threePoolMeasure) / (t : ℝ))
      atTop (𝓝 L) := by
  have hlim := tendsto_integral_completedRenewalReward_coupledMiningRound_div (f := f) 0 .honest
    measurable_threePoolInnov iIndepFun_threePoolInnov identDistrib_threePoolInnov
    measurable_threePoolWait iIndepFun_threePoolWait identDistrib_threePoolWait
    measure_threePoolWait_zero_lt_one integrable_threePoolWait_zero
    indepFun_threePoolWait_threePoolInnov hf
    (integrable_coupledRound_obs 0 (Or.inl rfl) f) (integrable_coupledRound_obs 1 (Or.inr rfl) f)
  have heq : (∫ ω, f (threePoolCoupledRound 1 ω) ∂threePoolMeasure) /
      (∫ ω, (threePoolWait 0 ω : ℝ) ∂threePoolMeasure) = L := by
    rw [← hL, integral_threePoolWait_zero, div_one]
  rwa [heq] at hlim

/-- Joint positivity, block-category inhabitation, and continuous-time almost-sure and expected
blockchain growth and pool-reward rate limits on the three-pool (`m = 2`) exponential
renewal-reward model `(threePoolSampleSpace, threePoolMeasure)`:
1. Every mining pool has winning probability strictly in `(0, 1)` (`1 / 2`, `1 / 4`, `1 / 4`
   summing to `1`), with strictly positive uncle and nephew joint probabilities (including
   cross-round reserved-block nephew capture by dishonest pool `0`).
2. Reachable rounds in the innovation support exhibit nonempty regular, orphan, uncle, stale, and
   withheld reserved block sets.
3. The cumulative main-chain length rate `cumulativeMainChainBlocks / t` converges almost surely
   and in expectation to `4`.
4. The coupled two-stage cumulative reward rates `cumulativePoolReward / t` converge almost surely
   and in expectation to `685 / 256` for `.honest`, `585 / 512` for `.dishonest 0`, and
   `549 / 512` for `.dishonest 1`. -/
theorem threePoolEthereum_joint_nonvacuity :
    (0 < winProb threePoolMeasure threePoolStationaryRound .honest ∧
      winProb threePoolMeasure threePoolStationaryRound .honest < 1 ∧
      0 < winProb threePoolMeasure threePoolStationaryRound (.dishonest 0) ∧
      winProb threePoolMeasure threePoolStationaryRound (.dishonest 0) < 1 ∧
      0 < winProb threePoolMeasure threePoolStationaryRound (.dishonest 1) ∧
      winProb threePoolMeasure threePoolStationaryRound (.dishonest 1) < 1 ∧
      winProb threePoolMeasure threePoolStationaryRound .honest +
        ∑ i : Fin 2, winProb threePoolMeasure threePoolStationaryRound (.dishonest i) = 1) ∧
    (0 < uncleJointProb threePoolMeasure threePoolStationaryRound .honest (.dishonest 0) ∧
      0 < uncleJointProb threePoolMeasure threePoolStationaryRound .honest (.dishonest 1) ∧
      0 < uncleJointProb threePoolMeasure threePoolStationaryRound (.dishonest 0) .honest ∧
      0 < uncleJointProb threePoolMeasure threePoolStationaryRound (.dishonest 1) (.dishonest 0) ∧
      0 < nephewJointProb threePoolMeasure threePoolStationaryRound .honest .honest ∧
      0 < nephewJointProb threePoolMeasure threePoolStationaryRound .honest (.dishonest 0) ∧
      0 < nephewJointProb threePoolMeasure threePoolStationaryRound (.dishonest 0) (.dishonest 0) ∧
      0 < nephewJointProb threePoolMeasure threePoolStationaryRound (.dishonest 1) (.dishonest 0) ∧
      0 < nephewJointProb threePoolMeasure threePoolStationaryRound (.dishonest 1) (.dishonest 1)) ∧
    (roundHonestWin.regularBlocks.Nonempty ∧ roundHonestWin.orphanBlocks.Nonempty ∧
      roundHonestWin.uncleBlocks.Nonempty ∧ roundHonestWin.staleBlocks.Nonempty ∧
      roundDishonest0Win.reservedNephewBlock.isSome ∧
      (roundDishonest0Win.tree.treeBlocks \ roundDishonest0Win.observableBlocks).Nonempty) ∧
    ((∀ᵐ ω ∂threePoolMeasure, Tendsto (fun t : ℝ≥0 ↦
        cumulativeMainChainBlocks threePoolWait threePoolCoupledRound t ω / (t : ℝ))
        atTop (𝓝 (4 : ℝ))) ∧
      Tendsto (fun t : ℝ≥0 ↦ (∫ ω,
        cumulativeMainChainBlocks threePoolWait threePoolCoupledRound t ω ∂threePoolMeasure) /
        (t : ℝ)) atTop (𝓝 (4 : ℝ))) ∧
    ((∀ᵐ ω ∂threePoolMeasure, Tendsto (fun t : ℝ≥0 ↦
        cumulativePoolReward threePoolWait threePoolCoupledRound .honest t ω / (t : ℝ))
        atTop (𝓝 (685 / 256 : ℝ))) ∧
      Tendsto (fun t : ℝ≥0 ↦ (∫ ω,
        cumulativePoolReward threePoolWait threePoolCoupledRound .honest t ω ∂threePoolMeasure) /
        (t : ℝ)) atTop (𝓝 (685 / 256 : ℝ)) ∧
      (∀ᵐ ω ∂threePoolMeasure, Tendsto (fun t : ℝ≥0 ↦
        cumulativePoolReward threePoolWait threePoolCoupledRound (.dishonest 0) t ω / (t : ℝ))
        atTop (𝓝 (585 / 512 : ℝ))) ∧
      Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cumulativePoolReward threePoolWait threePoolCoupledRound
          (.dishonest 0) t ω ∂threePoolMeasure) / (t : ℝ)) atTop (𝓝 (585 / 512 : ℝ)) ∧
      (∀ᵐ ω ∂threePoolMeasure, Tendsto (fun t : ℝ≥0 ↦
        cumulativePoolReward threePoolWait threePoolCoupledRound (.dishonest 1) t ω / (t : ℝ))
        atTop (𝓝 (549 / 512 : ℝ))) ∧
      Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cumulativePoolReward threePoolWait threePoolCoupledRound
          (.dishonest 1) t ω ∂threePoolMeasure) / (t : ℝ)) atTop (𝓝 (549 / 512 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [univ_fin_two, Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
      Finset.sum_singleton]
    simp only [eval_winProb]
    simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num
  · simp only [eval_uncleJointProb, eval_nephewJointProb]
    simp [nineAtomSum, evalCoupledPair, innovAtom0, innovAtom1, innovAtom2]; norm_num
  · exact ⟨roundHonestWin_regularBlocks_nonempty, roundHonestWin_orphanBlocks_nonempty,
      roundHonestWin_uncleBlocks_nonempty, roundHonestWin_staleBlocks_nonempty,
      by rw [roundDishonest0Win_reservedNephewBlock]; rfl,
      roundDishonest0Win_withheldBlocks_nonempty⟩
  · refine ⟨?_, ?_⟩
    · simpa only [cumulativeMainChainBlocks_apply] using
        threePool_ae_limit (fun x ↦ (x.round.mainChainLen : ℝ)) integral_mainChainLen_threePool
    · simpa only [cumulativeMainChainBlocks_apply] using threePool_integral_limit
        (fun x ↦ (x.round.mainChainLen : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
        integral_mainChainLen_threePool
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [cumulativePoolReward_apply] using threePool_ae_limit
        (fun x ↦ x.poolTotalReward .honest) integral_poolTotalReward_honest_threePool
    · simpa only [cumulativePoolReward_apply] using threePool_integral_limit
        (fun x ↦ x.poolTotalReward .honest) (fun x ↦ x.poolTotalReward_nonneg _)
        integral_poolTotalReward_honest_threePool
    · simpa only [cumulativePoolReward_apply] using threePool_ae_limit
        (fun x ↦ x.poolTotalReward (.dishonest 0)) integral_poolTotalReward_zero_threePool
    · simpa only [cumulativePoolReward_apply] using threePool_integral_limit
        (fun x ↦ x.poolTotalReward (.dishonest 0)) (fun x ↦ x.poolTotalReward_nonneg _)
        integral_poolTotalReward_zero_threePool
    · simpa only [cumulativePoolReward_apply] using threePool_ae_limit
        (fun x ↦ x.poolTotalReward (.dishonest 1)) integral_poolTotalReward_one_threePool
    · simpa only [cumulativePoolReward_apply] using threePool_integral_limit
        (fun x ↦ x.poolTotalReward (.dishonest 1)) (fun x ↦ x.poolTotalReward_nonneg _)
        integral_poolTotalReward_one_threePool

end Papers.arxiv_2201_10087
