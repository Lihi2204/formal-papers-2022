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

public import Papers.arxiv_2201_10087.LargeNumbers

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Average Reward Allocation and Long-Term Reward Rates Among Mining Pools

This module formalizes Sections 8 and 9 of Quan-Lin Li, Yan-Xia Chang, and Chi Zhang,
*"Tree Representation, Growth Rate of Blockchain and Reward Allocation in Ethereum with Multiple
Mining Pools"* (`arXiv:2201.10087v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.10087».MiningRound.poolNephewReward`,
  `Papers.«arxiv-2201.10087».MiningRound.poolTotalReward`: single-round nephew reference reward and
  total block reward (regular + uncle + nephew) allocated to each mining pool, together with the
  five closed-form case formulas of Section 8 (`poolTotalReward_honest_of_honest`,
  `poolTotalReward_dishonest_of_honest`, `poolTotalReward_winner_of_dishonest`,
  `poolTotalReward_honest_of_dishonest`, `poolTotalReward_other_of_dishonest`).
- `Papers.«arxiv-2201.10087».condUncleReward`, `Papers.«arxiv-2201.10087».condNephewReward`,
  `Papers.«arxiv-2201.10087».condUncleRewardGivenUncle`,
  `Papers.«arxiv-2201.10087».condNephewRewardGivenNephew`: conditional expected uncle and nephew
  rewards given the winning pool (`winner = w`) and given the joint uncle/nephew occurrence, linked
  by `winProb_mul_condUncleReward_eq` and `winProb_mul_condNephewReward_eq`.
- `Papers.«arxiv-2201.10087».expected_honest_poolTotalReward_eq`,
  `Papers.«arxiv-2201.10087».expected_dishonest_poolTotalReward_eq`,
  `Papers.«arxiv-2201.10087».expected_honest_poolTotalReward_eq_jointProb`,
  `Papers.«arxiv-2201.10087».expected_dishonest_poolTotalReward_eq_jointProb`: single-round total
  expectation decompositions in both winner-conditioned and joint-probability forms.
- `Papers.«arxiv-2201.10087».ae_tendsto_poolTotalReward_avg`,
  `Papers.«arxiv-2201.10087».ae_tendsto_honest_poolTotalReward_avg`,
  `Papers.«arxiv-2201.10087».ae_tendsto_dishonest_poolTotalReward_avg`: Section 8 Theorem 6 and its
  winning-subsequence proof steps.
- `Papers.«arxiv-2201.10087».cumulativePoolReward`,
  `Papers.«arxiv-2201.10087».ae_tendsto_honest_cumulativePoolReward_div`,
  `Papers.«arxiv-2201.10087».tendsto_integral_honest_cumulativePoolReward_div`,
  `Papers.«arxiv-2201.10087».ae_tendsto_dishonest_cumulativePoolReward_div`,
  `Papers.«arxiv-2201.10087».tendsto_integral_dishonest_cumulativePoolReward_div`: Section 9
  Theorem 7 Equations `(equ-3)`, `(equ-4)`, `(equ-5)`, and `(equ-6)`.

## Source correspondence

- `LiC-Tree-2022-0130.tex`, `\label{Sec-8:reward}` (lines 1276–1660): Case one (i)–(ii)
  (lines 1300–1372), Case two (i)–(iii) (lines 1374–1511), and Theorem 6 with its Case one / Case
  two proof (lines 1529–1659).
- `LiC-Tree-2022-0130.tex`, `\label{Sec-9:rewardrate}` (lines 1661–1782): Theorem 7 Equations
  `(equ-3)`, `(equ-4)`, `(equ-5)`, and `(equ-6)` (`\label{equ-3}`–`\label{equ-6}`).

## Formalization notes

In the `where`-clause of Section 9 Theorem 7 (`LiC-Tree-2022-0130.tex`, lines 1716–1737), the
displayed formulas for `E[R_H^{(1)}]` and `E[R_\zeta^{(1)}]` multiply the unconditional joint
probabilities `q_{w,p}^{(U)} = \lim_{N \to \infty} N_{w,p}^{(U)} / N` and
`q_{w,p}^{(N)} = \lim_{N \to \infty} N_{w,p}^{(N)} / N` from Theorem 3 inside `p_w ( ... )`, which
double-counts the winning probability `p_w` relative to Theorem 6 (lines 1653–1657). Both exact
repaired representations—`p_w * condUncleReward` / `p_w * condNephewReward` (matching Theorem 6)
and `uncleJointProb * condUncleRewardGivenUncle` / `nephewJointProb * condNephewRewardGivenNephew`
(using Theorem 3's joint probabilities)—are proved below; see
`README.md#formalization-notes` and `Papers/arxiv-2201.10087/Errata.lean`.
-/

public section

namespace Papers.arxiv_2201_10087

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-! ### Single-round two-stage reward allocation (Section 8, Case one and Case two) -/

section SingleRoundRewards

variable {m : ℕ}

/-- Nephew reference reward earned by pool `p` in round `x`: `prevUncleCount / 32` if `p` mined
the opening nephew block (`x.nephewMiner = p`), and `0` otherwise. -/
noncomputable def MiningRound.poolNephewReward (x : MiningRound m) (p : MiningPool m) : ℝ :=
  if x.nephewMiner = p then nephewReferenceReward x.prevUncleCount else 0

theorem MiningRound.poolNephewReward_def (x : MiningRound m) :
    x.poolNephewReward =
      fun p ↦ if x.nephewMiner = p then nephewReferenceReward x.prevUncleCount else 0 := by rfl

@[simp]
theorem MiningRound.poolNephewReward_apply (x : MiningRound m) (p : MiningPool m) :
    x.poolNephewReward p =
      if x.nephewMiner = p then nephewReferenceReward x.prevUncleCount else 0 := by rfl

theorem MiningRound.poolNephewReward_eq_ite_div (x : MiningRound m) (p : MiningPool m) :
    x.poolNephewReward p =
      if x.nephewMiner = p then (x.prevUncleCount : ℝ) / 32 else 0 := by
  rw [MiningRound.poolNephewReward_apply, nephewReferenceReward_apply]

theorem MiningRound.poolNephewReward_nonneg (x : MiningRound m) (p : MiningPool m) :
    0 ≤ x.poolNephewReward p := by
  rw [MiningRound.poolNephewReward_apply]
  split_ifs
  · exact nephewReferenceReward_nonneg _
  · exact le_rfl

theorem MiningRound.poolNephewReward_le (x : MiningRound m) (p : MiningPool m) :
    x.poolNephewReward p ≤ (x.prevUncleCount : ℝ) / 32 := by
  rw [x.poolNephewReward_eq_ite_div]
  split_ifs
  · exact le_rfl
  · positivity

theorem MiningRound.sum_poolNephewReward (x : MiningRound m) :
    (∑ p : MiningPool m, x.poolNephewReward p) = (x.prevUncleCount : ℝ) / 32 := by
  simp [MiningRound.poolNephewReward_apply, Finset.sum_ite_eq]

/-- Total block reward (regular main-chain blocks plus uncle block reward plus opening nephew
reference reward) earned by mining pool `p` in round `x`. -/
noncomputable def MiningRound.poolTotalReward (x : MiningRound m) (p : MiningPool m) : ℝ :=
  (x.round.regularBlockReward p : ℝ) + x.round.poolUncleReward p + x.poolNephewReward p

theorem MiningRound.poolTotalReward_def (x : MiningRound m) :
    x.poolTotalReward = fun p ↦
      (x.round.regularBlockReward p : ℝ) + x.round.poolUncleReward p + x.poolNephewReward p := by
  rfl

@[simp]
theorem MiningRound.poolTotalReward_apply (x : MiningRound m) (p : MiningPool m) :
    x.poolTotalReward p =
      (x.round.regularBlockReward p : ℝ) + x.round.poolUncleReward p + x.poolNephewReward p := by
  rfl

theorem MiningRound.poolTotalReward_nonneg (x : MiningRound m) (p : MiningPool m) :
    0 ≤ x.poolTotalReward p := by
  rw [MiningRound.poolTotalReward_apply]
  exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (x.round.poolUncleReward_nonneg p))
    (x.poolNephewReward_nonneg p)

theorem MiningRound.regularBlockReward_le_poolTotalReward (x : MiningRound m)
    (p : MiningPool m) : (x.round.regularBlockReward p : ℝ) ≤ x.poolTotalReward p := by
  rw [MiningRound.poolTotalReward_apply]
  have hu := x.round.poolUncleReward_nonneg p
  have hn := x.poolNephewReward_nonneg p
  linarith

theorem MiningRound.poolUncleReward_le_poolTotalReward (x : MiningRound m) (p : MiningPool m) :
    x.round.poolUncleReward p ≤ x.poolTotalReward p := by
  rw [MiningRound.poolTotalReward_apply]
  have hr : (0 : ℝ) ≤ (x.round.regularBlockReward p : ℝ) := Nat.cast_nonneg _
  have hn := x.poolNephewReward_nonneg p
  linarith

theorem MiningRound.poolNephewReward_le_poolTotalReward (x : MiningRound m) (p : MiningPool m) :
    x.poolNephewReward p ≤ x.poolTotalReward p := by
  rw [MiningRound.poolTotalReward_apply]
  have hr : (0 : ℝ) ≤ (x.round.regularBlockReward p : ℝ) := Nat.cast_nonneg _
  have hu := x.round.poolUncleReward_nonneg p
  linarith

/-- When the honest mining pool sets up the main chain, its total reward equals its main-chain
length `honestLen` plus its nephew reference reward. -/
theorem MiningRound.poolTotalReward_honest_of_honest (x : MiningRound m)
    (hw : x.round.winner = .honest) :
    x.poolTotalReward .honest = (x.round.tree.honestLen : ℝ) + x.poolNephewReward .honest := by
  have hu : x.round.poolUncleReward .honest = 0 :=
    hw ▸ x.round.poolUncleReward_winner_eq_zero
  rw [MiningRound.poolTotalReward_apply, x.round.regularBlockReward_honest_of_honest hw, hu,
    add_zero]

/-- When the honest mining pool sets up the main chain, dishonest pool `i` earns only its uncle
block reward and its nephew reference reward. -/
theorem MiningRound.poolTotalReward_dishonest_of_honest (x : MiningRound m)
    (hw : x.round.winner = .honest) (i : Fin m) :
    x.poolTotalReward (.dishonest i) =
      x.round.poolUncleReward (.dishonest i) + x.poolNephewReward (.dishonest i) := by
  rw [MiningRound.poolTotalReward_apply, x.round.regularBlockReward_dishonest_of_honest hw i,
    Nat.cast_zero, zero_add]

/-- When dishonest pool `ζ` sets up the main chain, its total reward equals its pegged dishonest
block count `peggedDishonest` plus its nephew reference reward. -/
theorem MiningRound.poolTotalReward_winner_of_dishonest (x : MiningRound m) {ζ : Fin m}
    (hw : x.round.winner = .dishonest ζ) :
    x.poolTotalReward (.dishonest ζ) =
      (x.round.peggedDishonest : ℝ) + x.poolNephewReward (.dishonest ζ) := by
  have hu : x.round.poolUncleReward (.dishonest ζ) = 0 :=
    hw ▸ x.round.poolUncleReward_winner_eq_zero
  simp [MiningRound.poolTotalReward_apply,
    x.round.regularBlockReward_dishonest_of_dishonest hw ζ, hu]

/-- When dishonest pool `ζ` sets up the main chain, the honest mining pool earns `forkPos ζ`
regular blocks before the fork plus its uncle block reward and nephew reference reward. -/
theorem MiningRound.poolTotalReward_honest_of_dishonest (x : MiningRound m) {ζ : Fin m}
    (hw : x.round.winner = .dishonest ζ) :
    x.poolTotalReward .honest =
      (x.round.tree.forkPos ζ : ℝ) + x.round.poolUncleReward .honest +
        x.poolNephewReward .honest := by
  rw [MiningRound.poolTotalReward_apply, x.round.regularBlockReward_honest_of_dishonest hw]

/-- When dishonest pool `ζ` sets up the main chain, every other dishonest pool `i ≠ ζ` earns only
its uncle block reward and its nephew reference reward. -/
theorem MiningRound.poolTotalReward_other_of_dishonest (x : MiningRound m) {ζ i : Fin m}
    (hw : x.round.winner = .dishonest ζ) (hi : i ≠ ζ) :
    x.poolTotalReward (.dishonest i) =
      x.round.poolUncleReward (.dishonest i) + x.poolNephewReward (.dishonest i) := by
  rw [MiningRound.poolTotalReward_apply, x.round.regularBlockReward_dishonest_of_dishonest hw i,
    ite_eq_right_iff.mpr fun h ↦ (hi h).elim, Nat.cast_zero, zero_add]

end SingleRoundRewards

/-! ### Conditional reward expectations and SLLN for pool rewards (Section 8, Theorem 6) -/

section ConditionalRewardsAndSLLN

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional expected uncle reward of pool `p` given that pool `w` sets up the main chain. -/
noncomputable def condUncleReward (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w p : MiningPool m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = w} (fun ω ↦ (R 0 ω).round.poolUncleReward p)

theorem condUncleReward_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condUncleReward P R = fun w p ↦
      condMean P {ω | (R 0 ω).round.winner = w}
        (fun ω ↦ (R 0 ω).round.poolUncleReward p) := by rfl

@[simp]
theorem condUncleReward_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) :
    condUncleReward P R w p =
      condMean P {ω | (R 0 ω).round.winner = w}
        (fun ω ↦ (R 0 ω).round.poolUncleReward p) := by rfl

/-- Conditional expected nephew reference reward of pool `p` given that pool `w` sets up the main
chain. -/
noncomputable def condNephewReward (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w p : MiningPool m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = w} (fun ω ↦ (R 0 ω).poolNephewReward p)

theorem condNephewReward_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condNephewReward P R = fun w p ↦
      condMean P {ω | (R 0 ω).round.winner = w} (fun ω ↦ (R 0 ω).poolNephewReward p) := by rfl

@[simp]
theorem condNephewReward_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w p : MiningPool m) :
    condNephewReward P R w p =
      condMean P {ω | (R 0 ω).round.winner = w} (fun ω ↦ (R 0 ω).poolNephewReward p) := by rfl

/-- Conditional expected uncle reward of pool `p` given the joint event that pool `w` wins the
main chain and pool `p` contributes an uncle block. -/
noncomputable def condUncleRewardGivenUncle (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w p : MiningPool m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = w ∧ ((R 0 ω).round.poolUncleBlock p).isSome}
    (fun ω ↦ (R 0 ω).round.poolUncleReward p)

theorem condUncleRewardGivenUncle_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condUncleRewardGivenUncle P R = fun w p ↦
      condMean P {ω | (R 0 ω).round.winner = w ∧ ((R 0 ω).round.poolUncleBlock p).isSome}
        (fun ω ↦ (R 0 ω).round.poolUncleReward p) := by rfl

@[simp]
theorem condUncleRewardGivenUncle_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w p : MiningPool m) :
    condUncleRewardGivenUncle P R w p =
      condMean P {ω | (R 0 ω).round.winner = w ∧ ((R 0 ω).round.poolUncleBlock p).isSome}
        (fun ω ↦ (R 0 ω).round.poolUncleReward p) := by rfl

/-- Conditional expected nephew reference reward of pool `p` given the joint event that pool `w`
wins the main chain and pool `p` mined the opening nephew block. -/
noncomputable def condNephewRewardGivenNephew (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w p : MiningPool m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = w ∧ (R 0 ω).nephewMiner = p}
    (fun ω ↦ (R 0 ω).poolNephewReward p)

theorem condNephewRewardGivenNephew_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condNephewRewardGivenNephew P R = fun w p ↦
      condMean P {ω | (R 0 ω).round.winner = w ∧ (R 0 ω).nephewMiner = p}
        (fun ω ↦ (R 0 ω).poolNephewReward p) := by rfl

@[simp]
theorem condNephewRewardGivenNephew_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w p : MiningPool m) :
    condNephewRewardGivenNephew P R w p =
      condMean P {ω | (R 0 ω).round.winner = w ∧ (R 0 ω).nephewMiner = p}
        (fun ω ↦ (R 0 ω).poolNephewReward p) := by rfl

private lemma nullMeasurableSet_miningRound {P : Measure Ω} {X : Ω → MiningRound m}
    (hX : AEMeasurable X P) (S : Set (MiningRound m)) : NullMeasurableSet (X ⁻¹' S) P :=
  (hX.measurable_mk (MeasurableSet.of_discrete (s := S))).nullMeasurableSet.congr
    (hX.ae_eq_mk.symm.mono fun _ hω ↦ by simp only [Set.mem_preimage, hω])

private lemma aemeasurable_miningRound {α : Type*} [MeasurableSpace α] {P : Measure Ω}
    {X : Ω → MiningRound m} (hX : AEMeasurable X P) (f : MiningRound m → α) :
    AEMeasurable (fun ω ↦ f (X ω)) P :=
  (Measurable.of_discrete (f := f)).comp_aemeasurable hX

private lemma integrable_of_le_miningRound {P : Measure Ω} {X : Ω → MiningRound m}
    (hX : AEMeasurable X P) {f g : MiningRound m → ℝ}
    (hg : Integrable (fun ω ↦ g (X ω)) P) (h0 : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) :
    Integrable (fun ω ↦ f (X ω)) P := by
  refine hg.mono' (aemeasurable_miningRound hX f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (h0 (X ω))]
  exact hle (X ω)

variable {P : Measure Ω} [IsProbabilityMeasure P] {R : ℕ → Ω → MiningRound m}

/-- Exact bridge identity between the winner-conditioned uncle reward mean and the
joint-occurrence-conditioned uncle reward mean. -/
theorem winProb_mul_condUncleReward_eq (hR0 : AEMeasurable (R 0) P) (w p : MiningPool m) :
    winProb P R w * condUncleReward P R w p =
      uncleJointProb P R w p * condUncleRewardGivenUncle P R w p := by
  have hAw : NullMeasurableSet {ω | (R 0 ω).round.winner = w} P :=
    nullMeasurableSet_miningRound hR0 {x | x.round.winner = w}
  rw [winProb_apply, condUncleReward_apply, uncleJointProb_apply,
    condUncleRewardGivenUncle_apply, mul_condMean_eq_setIntegral, mul_condMean_eq_setIntegral]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hAw (fun _ h ↦ h.1)
    (Filter.Eventually.of_forall fun ω hω ↦ ?_)
  have hnot : ¬ ((R 0 ω).round.poolUncleBlock p).isSome := fun hs ↦ hω.2 ⟨hω.1, hs⟩
  have hnone : (R 0 ω).round.poolUncleBlock p = none := Option.not_isSome_iff_eq_none.mp hnot
  rw [TerminatedRound.poolUncleReward_apply, hnone]

/-- Exact bridge identity between the winner-conditioned nephew reward mean and the
joint-occurrence-conditioned nephew reward mean. -/
theorem winProb_mul_condNephewReward_eq (hR0 : AEMeasurable (R 0) P) (w p : MiningPool m) :
    winProb P R w * condNephewReward P R w p =
      nephewJointProb P R w p * condNephewRewardGivenNephew P R w p := by
  have hAw : NullMeasurableSet {ω | (R 0 ω).round.winner = w} P :=
    nullMeasurableSet_miningRound hR0 {x | x.round.winner = w}
  rw [winProb_apply, condNephewReward_apply, nephewJointProb_apply,
    condNephewRewardGivenNephew_apply, mul_condMean_eq_setIntegral, mul_condMean_eq_setIntegral]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hAw (fun _ h ↦ h.1)
    (Filter.Eventually.of_forall fun ω hω ↦ ?_)
  have hne : (R 0 ω).nephewMiner ≠ p := fun hp ↦ hω.2 ⟨hω.1, hp⟩
  rw [MiningRound.poolNephewReward_apply, ite_eq_right_iff.mpr fun hp ↦ (hne hp).elim]

omit [IsProbabilityMeasure P] in
private lemma condMean_honest_poolTotalReward_of_honest (hR0 : AEMeasurable (R 0) P)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    condMean P {ω | (R 0 ω).round.winner = .honest}
        (fun ω ↦ (R 0 ω).poolTotalReward .honest) =
      condHonestLen P R + condNephewReward P R .honest .honest := by
  let AH : Set Ω := {ω | (R 0 ω).round.winner = .honest}
  have hAH : NullMeasurableSet AH P :=
    nullMeasurableSet_miningRound hR0 {x | x.round.winner = .honest}
  have hR0_AH : AEMeasurable (R 0) (P.restrict AH) := hR0.mono_measure Measure.restrict_le_self
  have heq : condMean P AH (fun ω ↦ (R 0 ω).poolTotalReward .honest) =
      condMean P AH (fun ω ↦ ((R 0 ω).round.tree.honestLen : ℝ) +
        (R 0 ω).poolNephewReward .honest) :=
    condMean_eq_of_eqOn hAH fun ω hω ↦ (R 0 ω).poolTotalReward_honest_of_honest hω
  have hint_v : IntegrableOn (fun ω ↦ ((R 0 ω).round.tree.honestLen : ℝ)) AH P := by
    refine hint.integrableOn.mono'
      (aemeasurable_miningRound hR0_AH
        (fun x ↦ (x.round.tree.honestLen : ℝ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem₀ hAH] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), (R 0 ω).poolTotalReward_honest_of_honest hω]
    linarith [(R 0 ω).poolNephewReward_nonneg .honest]
  have hint_n : IntegrableOn (fun ω ↦ (R 0 ω).poolNephewReward .honest) AH P :=
    (integrable_of_le_miningRound hR0 hint (fun x ↦ x.poolNephewReward_nonneg .honest)
      (fun x ↦ x.poolNephewReward_le_poolTotalReward .honest)).integrableOn
  rw [heq, condMean_add hint_v hint_n, condHonestLen_apply, condNephewReward_apply]

omit [IsProbabilityMeasure P] in
private lemma condMean_honest_poolTotalReward_of_dishonest (hR0 : AEMeasurable (R 0) P)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) (ζ : Fin m) :
    condMean P {ω | (R 0 ω).round.winner = .dishonest ζ}
        (fun ω ↦ (R 0 ω).poolTotalReward .honest) =
      condForkPos P R ζ + condUncleReward P R (.dishonest ζ) .honest +
        condNephewReward P R (.dishonest ζ) .honest := by
  let Aζ : Set Ω := {ω | (R 0 ω).round.winner = .dishonest ζ}
  have hAζ : NullMeasurableSet Aζ P :=
    nullMeasurableSet_miningRound hR0 {x | x.round.winner = .dishonest ζ}
  have hR0_Aζ : AEMeasurable (R 0) (P.restrict Aζ) := hR0.mono_measure Measure.restrict_le_self
  have heq : condMean P Aζ (fun ω ↦ (R 0 ω).poolTotalReward .honest) =
      condMean P Aζ (fun ω ↦ (((R 0 ω).round.tree.forkPos ζ : ℝ) +
        (R 0 ω).round.poolUncleReward .honest) + (R 0 ω).poolNephewReward .honest) :=
    condMean_eq_of_eqOn hAζ fun ω hω ↦ (R 0 ω).poolTotalReward_honest_of_dishonest hω
  have hint_k : IntegrableOn (fun ω ↦ ((R 0 ω).round.tree.forkPos ζ : ℝ)) Aζ P := by
    refine hint.integrableOn.mono'
      (aemeasurable_miningRound hR0_Aζ
        (fun x ↦ (x.round.tree.forkPos ζ : ℝ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem₀ hAζ] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), (R 0 ω).poolTotalReward_honest_of_dishonest hω]
    linarith [(R 0 ω).round.poolUncleReward_nonneg .honest,
      (R 0 ω).poolNephewReward_nonneg .honest]
  have hint_u : IntegrableOn (fun ω ↦ (R 0 ω).round.poolUncleReward .honest) Aζ P :=
    (integrable_of_le_miningRound hR0 hint (fun x ↦ x.round.poolUncleReward_nonneg .honest)
      (fun x ↦ x.poolUncleReward_le_poolTotalReward .honest)).integrableOn
  have hint_ku : IntegrableOn (fun ω ↦ ((R 0 ω).round.tree.forkPos ζ : ℝ) +
      (R 0 ω).round.poolUncleReward .honest) Aζ P := hint_k.add hint_u
  have hint_n : IntegrableOn (fun ω ↦ (R 0 ω).poolNephewReward .honest) Aζ P :=
    (integrable_of_le_miningRound hR0 hint (fun x ↦ x.poolNephewReward_nonneg .honest)
      (fun x ↦ x.poolNephewReward_le_poolTotalReward .honest)).integrableOn
  rw [heq, condMean_add hint_ku hint_n, condMean_add hint_k hint_u,
    condForkPos_apply, condUncleReward_apply, condNephewReward_apply]

omit [IsProbabilityMeasure P] in
private lemma condMean_dishonest_poolTotalReward_of_winner (hR0 : AEMeasurable (R 0) P)
    {ζ : Fin m} (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    condMean P {ω | (R 0 ω).round.winner = .dishonest ζ}
        (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) =
      condPeggedDishonest P R ζ + condNephewReward P R (.dishonest ζ) (.dishonest ζ) := by
  let Aζ : Set Ω := {ω | (R 0 ω).round.winner = .dishonest ζ}
  have hAζ : NullMeasurableSet Aζ P :=
    nullMeasurableSet_miningRound hR0 {x | x.round.winner = .dishonest ζ}
  have hR0_Aζ : AEMeasurable (R 0) (P.restrict Aζ) := hR0.mono_measure Measure.restrict_le_self
  have heq : condMean P Aζ (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) =
      condMean P Aζ (fun ω ↦ ((R 0 ω).round.peggedDishonest : ℝ) +
        (R 0 ω).poolNephewReward (.dishonest ζ)) :=
    condMean_eq_of_eqOn hAζ fun ω hω ↦ (R 0 ω).poolTotalReward_winner_of_dishonest hω
  have hint_p : IntegrableOn (fun ω ↦ ((R 0 ω).round.peggedDishonest : ℝ)) Aζ P := by
    refine hint.integrableOn.mono'
      (aemeasurable_miningRound hR0_Aζ
        (fun x ↦ (x.round.peggedDishonest : ℝ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem₀ hAζ] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      (R 0 ω).poolTotalReward_winner_of_dishonest hω]
    linarith [(R 0 ω).poolNephewReward_nonneg (.dishonest ζ)]
  have hint_n : IntegrableOn (fun ω ↦ (R 0 ω).poolNephewReward (.dishonest ζ)) Aζ P :=
    (integrable_of_le_miningRound hR0 hint
      (fun x ↦ x.poolNephewReward_nonneg (.dishonest ζ))
      (fun x ↦ x.poolNephewReward_le_poolTotalReward (.dishonest ζ))).integrableOn
  rw [heq, condMean_add hint_p hint_n, condPeggedDishonest_apply, condNephewReward_apply]

omit [IsProbabilityMeasure P] in
private lemma condMean_dishonest_poolTotalReward_of_honest (hR0 : AEMeasurable (R 0) P)
    {ζ : Fin m} (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    condMean P {ω | (R 0 ω).round.winner = .honest}
        (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) =
      condUncleReward P R .honest (.dishonest ζ) +
        condNephewReward P R .honest (.dishonest ζ) := by
  let AH : Set Ω := {ω | (R 0 ω).round.winner = .honest}
  have hAH : NullMeasurableSet AH P :=
    nullMeasurableSet_miningRound hR0 {x | x.round.winner = .honest}
  have heq : condMean P AH (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) =
      condMean P AH (fun ω ↦ (R 0 ω).round.poolUncleReward (.dishonest ζ) +
        (R 0 ω).poolNephewReward (.dishonest ζ)) :=
    condMean_eq_of_eqOn hAH fun ω hω ↦ (R 0 ω).poolTotalReward_dishonest_of_honest hω ζ
  have hint_u : IntegrableOn (fun ω ↦ (R 0 ω).round.poolUncleReward (.dishonest ζ)) AH P :=
    (integrable_of_le_miningRound hR0 hint
      (fun x ↦ x.round.poolUncleReward_nonneg (.dishonest ζ))
      (fun x ↦ x.poolUncleReward_le_poolTotalReward (.dishonest ζ))).integrableOn
  have hint_n : IntegrableOn (fun ω ↦ (R 0 ω).poolNephewReward (.dishonest ζ)) AH P :=
    (integrable_of_le_miningRound hR0 hint
      (fun x ↦ x.poolNephewReward_nonneg (.dishonest ζ))
      (fun x ↦ x.poolNephewReward_le_poolTotalReward (.dishonest ζ))).integrableOn
  rw [heq, condMean_add hint_u hint_n, condUncleReward_apply, condNephewReward_apply]

omit [IsProbabilityMeasure P] in
private lemma condMean_dishonest_poolTotalReward_of_other (hR0 : AEMeasurable (R 0) P)
    {ζ k : Fin m} (hζk : ζ ≠ k)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    condMean P {ω | (R 0 ω).round.winner = .dishonest k}
        (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) =
      condUncleReward P R (.dishonest k) (.dishonest ζ) +
        condNephewReward P R (.dishonest k) (.dishonest ζ) := by
  let Ak : Set Ω := {ω | (R 0 ω).round.winner = .dishonest k}
  have hAk : NullMeasurableSet Ak P :=
    nullMeasurableSet_miningRound hR0 {x | x.round.winner = .dishonest k}
  have heq : condMean P Ak (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) =
      condMean P Ak (fun ω ↦ (R 0 ω).round.poolUncleReward (.dishonest ζ) +
        (R 0 ω).poolNephewReward (.dishonest ζ)) :=
    condMean_eq_of_eqOn hAk fun ω hω ↦ (R 0 ω).poolTotalReward_other_of_dishonest hω hζk
  have hint_u : IntegrableOn (fun ω ↦ (R 0 ω).round.poolUncleReward (.dishonest ζ)) Ak P :=
    (integrable_of_le_miningRound hR0 hint
      (fun x ↦ x.round.poolUncleReward_nonneg (.dishonest ζ))
      (fun x ↦ x.poolUncleReward_le_poolTotalReward (.dishonest ζ))).integrableOn
  have hint_n : IntegrableOn (fun ω ↦ (R 0 ω).poolNephewReward (.dishonest ζ)) Ak P :=
    (integrable_of_le_miningRound hR0 hint
      (fun x ↦ x.poolNephewReward_nonneg (.dishonest ζ))
      (fun x ↦ x.poolNephewReward_le_poolTotalReward (.dishonest ζ))).integrableOn
  rw [heq, condMean_add hint_u hint_n, condUncleReward_apply, condNephewReward_apply]

/-- Expected single-round total reward of the honest mining pool decomposed by the winning pool
of the round. -/
theorem expected_honest_poolTotalReward_eq (hR0 : AEMeasurable (R 0) P)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    ∫ ω, (R 0 ω).poolTotalReward .honest ∂P =
      winProb P R .honest * (condHonestLen P R + condNephewReward P R .honest .honest) +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) *
          (condForkPos P R ζ + condUncleReward P R (.dishonest ζ) .honest +
            condNephewReward P R (.dishonest ζ) .honest) := by
  have hW := aemeasurable_miningRound hR0 (fun x ↦ x.round.winner)
  rw [integral_eq_sum_miningPool_condMean_of_aemeasurable hint hW, ← winProb_apply,
    condMean_honest_poolTotalReward_of_honest hR0 hint]
  congr 1
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [← winProb_apply, condMean_honest_poolTotalReward_of_dishonest hR0 hint ζ]

/-- Expected single-round total reward of dishonest pool `ζ` decomposed into rounds won by `ζ`,
rounds won by the honest pool, and rounds won by another dishonest pool `k ≠ ζ`. -/
theorem expected_dishonest_poolTotalReward_eq (hR0 : AEMeasurable (R 0) P) (ζ : Fin m)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    ∫ ω, (R 0 ω).poolTotalReward (.dishonest ζ) ∂P =
      winProb P R (.dishonest ζ) *
          (condPeggedDishonest P R ζ +
            condNephewReward P R (.dishonest ζ) (.dishonest ζ)) +
        winProb P R .honest *
          (condUncleReward P R .honest (.dishonest ζ) +
            condNephewReward P R .honest (.dishonest ζ)) +
        ∑ k ∈ Finset.univ.erase ζ,
          winProb P R (.dishonest k) *
            (condUncleReward P R (.dishonest k) (.dishonest ζ) +
              condNephewReward P R (.dishonest k) (.dishonest ζ)) := by
  have hW := aemeasurable_miningRound hR0 (fun x ↦ x.round.winner)
  rw [integral_eq_sum_miningPool_condMean_of_aemeasurable hint hW, ← winProb_apply,
    condMean_dishonest_poolTotalReward_of_honest hR0 hint,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ζ), ← winProb_apply,
    condMean_dishonest_poolTotalReward_of_winner hR0 hint]
  have hrest :
      (∑ k ∈ Finset.univ.erase ζ,
          P.real {ω | (R 0 ω).round.winner = .dishonest k} *
            condMean P {ω | (R 0 ω).round.winner = .dishonest k}
              (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ))) =
        ∑ k ∈ Finset.univ.erase ζ,
          winProb P R (.dishonest k) *
            (condUncleReward P R (.dishonest k) (.dishonest ζ) +
              condNephewReward P R (.dishonest k) (.dishonest ζ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hζk : ζ ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [← winProb_apply, condMean_dishonest_poolTotalReward_of_other hR0 hζk hint]
  rw [hrest]
  ring

/-- Expected single-round total reward of the honest mining pool expressed via unconditional
nephew and uncle joint probabilities. -/
theorem expected_honest_poolTotalReward_eq_jointProb (hR0 : AEMeasurable (R 0) P)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    ∫ ω, (R 0 ω).poolTotalReward .honest ∂P =
      winProb P R .honest * condHonestLen P R +
        nephewJointProb P R .honest .honest *
          condNephewRewardGivenNephew P R .honest .honest +
        ∑ ζ : Fin m,
          (winProb P R (.dishonest ζ) * condForkPos P R ζ +
            uncleJointProb P R (.dishonest ζ) .honest *
              condUncleRewardGivenUncle P R (.dishonest ζ) .honest +
            nephewJointProb P R (.dishonest ζ) .honest *
              condNephewRewardGivenNephew P R (.dishonest ζ) .honest) := by
  rw [expected_honest_poolTotalReward_eq hR0 hint, mul_add,
    winProb_mul_condNephewReward_eq hR0 .honest .honest]
  congr 1
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [mul_add, mul_add, winProb_mul_condUncleReward_eq hR0 (.dishonest ζ) .honest,
    winProb_mul_condNephewReward_eq hR0 (.dishonest ζ) .honest]

/-- Expected single-round total reward of dishonest pool `ζ` expressed via unconditional nephew
and uncle joint probabilities. -/
theorem expected_dishonest_poolTotalReward_eq_jointProb (hR0 : AEMeasurable (R 0) P)
    (ζ : Fin m) (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    ∫ ω, (R 0 ω).poolTotalReward (.dishonest ζ) ∂P =
      winProb P R (.dishonest ζ) * condPeggedDishonest P R ζ +
        nephewJointProb P R (.dishonest ζ) (.dishonest ζ) *
          condNephewRewardGivenNephew P R (.dishonest ζ) (.dishonest ζ) +
        (uncleJointProb P R .honest (.dishonest ζ) *
            condUncleRewardGivenUncle P R .honest (.dishonest ζ) +
          nephewJointProb P R .honest (.dishonest ζ) *
            condNephewRewardGivenNephew P R .honest (.dishonest ζ)) +
        ∑ k ∈ Finset.univ.erase ζ,
          (uncleJointProb P R (.dishonest k) (.dishonest ζ) *
              condUncleRewardGivenUncle P R (.dishonest k) (.dishonest ζ) +
            nephewJointProb P R (.dishonest k) (.dishonest ζ) *
              condNephewRewardGivenNephew P R (.dishonest k) (.dishonest ζ)) := by
  rw [expected_dishonest_poolTotalReward_eq hR0 ζ hint, mul_add,
    winProb_mul_condNephewReward_eq hR0 (.dishonest ζ) (.dishonest ζ), mul_add,
    winProb_mul_condUncleReward_eq hR0 .honest (.dishonest ζ),
    winProb_mul_condNephewReward_eq hR0 .honest (.dishonest ζ)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, winProb_mul_condUncleReward_eq hR0 (.dishonest k) (.dishonest ζ),
    winProb_mul_condNephewReward_eq hR0 (.dishonest k) (.dishonest ζ)]

omit [IsProbabilityMeasure P] in
/-- Strong law of large numbers for the `N`-round sample average of pool `p`'s total reward. -/
theorem ae_tendsto_poolTotalReward_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (p : MiningPool m)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward p) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, (R r ω).poolTotalReward p) / (N : ℝ)) atTop
      (𝓝 (∫ ω, (R 0 ω).poolTotalReward p ∂P)) :=
  ae_tendsto_miningRound_avg hindep hid (fun x ↦ x.poolTotalReward p) hint

/-- Winning-subsequence strong law for the honest pool's total reward along rounds won by the
honest pool. -/
theorem ae_tendsto_winSubseq_honest_poolTotalReward_of_honest
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (hp : winProb P R .honest ≠ 0)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ winSubseqSum R .honest (fun x ↦ x.poolTotalReward .honest) N ω /
        (winCount R .honest N ω : ℝ)) atTop
      (𝓝 (condHonestLen P R + condNephewReward P R .honest .honest)) := by
  rw [winProb_apply] at hp
  rw [← condMean_honest_poolTotalReward_of_honest (hid 0).aemeasurable_fst hint]
  exact ae_tendsto_winSubseqSum_div_winCount hindep hid hp (fun x ↦ x.poolTotalReward .honest) hint

/-- Winning-subsequence strong law for the honest pool's total reward along rounds won by
dishonest pool `ζ`. -/
theorem ae_tendsto_winSubseq_honest_poolTotalReward_of_dishonest
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {ζ : Fin m}
    (hp : winProb P R (.dishonest ζ) ≠ 0)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ winSubseqSum R (.dishonest ζ) (fun x ↦ x.poolTotalReward .honest) N ω /
        (winCount R (.dishonest ζ) N ω : ℝ)) atTop
      (𝓝 (condForkPos P R ζ + condUncleReward P R (.dishonest ζ) .honest +
        condNephewReward P R (.dishonest ζ) .honest)) := by
  rw [winProb_apply] at hp
  rw [← condMean_honest_poolTotalReward_of_dishonest (hid 0).aemeasurable_fst hint ζ]
  exact ae_tendsto_winSubseqSum_div_winCount hindep hid hp (fun x ↦ x.poolTotalReward .honest) hint

/-- Winning-subsequence strong law for dishonest pool `ζ`'s total reward along rounds won by `ζ`.
-/
theorem ae_tendsto_winSubseq_dishonest_poolTotalReward_of_winner
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {ζ : Fin m}
    (hp : winProb P R (.dishonest ζ) ≠ 0)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        winSubseqSum R (.dishonest ζ) (fun x ↦ x.poolTotalReward (.dishonest ζ)) N ω /
          (winCount R (.dishonest ζ) N ω : ℝ)) atTop
      (𝓝 (condPeggedDishonest P R ζ + condNephewReward P R (.dishonest ζ) (.dishonest ζ))) := by
  rw [winProb_apply] at hp
  rw [← condMean_dishonest_poolTotalReward_of_winner (hid 0).aemeasurable_fst hint]
  exact ae_tendsto_winSubseqSum_div_winCount hindep hid hp
    (fun x ↦ x.poolTotalReward (.dishonest ζ)) hint

/-- Winning-subsequence strong law for dishonest pool `ζ`'s total reward along rounds won by the
honest pool. -/
theorem ae_tendsto_winSubseq_dishonest_poolTotalReward_of_honest
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {ζ : Fin m} (hp : winProb P R .honest ≠ 0)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ winSubseqSum R .honest (fun x ↦ x.poolTotalReward (.dishonest ζ)) N ω /
        (winCount R .honest N ω : ℝ)) atTop
      (𝓝 (condUncleReward P R .honest (.dishonest ζ) +
        condNephewReward P R .honest (.dishonest ζ))) := by
  rw [winProb_apply] at hp
  rw [← condMean_dishonest_poolTotalReward_of_honest (hid 0).aemeasurable_fst hint]
  exact ae_tendsto_winSubseqSum_div_winCount hindep hid hp
    (fun x ↦ x.poolTotalReward (.dishonest ζ)) hint

/-- Winning-subsequence strong law for dishonest pool `ζ`'s total reward along rounds won by
another dishonest pool `k ≠ ζ`. -/
theorem ae_tendsto_winSubseq_dishonest_poolTotalReward_of_other
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {ζ k : Fin m} (hζk : ζ ≠ k)
    (hp : winProb P R (.dishonest k) ≠ 0)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ winSubseqSum R (.dishonest k) (fun x ↦ x.poolTotalReward (.dishonest ζ)) N ω /
        (winCount R (.dishonest k) N ω : ℝ)) atTop
      (𝓝 (condUncleReward P R (.dishonest k) (.dishonest ζ) +
        condNephewReward P R (.dishonest k) (.dishonest ζ))) := by
  rw [winProb_apply] at hp
  rw [← condMean_dishonest_poolTotalReward_of_other (hid 0).aemeasurable_fst hζk hint]
  exact ae_tendsto_winSubseqSum_div_winCount hindep hid hp
    (fun x ↦ x.poolTotalReward (.dishonest ζ)) hint

/-- Almost-sure convergence of the `N`-round average reward of the honest mining pool to its
explicit conditional-mean decomposition. -/
theorem ae_tendsto_honest_poolTotalReward_avg
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, (R r ω).poolTotalReward .honest) / (N : ℝ)) atTop
      (𝓝 (winProb P R .honest * (condHonestLen P R + condNephewReward P R .honest .honest) +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) *
          (condForkPos P R ζ + condUncleReward P R (.dishonest ζ) .honest +
            condNephewReward P R (.dishonest ζ) .honest))) := by
  rw [← expected_honest_poolTotalReward_eq (hid 0).aemeasurable_fst hint]
  exact ae_tendsto_poolTotalReward_avg hindep hid .honest hint

/-- Almost-sure convergence of the `N`-round average reward of dishonest pool `ζ` to its explicit
conditional-mean decomposition. -/
theorem ae_tendsto_dishonest_poolTotalReward_avg
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (ζ : Fin m)
    (hint : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        (∑ r ∈ Finset.range N, (R r ω).poolTotalReward (.dishonest ζ)) / (N : ℝ)) atTop
      (𝓝 (winProb P R (.dishonest ζ) *
            (condPeggedDishonest P R ζ +
              condNephewReward P R (.dishonest ζ) (.dishonest ζ)) +
          winProb P R .honest *
            (condUncleReward P R .honest (.dishonest ζ) +
              condNephewReward P R .honest (.dishonest ζ)) +
          ∑ k ∈ Finset.univ.erase ζ,
            winProb P R (.dishonest k) *
              (condUncleReward P R (.dishonest k) (.dishonest ζ) +
                condNephewReward P R (.dishonest k) (.dishonest ζ)))) := by
  rw [← expected_dishonest_poolTotalReward_eq (hid 0).aemeasurable_fst ζ hint]
  exact ae_tendsto_poolTotalReward_avg hindep hid (.dishonest ζ) hint

end ConditionalRewardsAndSLLN

/-! ### Long-term reward allocation rates via renewal-reward processes (Section 9, Theorem 7) -/

section LongTermRewardRates

variable {m : ℕ} {Ω : Type*}

/-- Cumulative reward allocated to mining pool `p` across all completed mining rounds up to time
`t : ℝ≥0`, defined on `TauCeti.Probability.completedRenewalReward`. -/
noncomputable def cumulativePoolReward (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) (t : ℝ≥0) (ω : Ω) : ℝ :=
  TauCeti.Probability.completedRenewalReward T (fun k ω ↦ (R k ω).poolTotalReward p) t ω

theorem cumulativePoolReward_def (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) :
    cumulativePoolReward T R p = fun t ω ↦
      TauCeti.Probability.completedRenewalReward T
        (fun k ω ↦ (R k ω).poolTotalReward p) t ω := by rfl

@[simp]
theorem cumulativePoolReward_apply (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) (t : ℝ≥0) (ω : Ω) :
    cumulativePoolReward T R p t ω =
      TauCeti.Probability.completedRenewalReward T
        (fun k ω ↦ (R k ω).poolTotalReward p) t ω := by rfl

variable [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → MiningRound m}

/-- Almost-sure long-run reward allocation rate `cumulativePoolReward T R p t ω / t` for any
mining pool `p : MiningPool m`. -/
theorem ae_tendsto_cumulativePoolReward_div [IsProbabilityMeasure P]
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (p : MiningPool m)
    (hintR : Integrable (fun ω ↦ (R 0 ω).poolTotalReward p) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ cumulativePoolReward T R p t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, (R 0 ω).poolTotalReward p ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have hφ : Measurable (fun x : MiningRound m ↦ x.poolTotalReward p) := Measurable.of_discrete
  exact TauCeti.Probability.ae_tendsto_completedRenewalReward_div hindepT hidT hzero hintT
    (fun i j hij ↦ (hindepR hij).comp hφ hφ) (fun k ↦ (hidR k).comp hφ) hintR

/-- Expected long-run reward allocation rate `(∫ ω, cumulativePoolReward T R p t ω ∂P) / t` for
any mining pool `p : MiningPool m` under mutually independent renewal cycles `(T k, R k)`. -/
theorem tendsto_integral_cumulativePoolReward_div
    (hT : ∀ k, Measurable (T k)) (hR : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (p : MiningPool m)
    (hintR : Integrable (fun ω ↦ (R 0 ω).poolTotalReward p) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cumulativePoolReward T R p t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, (R 0 ω).poolTotalReward p ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have hφ : Measurable (fun x : MiningRound m ↦ x.poolTotalReward p) := Measurable.of_discrete
  have hRew_meas : ∀ k, Measurable (fun ω ↦ (R k ω).poolTotalReward p) :=
    fun k ↦ hφ.comp (hR k)
  have hindepRew : iIndepFun (fun k ω ↦ (T k ω, (R k ω).poolTotalReward p)) P :=
    hindep.comp (fun _ q ↦ (q.1, q.2.poolTotalReward p))
      (fun _ ↦ measurable_fst.prodMk (hφ.comp measurable_snd))
  exact TauCeti.Probability.tendsto_integral_completedRenewalReward_div hT hRew_meas hindepRew
    hidT (fun k ↦ (hidR k).comp hφ) hzero hintT hintR
    (fun k ω ↦ (R k ω).poolTotalReward_nonneg p)

/-- Almost-sure long-run reward allocation rate of the honest mining pool. -/
theorem ae_tendsto_honest_cumulativePoolReward_div [IsProbabilityMeasure P]
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hintH : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ cumulativePoolReward T R .honest t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, (R 0 ω).poolTotalReward .honest ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) :=
  ae_tendsto_cumulativePoolReward_div hindepT hidT hzero hintT hindepR hidR .honest hintH

/-- Almost-sure long-run reward allocation rate of the honest mining pool with winner-conditioned
expected reward decomposition. -/
theorem ae_tendsto_honest_cumulativePoolReward_div_decomp [IsProbabilityMeasure P]
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hintH : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ cumulativePoolReward T R .honest t ω / (t : ℝ)) atTop
      (𝓝 ((winProb P R .honest *
              (condHonestLen P R + condNephewReward P R .honest .honest) +
            ∑ ζ : Fin m, winProb P R (.dishonest ζ) *
              (condForkPos P R ζ + condUncleReward P R (.dishonest ζ) .honest +
                condNephewReward P R (.dishonest ζ) .honest)) /
          (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  rw [← expected_honest_poolTotalReward_eq (hidR 0).aemeasurable_fst hintH]
  exact ae_tendsto_honest_cumulativePoolReward_div hindepT hidT hzero hintT hindepR hidR hintH

/-- Almost-sure long-run reward allocation rate of the honest mining pool with joint-probability
expected reward decomposition. -/
theorem ae_tendsto_honest_cumulativePoolReward_div_jointProb [IsProbabilityMeasure P]
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hintH : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ cumulativePoolReward T R .honest t ω / (t : ℝ)) atTop
      (𝓝 ((winProb P R .honest * condHonestLen P R +
            nephewJointProb P R .honest .honest *
              condNephewRewardGivenNephew P R .honest .honest +
            ∑ ζ : Fin m,
              (winProb P R (.dishonest ζ) * condForkPos P R ζ +
                uncleJointProb P R (.dishonest ζ) .honest *
                  condUncleRewardGivenUncle P R (.dishonest ζ) .honest +
                nephewJointProb P R (.dishonest ζ) .honest *
                  condNephewRewardGivenNephew P R (.dishonest ζ) .honest)) /
          (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  rw [← expected_honest_poolTotalReward_eq_jointProb (hidR 0).aemeasurable_fst hintH]
  exact ae_tendsto_honest_cumulativePoolReward_div hindepT hidT hzero hintT hindepR hidR hintH

/-- Expected long-run reward allocation rate of the honest mining pool. -/
theorem tendsto_integral_honest_cumulativePoolReward_div
    (hT : ∀ k, Measurable (T k)) (hR : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hintH : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cumulativePoolReward T R .honest t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, (R 0 ω).poolTotalReward .honest ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) :=
  tendsto_integral_cumulativePoolReward_div hT hR hindep hidT hidR hzero hintT .honest hintH

/-- Expected long-run reward allocation rate of the honest mining pool with winner-conditioned
expected reward decomposition. -/
theorem tendsto_integral_honest_cumulativePoolReward_div_decomp
    (hT : ∀ k, Measurable (T k)) (hR : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hintH : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cumulativePoolReward T R .honest t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((winProb P R .honest *
              (condHonestLen P R + condNephewReward P R .honest .honest) +
            ∑ ζ : Fin m, winProb P R (.dishonest ζ) *
              (condForkPos P R ζ + condUncleReward P R (.dishonest ζ) .honest +
                condNephewReward P R (.dishonest ζ) .honest)) /
          (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  rw [← expected_honest_poolTotalReward_eq (hR 0).aemeasurable hintH]
  exact tendsto_integral_honest_cumulativePoolReward_div hT hR hindep hidT hidR hzero hintT hintH

/-- Expected long-run reward allocation rate of the honest mining pool with joint-probability
expected reward decomposition. -/
theorem tendsto_integral_honest_cumulativePoolReward_div_jointProb
    (hT : ∀ k, Measurable (T k)) (hR : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hintH : Integrable (fun ω ↦ (R 0 ω).poolTotalReward .honest) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cumulativePoolReward T R .honest t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((winProb P R .honest * condHonestLen P R +
            nephewJointProb P R .honest .honest *
              condNephewRewardGivenNephew P R .honest .honest +
            ∑ ζ : Fin m,
              (winProb P R (.dishonest ζ) * condForkPos P R ζ +
                uncleJointProb P R (.dishonest ζ) .honest *
                  condUncleRewardGivenUncle P R (.dishonest ζ) .honest +
                nephewJointProb P R (.dishonest ζ) .honest *
                  condNephewRewardGivenNephew P R (.dishonest ζ) .honest)) /
          (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  rw [← expected_honest_poolTotalReward_eq_jointProb (hR 0).aemeasurable hintH]
  exact tendsto_integral_honest_cumulativePoolReward_div hT hR hindep hidT hidR hzero hintT hintH

/-- Almost-sure long-run reward allocation rate of dishonest mining pool `ζ`. -/
theorem ae_tendsto_dishonest_cumulativePoolReward_div [IsProbabilityMeasure P]
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (ζ : Fin m)
    (hintζ : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ cumulativePoolReward T R (.dishonest ζ) t ω / (t : ℝ)) atTop
        (𝓝 ((∫ ω, (R 0 ω).poolTotalReward (.dishonest ζ) ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) :=
  ae_tendsto_cumulativePoolReward_div hindepT hidT hzero hintT hindepR hidR (.dishonest ζ) hintζ

/-- Almost-sure long-run reward allocation rate of dishonest mining pool `ζ` with
winner-conditioned expected reward decomposition. -/
theorem ae_tendsto_dishonest_cumulativePoolReward_div_decomp [IsProbabilityMeasure P]
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (ζ : Fin m)
    (hintζ : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ cumulativePoolReward T R (.dishonest ζ) t ω / (t : ℝ)) atTop
        (𝓝 ((winProb P R (.dishonest ζ) *
                (condPeggedDishonest P R ζ +
                  condNephewReward P R (.dishonest ζ) (.dishonest ζ)) +
              winProb P R .honest *
                (condUncleReward P R .honest (.dishonest ζ) +
                  condNephewReward P R .honest (.dishonest ζ)) +
              ∑ k ∈ Finset.univ.erase ζ,
                winProb P R (.dishonest k) *
                  (condUncleReward P R (.dishonest k) (.dishonest ζ) +
                    condNephewReward P R (.dishonest k) (.dishonest ζ))) /
            (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  rw [← expected_dishonest_poolTotalReward_eq (hidR 0).aemeasurable_fst ζ hintζ]
  exact ae_tendsto_dishonest_cumulativePoolReward_div hindepT hidT hzero hintT hindepR hidR ζ
    hintζ

/-- Almost-sure long-run reward allocation rate of dishonest mining pool `ζ` with
joint-probability expected reward decomposition. -/
theorem ae_tendsto_dishonest_cumulativePoolReward_div_jointProb [IsProbabilityMeasure P]
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (ζ : Fin m)
    (hintζ : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 ↦ cumulativePoolReward T R (.dishonest ζ) t ω / (t : ℝ)) atTop
        (𝓝 ((winProb P R (.dishonest ζ) * condPeggedDishonest P R ζ +
              nephewJointProb P R (.dishonest ζ) (.dishonest ζ) *
                condNephewRewardGivenNephew P R (.dishonest ζ) (.dishonest ζ) +
              (uncleJointProb P R .honest (.dishonest ζ) *
                  condUncleRewardGivenUncle P R .honest (.dishonest ζ) +
                nephewJointProb P R .honest (.dishonest ζ) *
                  condNephewRewardGivenNephew P R .honest (.dishonest ζ)) +
              ∑ k ∈ Finset.univ.erase ζ,
                (uncleJointProb P R (.dishonest k) (.dishonest ζ) *
                    condUncleRewardGivenUncle P R (.dishonest k) (.dishonest ζ) +
                  nephewJointProb P R (.dishonest k) (.dishonest ζ) *
                    condNephewRewardGivenNephew P R (.dishonest k) (.dishonest ζ))) /
            (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  rw [← expected_dishonest_poolTotalReward_eq_jointProb (hidR 0).aemeasurable_fst ζ hintζ]
  exact ae_tendsto_dishonest_cumulativePoolReward_div hindepT hidT hzero hintT hindepR hidR ζ
    hintζ

/-- Expected long-run reward allocation rate of dishonest mining pool `ζ`. -/
theorem tendsto_integral_dishonest_cumulativePoolReward_div
    (hT : ∀ k, Measurable (T k)) (hR : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (ζ : Fin m)
    (hintζ : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    Tendsto
      (fun t : ℝ≥0 ↦ (∫ ω, cumulativePoolReward T R (.dishonest ζ) t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, (R 0 ω).poolTotalReward (.dishonest ζ) ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) :=
  tendsto_integral_cumulativePoolReward_div hT hR hindep hidT hidR hzero hintT (.dishonest ζ)
    hintζ

/-- Expected long-run reward allocation rate of dishonest mining pool `ζ` with winner-conditioned
expected reward decomposition. -/
theorem tendsto_integral_dishonest_cumulativePoolReward_div_decomp
    (hT : ∀ k, Measurable (T k)) (hR : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (ζ : Fin m)
    (hintζ : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    Tendsto
      (fun t : ℝ≥0 ↦ (∫ ω, cumulativePoolReward T R (.dishonest ζ) t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((winProb P R (.dishonest ζ) *
              (condPeggedDishonest P R ζ +
                condNephewReward P R (.dishonest ζ) (.dishonest ζ)) +
            winProb P R .honest *
              (condUncleReward P R .honest (.dishonest ζ) +
                condNephewReward P R .honest (.dishonest ζ)) +
            ∑ k ∈ Finset.univ.erase ζ,
              winProb P R (.dishonest k) *
                (condUncleReward P R (.dishonest k) (.dishonest ζ) +
                  condNephewReward P R (.dishonest k) (.dishonest ζ))) /
          (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  rw [← expected_dishonest_poolTotalReward_eq (hR 0).aemeasurable ζ hintζ]
  exact tendsto_integral_dishonest_cumulativePoolReward_div hT hR hindep hidT hidR hzero hintT ζ
    hintζ

/-- Expected long-run reward allocation rate of dishonest mining pool `ζ` with joint-probability
expected reward decomposition. -/
theorem tendsto_integral_dishonest_cumulativePoolReward_div_jointProb
    (hT : ∀ k, Measurable (T k)) (hR : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (ζ : Fin m)
    (hintζ : Integrable (fun ω ↦ (R 0 ω).poolTotalReward (.dishonest ζ)) P) :
    Tendsto
      (fun t : ℝ≥0 ↦ (∫ ω, cumulativePoolReward T R (.dishonest ζ) t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((winProb P R (.dishonest ζ) * condPeggedDishonest P R ζ +
            nephewJointProb P R (.dishonest ζ) (.dishonest ζ) *
              condNephewRewardGivenNephew P R (.dishonest ζ) (.dishonest ζ) +
            (uncleJointProb P R .honest (.dishonest ζ) *
                condUncleRewardGivenUncle P R .honest (.dishonest ζ) +
              nephewJointProb P R .honest (.dishonest ζ) *
                condNephewRewardGivenNephew P R .honest (.dishonest ζ)) +
            ∑ k ∈ Finset.univ.erase ζ,
              (uncleJointProb P R (.dishonest k) (.dishonest ζ) *
                  condUncleRewardGivenUncle P R (.dishonest k) (.dishonest ζ) +
                nephewJointProb P R (.dishonest k) (.dishonest ζ) *
                  condNephewRewardGivenNephew P R (.dishonest k) (.dishonest ζ))) /
          (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  rw [← expected_dishonest_poolTotalReward_eq_jointProb (hR 0).aemeasurable ζ hintζ]
  exact tendsto_integral_dishonest_cumulativePoolReward_div hT hR hindep hidT hidR hzero hintT ζ
    hintζ

end LongTermRewardRates

end Papers.arxiv_2201_10087
