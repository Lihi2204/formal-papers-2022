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

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Coupled Two-Stage Consecutive-Round Process and 1-Dependent Renewal-Reward Limits

This module formalizes the coupled two-stage consecutive-round mining process and its
1-dependent strong law of large numbers and renewal-reward rate limits for Quan-Lin Li,
Yan-Xia Chang, and Chi Zhang, *"Tree Representation, Growth Rate of Blockchain and Reward
Allocation in Ethereum with Multiple Mining Pools"* (`arXiv:2201.10087v1`), under standard Lean
axioms.

In PoW Ethereum with uncle and nephew block rewards, the nephew reference reward earned at the
opening of round `r + 1` depends on the previous round `r`'s uncle block count `N_U` and on
whether a winning dishonest pool in round `r` withheld a reserved block (`φ_i < l_i`) that
becomes the nephew block of round `r + 1`. Consequently, consecutive rounds form a 1-dependent
stationary sequence driven by independent per-round innovations `ξ : ℕ → Ω → TerminatedRound m ×
MiningPool m`. Splitting positive round indices into odd rounds `2k + 1` and positive even rounds
`2k + 2` yields disjoint innovation blocks `{2k, 2k + 1}` and `{2k + 1, 2k + 2}`, establishing
the strong law of large numbers and both almost-sure and expected renewal-reward rate limits.

## Main declarations

- `Papers.«arxiv-2201.10087».effectiveNephewMiner`: pool owning the nephew block at the start of
  the next round, determined either by the winning dishonest pool's first reserved block (when
  `φ_i < l_i`) or by the freshly mined opening block `freshMiner`.
- `Papers.«arxiv-2201.10087».coupledMiningRound`: coupled consecutive-round process `ℕ → Ω →
  MiningRound m` carrying the previous round's uncle count and nephew miner across adjacent
  rounds.
- `Papers.«arxiv-2201.10087».identDistrib_pair_succ`,
  `Papers.«arxiv-2201.10087».identDistrib_coupledMiningRound_succ`: stationarity of adjacent
  innovation pairs and of `coupledMiningRound` for all rounds `r + 1 ≥ 1`.
- `Papers.«arxiv-2201.10087».pairwise_indepFun_coupledMiningRound_odd`,
  `Papers.«arxiv-2201.10087».pairwise_indepFun_coupledMiningRound_even_succ`: pairwise
  independence along odd rounds `2i + 1` and along positive even rounds `2i + 2` via
  disjoint-block σ-algebras.
- `Papers.«arxiv-2201.10087».ae_tendsto_coupledMiningRound_avg`: 1-dependent two-stage strong law
  of large numbers for any observable `f : MiningRound m → ℝ`.
- `Papers.«arxiv-2201.10087».ae_tendsto_completedRenewalReward_coupledMiningRound_div`,
  `Papers.«arxiv-2201.10087».integrable_completedRenewalReward_coupledMiningRound`,
  `Papers.«arxiv-2201.10087».tendsto_integral_completedRenewalReward_coupledMiningRound_div`:
  almost-sure and expected renewal-reward asymptotic rate theorems for the coupled two-stage
  process.

## Source correspondence

- `LiC-Tree-2022-0130.tex`, `\label{Sec-4:uncle}` (lines 720–735 and 788–795): reserved blocks
  and nephew block determination across two consecutive rounds.
- `LiC-Tree-2022-0130.tex`, `\label{Sec-8:reward}` (lines 1326–1333 and 1465–1472): two-stage
  consecutive-round reward dependence via previous-round uncle count and nephew ownership.
- `LiC-Tree-2022-0130.tex`, `\label{Sec-9:rewardrate}` (lines 1679–1781): long-run almost-sure
  and expected reward rates per unit time for the renewal-reward blockchain process.
-/

public section

namespace Papers.arxiv_2201_10087

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-! ### Two-stage nephew determination and coupled consecutive-round process -/

/-- Pool that owns the nephew block opening the round immediately following `prev`: if dishonest
pool `i` won `prev` and withheld at least one reserved block (`peggedDishonest < dishonestLen i`),
its first reserved block serves as the nephew block; otherwise `freshMiner` mines the nephew
block. -/
def effectiveNephewMiner {m : ℕ} (prev : TerminatedRound m) (freshMiner : MiningPool m) :
    MiningPool m :=
  match prev.winner with
  | .honest => freshMiner
  | .dishonest i =>
    if prev.peggedDishonest < prev.tree.dishonestLen i then .dishonest i else freshMiner

/-- Unapplied definitional equation for `effectiveNephewMiner`. -/
theorem effectiveNephewMiner_def {m : ℕ} :
    effectiveNephewMiner (m := m) = fun prev freshMiner ↦
      match prev.winner with
      | .honest => freshMiner
      | .dishonest i =>
        if prev.peggedDishonest < prev.tree.dishonestLen i then .dishonest i else freshMiner := by
  rfl

/-- When the honest pool wins `prev`, no dishonest blocks are reserved and `freshMiner` owns the
next round's nephew block. -/
@[simp]
theorem effectiveNephewMiner_of_honest {m : ℕ} {prev : TerminatedRound m}
    (hw : prev.winner = .honest) (freshMiner : MiningPool m) :
    effectiveNephewMiner prev freshMiner = freshMiner := by
  simp [effectiveNephewMiner, hw]

/-- When dishonest pool `i` wins `prev`, it owns the next round's nephew block if and only if
`peggedDishonest < dishonestLen i` (or `freshMiner = .dishonest i`). -/
@[simp]
theorem effectiveNephewMiner_of_dishonest {m : ℕ} {prev : TerminatedRound m} {i : Fin m}
    (hw : prev.winner = .dishonest i) (freshMiner : MiningPool m) :
    effectiveNephewMiner prev freshMiner =
      if prev.peggedDishonest < prev.tree.dishonestLen i then .dishonest i else freshMiner := by
  simp [effectiveNephewMiner, hw]

/-- Whenever `prev` carries no reserved nephew block (`reservedNephewBlock = none`), the next
round's nephew block is mined by `freshMiner`. -/
theorem effectiveNephewMiner_of_reservedNephewBlock_eq_none {m : ℕ} {prev : TerminatedRound m}
    (h : prev.reservedNephewBlock = none) (freshMiner : MiningPool m) :
    effectiveNephewMiner prev freshMiner = freshMiner := by
  cases hw : prev.winner with
  | honest => simp [hw]
  | dishonest i =>
    rw [prev.reservedNephewBlock_of_dishonest hw] at h
    split_ifs at h with hlt
    simp [hw, hlt]

/-- Whenever `prev` carries a reserved dishonest nephew block `D_{k, idx}^{(i)}`, dishonest pool
`i` owns the next round's nephew block regardless of `freshMiner`. -/
theorem effectiveNephewMiner_of_reservedNephewBlock_eq_some {m : ℕ} {prev : TerminatedRound m}
    {i : Fin m} {k idx : ℕ} (h : prev.reservedNephewBlock = some (.dishonest i k idx))
    (freshMiner : MiningPool m) :
    effectiveNephewMiner prev freshMiner = .dishonest i := by
  cases hw : prev.winner with
  | honest => simp [hw] at h
  | dishonest j =>
    rw [prev.reservedNephewBlock_of_dishonest hw] at h
    split_ifs at h with hlt
    simp only [Option.some.injEq, TreeBlock.dishonest.injEq] at h
    rcases h with ⟨rfl, _, _⟩
    simp [hw, hlt]

/-- Coupled two-stage sequence of mining rounds driven by per-round innovations
`ξ : ℕ → Ω → TerminatedRound m × MiningPool m`: round `0` uses initial boundary data
`(initUncleCount, initNephew)`, and each subsequent round `r + 1` inherits the uncle count and
reserved nephew status from round `r`. -/
def coupledMiningRound {m : ℕ} {Ω : Type*} (initUncleCount : ℕ) (initNephew : MiningPool m)
    (ξ : ℕ → Ω → TerminatedRound m × MiningPool m) : ℕ → Ω → MiningRound m
  | 0, ω =>
    { round := (ξ 0 ω).1
      prevUncleCount := initUncleCount
      nephewMiner := initNephew }
  | r + 1, ω =>
    { round := (ξ (r + 1) ω).1
      prevUncleCount := (ξ r ω).1.uncleCount
      nephewMiner := effectiveNephewMiner (ξ r ω).1 (ξ (r + 1) ω).2 }

/-- Unapplied definitional equation for `coupledMiningRound`. -/
theorem coupledMiningRound_def {m : ℕ} {Ω : Type*} (initUncleCount : ℕ)
    (initNephew : MiningPool m) (ξ : ℕ → Ω → TerminatedRound m × MiningPool m) :
    coupledMiningRound initUncleCount initNephew ξ = fun n ω ↦
      match n with
      | 0 =>
        { round := (ξ 0 ω).1
          prevUncleCount := initUncleCount
          nephewMiner := initNephew }
      | r + 1 =>
        { round := (ξ (r + 1) ω).1
          prevUncleCount := (ξ r ω).1.uncleCount
          nephewMiner := effectiveNephewMiner (ξ r ω).1 (ξ (r + 1) ω).2 } := by
  funext n ω
  cases n <;> rfl

/-- Evaluation of `coupledMiningRound` at round `0`. -/
@[simp]
theorem coupledMiningRound_zero {m : ℕ} {Ω : Type*} (initUncleCount : ℕ)
    (initNephew : MiningPool m) (ξ : ℕ → Ω → TerminatedRound m × MiningPool m) (ω : Ω) :
    coupledMiningRound initUncleCount initNephew ξ 0 ω =
      { round := (ξ 0 ω).1
        prevUncleCount := initUncleCount
        nephewMiner := initNephew } := by
  rfl

/-- Evaluation of `coupledMiningRound` at round `r + 1`. -/
@[simp]
theorem coupledMiningRound_succ {m : ℕ} {Ω : Type*} (initUncleCount : ℕ)
    (initNephew : MiningPool m) (ξ : ℕ → Ω → TerminatedRound m × MiningPool m) (r : ℕ) (ω : Ω) :
    coupledMiningRound initUncleCount initNephew ξ (r + 1) ω =
      { round := (ξ (r + 1) ω).1
        prevUncleCount := (ξ r ω).1.uncleCount
        nephewMiner := effectiveNephewMiner (ξ r ω).1 (ξ (r + 1) ω).2 } := by
  rfl

private def stepCoupling {m : ℕ}
    (p : (TerminatedRound m × MiningPool m) × (TerminatedRound m × MiningPool m)) :
    MiningRound m where
  round := p.2.1
  prevUncleCount := p.1.1.uncleCount
  nephewMiner := effectiveNephewMiner p.1.1 p.2.2

private lemma coupledMiningRound_succ_eq_comp {m : ℕ} {Ω : Type*} (initUncleCount : ℕ)
    (initNephew : MiningPool m) (ξ : ℕ → Ω → TerminatedRound m × MiningPool m) (r : ℕ) :
    coupledMiningRound initUncleCount initNephew ξ (r + 1) =
      stepCoupling ∘ fun ω ↦ (ξ r ω, ξ (r + 1) ω) :=
  rfl

private lemma measurable_stepCoupling_of_space {m : ℕ} {α : Type*} [mα : MeasurableSpace α]
    {u v : α → TerminatedRound m × MiningPool m} (hu : Measurable u) (hv : Measurable v) :
    Measurable (stepCoupling ∘ fun x ↦ (u x, v x)) :=
  (Measurable.of_discrete (f := stepCoupling)).comp (hu.prodMk hv)

/-! ### Stationarity and even/odd disjoint-block independence -/

section StationarityAndIndependence

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : ℕ → Ω → TerminatedRound m × MiningPool m}

/-- If every innovation `ξ k` is measurable, then `coupledMiningRound` is measurable at every
round index `r : ℕ`. -/
@[fun_prop]
theorem measurable_coupledMiningRound (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (r : ℕ) :
    Measurable (coupledMiningRound initU initN ξ r) := by
  cases r with
  | zero =>
    let g₀ : TerminatedRound m × MiningPool m → MiningRound m := fun x ↦
      { round := x.1, prevUncleCount := initU, nephewMiner := initN }
    exact (Measurable.of_discrete (f := g₀)).comp (hξ_meas 0)
  | succ r =>
    rw [coupledMiningRound_succ_eq_comp]
    exact measurable_stepCoupling_of_space (hξ_meas r) (hξ_meas (r + 1))

/-- Adjacent innovation pairs `(ξ r, ξ (r + 1))` of an independent identically distributed
sequence have the same joint distribution as `(ξ 0, ξ 1)` for every `r : ℕ`. -/
theorem identDistrib_pair_succ [IsProbabilityMeasure P]
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (r : ℕ) :
    IdentDistrib (fun ω ↦ (ξ r ω, ξ (r + 1) ω)) (fun ω ↦ (ξ 0 ω, ξ 1 ω)) P P where
  aemeasurable_fst := ((hξ_meas r).prodMk (hξ_meas (r + 1))).aemeasurable
  aemeasurable_snd := ((hξ_meas 0).prodMk (hξ_meas 1)).aemeasurable
  map_eq := by
    have hind_r : IndepFun (ξ r) (ξ (r + 1)) P := hindep.indepFun (Nat.ne_add_one r)
    have hind_0 : IndepFun (ξ 0) (ξ 1) P := hindep.indepFun (by decide)
    rw [(indepFun_iff_map_prod_eq_prod_map_map
        (hξ_meas r).aemeasurable (hξ_meas (r + 1)).aemeasurable).1 hind_r,
      (indepFun_iff_map_prod_eq_prod_map_map
        (hξ_meas 0).aemeasurable (hξ_meas 1).aemeasurable).1 hind_0,
      (hid r).map_eq, (hid (r + 1)).map_eq, (hid 1).map_eq]

/-- Every positive round `r + 1` of `coupledMiningRound` has the same distribution as round `1`. -/
theorem identDistrib_coupledMiningRound_succ [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (r : ℕ) :
    IdentDistrib (coupledMiningRound initU initN ξ (r + 1))
      (coupledMiningRound initU initN ξ 1) P P := by
  rw [coupledMiningRound_succ_eq_comp, coupledMiningRound_succ_eq_comp]
  exact (identDistrib_pair_succ hξ_meas hindep hid r).comp
    (Measurable.of_discrete (f := stepCoupling))

omit [MeasurableSpace Ω] in
private lemma measurable_blockSigma_coupledMiningRound_succ (initU : ℕ) (initN : MiningPool m)
    (a : ℕ) :
    Measurable[TauCeti.Probability.blockSigma ξ ({a, a + 1} : Set ℕ)]
      (coupledMiningRound initU initN ξ (a + 1)) := by
  rw [coupledMiningRound_succ_eq_comp]
  exact @measurable_stepCoupling_of_space m Ω
    (TauCeti.Probability.blockSigma ξ ({a, a + 1} : Set ℕ)) _ _
    (TauCeti.Probability.measurable_blockSigma_of_mem (by simp))
    (TauCeti.Probability.measurable_blockSigma_of_mem (by simp))

private lemma indepFun_coupledMiningRound_succ_of_disjoint
    (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    {a b : ℕ} (hdisj : Disjoint ({a, a + 1} : Set ℕ) ({b, b + 1} : Set ℕ)) :
    IndepFun (coupledMiningRound initU initN ξ (a + 1))
      (coupledMiningRound initU initN ξ (b + 1)) P :=
  ProbabilityTheory.indep_of_indep_of_le
    (TauCeti.Probability.indep_blockSigma_of_disjoint hindep hξ_meas hdisj)
    (measurable_blockSigma_coupledMiningRound_succ initU initN a).comap_le
    (measurable_blockSigma_coupledMiningRound_succ initU initN b).comap_le

/-- Along odd round indices `2i + 1`, the coupled rounds `coupledMiningRound initU initN ξ (2i + 1)`
depend on pairwise disjoint innovation pairs `{2i, 2i + 1}` and are therefore pairwise
independent. -/
theorem pairwise_indepFun_coupledMiningRound_odd (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P) :
    Pairwise fun i j ↦
      IndepFun (coupledMiningRound initU initN ξ (2 * i + 1))
        (coupledMiningRound initU initN ξ (2 * j + 1)) P := by
  intro i j hij
  refine indepFun_coupledMiningRound_succ_of_disjoint initU initN hξ_meas hindep ?_
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
  omega

/-- Along positive even round indices `2i + 2`, the coupled rounds
`coupledMiningRound initU initN ξ (2i + 2)` depend on pairwise disjoint innovation pairs
`{2i + 1, 2i + 2}` and are therefore pairwise independent. -/
theorem pairwise_indepFun_coupledMiningRound_even_succ (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P) :
    Pairwise fun i j ↦
      IndepFun (coupledMiningRound initU initN ξ (2 * i + 2))
        (coupledMiningRound initU initN ξ (2 * j + 2)) P := by
  intro i j hij
  refine indepFun_coupledMiningRound_succ_of_disjoint initU initN hξ_meas hindep ?_
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
  omega

end StationarityAndIndependence

/-! ### 1-dependent two-stage strong law of large numbers -/

section TwoStageStrongLaw

private lemma sum_range_succ_split_odd_even (a : ℕ → ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), a r) =
      a 0 + (∑ k ∈ Finset.range ((n + 1) / 2), a (2 * k + 1)) +
        ∑ k ∈ Finset.range (n / 2), a (2 * k + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have h2 : (2 * q + 1) / 2 = q := by omega
      have h3 : (2 * q) / 2 = q := by omega
      rw [h1, h2, h3, Finset.sum_range_succ]
      ring
    · have h1 : (2 * q + 1 + 1 + 1) / 2 = q + 1 := by omega
      have h2 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      have h3 : (2 * q + 1) / 2 = q := by omega
      rw [h1, h2, h3, Finset.sum_range_succ (f := fun k ↦ a (2 * k + 2))]
      ring

private lemma tendsto_nat_div_two_atTop :
    Tendsto (fun N : ℕ ↦ N / 2) atTop atTop :=
  tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨2 * b, fun _ hN ↦ by omega⟩

private lemma tendsto_pred_div_two_atTop :
    Tendsto (fun N : ℕ ↦ (N - 1) / 2) atTop atTop :=
  tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨2 * b + 1, fun _ hN ↦ by omega⟩

private lemma tendsto_inv_natCast_atTop :
    Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun N ↦ (one_div (N : ℝ)).symm

private lemma tendsto_half_count_div :
    Tendsto (fun N : ℕ ↦ ((N / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hrem : Tendsto (fun N : ℕ ↦ ((N % 2 : ℕ) : ℝ) / (2 * (N : ℝ))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_inv_natCast_atTop
      (fun N ↦ by positivity) (fun N ↦ ?_)
    by_cases hN : N = 0
    · simp [hN]
    · have hmod : ((N % 2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt N (by omega))
      have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
      have h1 : ((N % 2 : ℕ) : ℝ) / (2 * (N : ℝ)) ≤ 1 / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hmod (by positivity)
      have h2 : (1 : ℝ) / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hpos (by linarith)
      exact h1.trans h2
  have hlim : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) - ((N % 2 : ℕ) : ℝ) / (2 * (N : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := tendsto_const_nhds (x := (1 / 2 : ℝ)).sub hrem
    rwa [sub_zero] at h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdiv : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N 2
  field_simp [hN0]
  linarith

private lemma tendsto_pred_half_count_div :
    Tendsto (fun N : ℕ ↦ (((N - 1) / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlim : Tendsto
      (fun N : ℕ ↦ (1 : ℝ) - ((N / 2 : ℕ) : ℝ) / (N : ℝ) - (1 : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_half_count_div).sub
      tendsto_inv_natCast_atTop
    have h0 : (1 : ℝ) - 1 / 2 - 0 = 1 / 2 := by norm_num
    rwa [h0] at h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpart_nat : (N - 1) / 2 + N / 2 + 1 = N := by omega
  have hpart : (((N - 1) / 2 : ℕ) : ℝ) + ((N / 2 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    exact_mod_cast hpart_nat
  field_simp [hN0]
  linarith

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : ℕ → Ω → TerminatedRound m × MiningPool m}

/-- Strong law of large numbers for the 1-dependent coupled two-stage round process: for any
observable `f : MiningRound m → ℝ` that is integrable on round `1`, the sample average
`(∑ r ∈ Finset.range N, f (coupledMiningRound initU initN ξ r ω)) / N` converges almost surely
to `∫ ω, f (coupledMiningRound initU initN ξ 1 ω) ∂P` as `N → ∞`. -/
theorem ae_tendsto_coupledMiningRound_avg [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    {f : MiningRound m → ℝ}
    (hint1 : Integrable (fun ω ↦ f (coupledMiningRound initU initN ξ 1 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        (∑ r ∈ Finset.range N, f (coupledMiningRound initU initN ξ r ω)) / (N : ℝ))
      atTop (𝓝 (∫ ω, f (coupledMiningRound initU initN ξ 1 ω) ∂P)) := by
  have hf : Measurable f := Measurable.of_discrete
  let Yodd : ℕ → Ω → ℝ := fun k ω ↦ f (coupledMiningRound initU initN ξ (2 * k + 1) ω)
  let Yeven : ℕ → Ω → ℝ := fun k ω ↦ f (coupledMiningRound initU initN ξ (2 * k + 2) ω)
  have hindep_odd : Pairwise fun i j ↦ IndepFun (Yodd i) (Yodd j) P :=
    fun i j hij ↦ (pairwise_indepFun_coupledMiningRound_odd initU initN hξ_meas hindep hij).comp
      hf hf
  have hid_odd (k : ℕ) : IdentDistrib (Yodd k) (Yodd 0) P P :=
    (identDistrib_coupledMiningRound_succ initU initN hξ_meas hindep hid (2 * k)).comp hf
  have hindep_even : Pairwise fun i j ↦ IndepFun (Yeven i) (Yeven j) P :=
    fun i j hij ↦
      (pairwise_indepFun_coupledMiningRound_even_succ initU initN hξ_meas hindep hij).comp hf hf
  have hid_even0_odd0 : IdentDistrib (Yeven 0) (Yodd 0) P P :=
    (identDistrib_coupledMiningRound_succ initU initN hξ_meas hindep hid 1).comp hf
  have hid_even (k : ℕ) : IdentDistrib (Yeven k) (Yeven 0) P P :=
    ((identDistrib_coupledMiningRound_succ initU initN hξ_meas hindep hid (2 * k + 1)).comp
      hf).trans hid_even0_odd0.symm
  have hint_even0 : Integrable (Yeven 0) P := hid_even0_odd0.integrable_iff.2 hint1
  have hint_eq : ∫ ω, Yeven 0 ω ∂P = ∫ ω, Yodd 0 ω ∂P := hid_even0_odd0.integral_eq
  filter_upwards [strong_law_ae_real Yodd hint1 hindep_odd hid_odd,
    strong_law_ae_real Yeven hint_even0 hindep_even hid_even] with ω hodd heven
  rw [hint_eq] at heven
  set μ : ℝ := ∫ ω', Yodd 0 ω' ∂P
  have h0_lim : Tendsto
      (fun N : ℕ ↦ f (coupledMiningRound initU initN ξ 0 ω) / (N : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_inv_natCast_atTop.const_mul (f (coupledMiningRound initU initN ξ 0 ω))
    rw [mul_zero] at h
    exact h.congr fun N ↦ (mul_one_div (f (coupledMiningRound initU initN ξ 0 ω)) (N : ℝ))
  have hodd_lim : Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range (N / 2), Yodd k ω) / (N : ℝ))
      atTop (𝓝 (μ * (1 / 2 : ℝ))) := by
    refine ((hodd.comp tendsto_nat_div_two_atTop).mul tendsto_half_count_div).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hM0 : ((N / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp only [Function.comp_apply]
    field_simp [hM0, hN0]
  have heven_lim : Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range ((N - 1) / 2), Yeven k ω) / (N : ℝ))
      atTop (𝓝 (μ * (1 / 2 : ℝ))) := by
    refine ((heven.comp tendsto_pred_div_two_atTop).mul tendsto_pred_half_count_div).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hM0 : (((N - 1) / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    dsimp only [Function.comp_apply]
    field_simp [hM0, hN0]
  have hsum_lim := (h0_lim.add hodd_lim).add heven_lim
  have hμ_eq : (0 : ℝ) + μ * (1 / 2 : ℝ) + μ * (1 / 2 : ℝ) = μ := by ring
  rw [hμ_eq] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  cases N with
  | zero => omega
  | succ n =>
    rw [sum_range_succ_split_odd_even (fun r ↦ f (coupledMiningRound initU initN ξ r ω)) n,
      Nat.add_sub_cancel]
    simp only [add_div, Yodd, Yeven]

end TwoStageStrongLaw

/-! ### 1-dependent two-stage renewal-reward rate limits -/

section TwoStageRenewalReward

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : ℕ → Ω → TerminatedRound m × MiningPool m}

private lemma indepFun_const_right_prob [IsProbabilityMeasure P]
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] (X : Ω → β) (c : γ) :
    IndepFun X (fun _ ↦ c) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  by_cases hc : c ∈ t <;> simp [hc]

private lemma toReal_inv_lintegral_coe_eq_inv_integral {X : Ω → ℝ≥0}
    (hint : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    (∫⁻ ω, (X ω : ℝ≥0∞) ∂P)⁻¹.toReal = (∫ ω, (X ω : ℝ) ∂P)⁻¹ := by
  have hμ : ∫ ω, (X ω : ℝ) ∂P = (∫⁻ ω, (X ω : ℝ≥0∞) ∂P).toReal := by
    have h := integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ (X ω).coe_nonneg) hint.aestronglyMeasurable
    simp only [ENNReal.ofReal_coe_nnreal] at h
    exact h
  rw [ENNReal.toReal_inv, hμ]

/-- Almost-sure renewal-reward asymptotic rate for the 1-dependent coupled two-stage round
process: for pairwise independent identically distributed integrable waiting times `T` with
`P {ω | T 0 ω = 0} < 1` (requiring no independence between `T` and `ξ`) and any observable
`f : MiningRound m → ℝ` integrable on round `1`, the time-averaged completed cumulative reward
converges almost surely to
`(∫ ω, f (coupledMiningRound initU initN ξ 1 ω) ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` as `t → ∞`. -/
theorem ae_tendsto_completedRenewalReward_coupledMiningRound_div [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    {T : ℕ → Ω → ℝ≥0}
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    {f : MiningRound m → ℝ}
    (hint1 : Integrable (fun ω ↦ f (coupledMiningRound initU initN ξ 1 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 ↦
        TauCeti.Probability.completedRenewalReward T
          (fun k ω' ↦ f (coupledMiningRound initU initN ξ k ω')) t ω / (t : ℝ))
      atTop
      (𝓝 ((∫ ω, f (coupledMiningRound initU initN ξ 1 ω) ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_pairwise hindepT hidT hzero,
    TauCeti.Probability.ae_tendsto_renewalCountNat_div hindepT hidT,
    ae_tendsto_coupledMiningRound_avg initU initN hξ_meas hindep hid hint1] with ω hω hrate hrew
  rw [toReal_inv_lintegral_coe_eq_inv_integral hintT] at hrate
  rw [div_eq_mul_inv]
  exact TauCeti.Probability.tendsto_completedRenewalReward_div_of_tendsto hω hrate hrew

omit [MeasurableSpace Ω] in
private lemma ofReal_completedRenewalReward_eq_tsum {T : ℕ → Ω → ℝ≥0} {R : ℕ → Ω → ℝ} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival T n ω) atTop atTop)
    (hR : ∀ k, 0 ≤ R k ω) (t : ℝ≥0) :
    ENNReal.ofReal (TauCeti.Probability.completedRenewalReward T R t ω) =
      ∑' k : ℕ, ENNReal.ofReal
        (if TauCeti.Probability.arrival T (k + 1) ω ≤ t then R k ω else 0) := by
  rw [TauCeti.Probability.completedRenewalReward_def, ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hR k]
  symm
  rw [tsum_eq_sum (s := Finset.range (TauCeti.Probability.renewalCountNat T t ω))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : TauCeti.Probability.arrival T (k + 1) ω ≤ t :=
      (TauCeti.Probability.le_renewalCountNat_iff hω).1 (Finset.mem_range.1 hk)
    rw [ite_eq_left_iff.2 fun hnot ↦ absurd hle hnot]
  · intro k hk
    have hnot : ¬ TauCeti.Probability.arrival T (k + 1) ω ≤ t := fun hle ↦
      hk (Finset.mem_range.2 ((TauCeti.Probability.le_renewalCountNat_iff hω).2 hle))
    rw [ite_eq_right_iff.2 fun hle ↦ absurd hle hnot, ENNReal.ofReal_zero]

private lemma lintegral_ite_arrival_le_of_indepFun [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} (hT_meas : ∀ k, Measurable (T k))
    {W : Ω → ℝ} (hW_meas : Measurable W) (hW_nonneg : ∀ ω, 0 ≤ W ω)
    (hW_int : Integrable W P) (k : ℕ)
    (hind : IndepFun (TauCeti.Probability.arrival T (k + 1)) W P) (t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal
        (if TauCeti.Probability.arrival T (k + 1) ω ≤ t then W ω else 0) ∂P) =
      P {ω | TauCeti.Probability.arrival T (k + 1) ω ≤ t} *
        ENNReal.ofReal (∫ ω, W ω ∂P) := by
  have harr_meas : Measurable (TauCeti.Probability.arrival T (k + 1)) :=
    TauCeti.Probability.measurable_arrival hT_meas (k + 1)
  have hpair : Measurable fun ω ↦ (TauCeti.Probability.arrival T (k + 1) ω, W ω) :=
    harr_meas.prodMk hW_meas
  have hmap : P.map (fun ω ↦ (TauCeti.Probability.arrival T (k + 1) ω, W ω)) =
      (P.map (TauCeti.Probability.arrival T (k + 1))).prod (P.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map harr_meas.aemeasurable hW_meas.aemeasurable).1 hind
  let φ₁ : ℝ≥0 → ℝ≥0∞ := (Set.Iic t).indicator 1
  let φ₂ : ℝ → ℝ≥0∞ := ENNReal.ofReal
  have hφ₁ : Measurable φ₁ := measurable_const.indicator measurableSet_Iic
  have hφ₂ : Measurable φ₂ := ENNReal.measurable_ofReal
  have hpt (ω : Ω) :
      ENNReal.ofReal (if TauCeti.Probability.arrival T (k + 1) ω ≤ t then W ω else 0) =
        φ₁ (TauCeti.Probability.arrival T (k + 1) ω) * φ₂ (W ω) := by
    by_cases hle : TauCeti.Probability.arrival T (k + 1) ω ≤ t <;> simp [φ₁, φ₂, hle]
  have : IsProbabilityMeasure (P.map (TauCeti.Probability.arrival T (k + 1))) :=
    ⟨by rw [Measure.map_apply harr_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  simp_rw [hpt]
  calc ∫⁻ ω, φ₁ (TauCeti.Probability.arrival T (k + 1) ω) * φ₂ (W ω) ∂P
      = ∫⁻ p : ℝ≥0 × ℝ, φ₁ p.1 * φ₂ p.2
          ∂P.map (fun ω ↦ (TauCeti.Probability.arrival T (k + 1) ω, W ω)) :=
        (lintegral_map ((hφ₁.comp measurable_fst).mul (hφ₂.comp measurable_snd)) hpair).symm
    _ = ∫⁻ p : ℝ≥0 × ℝ, φ₁ p.1 * φ₂ p.2
          ∂((P.map (TauCeti.Probability.arrival T (k + 1))).prod (P.map W)) := by
        rw [hmap]
    _ = (∫⁻ s, φ₁ s ∂P.map (TauCeti.Probability.arrival T (k + 1))) *
          (∫⁻ r, φ₂ r ∂P.map W) :=
        lintegral_prod_mul hφ₁.aemeasurable hφ₂.aemeasurable
    _ = P {ω | TauCeti.Probability.arrival T (k + 1) ω ≤ t} *
          ENNReal.ofReal (∫ ω, W ω ∂P) := by
        rw [lintegral_indicator_one measurableSet_Iic,
          Measure.map_apply harr_meas measurableSet_Iic,
          lintegral_map hφ₂ hW_meas,
          ← ofReal_integral_eq_lintegral_ofReal hW_int (Filter.Eventually.of_forall hW_nonneg)]
        rfl

private lemma indepFun_arrival_coupledMiningRound_succ
    (initU : ℕ) (initN : MiningPool m)
    {T : ℕ → Ω → ℝ≥0}
    (hTξ : IndepFun (fun ω k ↦ T k ω) (fun ω k ↦ ξ k ω) P)
    (f : MiningRound m → ℝ) (r : ℕ) :
    IndepFun (TauCeti.Probability.arrival T (r + 2))
      (fun ω ↦ f (coupledMiningRound initU initN ξ (r + 1) ω)) P := by
  let φ_arr : (ℕ → ℝ≥0) → ℝ≥0 := fun w ↦ ∑ j ∈ Finset.range (r + 2), w j
  let ψ_rew : (ℕ → TerminatedRound m × MiningPool m) → ℝ :=
    fun z ↦ f (stepCoupling (z r, z (r + 1)))
  have hφ : Measurable φ_arr := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hψ : Measurable ψ_rew :=
    (Measurable.of_discrete (f := f ∘ stepCoupling)).comp
      ((measurable_pi_apply r).prodMk (measurable_pi_apply (r + 1)))
  have hcomp_arr : (φ_arr ∘ fun ω k ↦ T k ω) = TauCeti.Probability.arrival T (r + 2) := by
    funext ω
    simp [φ_arr, TauCeti.Probability.arrival_def]
  have hcomp_rew :
      (ψ_rew ∘ fun ω k ↦ ξ k ω) =
        fun ω ↦ f (coupledMiningRound initU initN ξ (r + 1) ω) :=
    rfl
  exact hcomp_arr ▸ hcomp_rew ▸ hTξ.comp hφ hψ

private lemma integrable_renewalCountNat_real [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0} (hT_meas : ∀ k, Measurable (T k))
    (hindepT : iIndepFun T P) (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1) (t : ℝ≥0) :
    Integrable (fun ω ↦ (TauCeti.Probability.renewalCountNat T t ω : ℝ)) P := by
  have hind_pair : iIndepFun (fun k ω ↦ (T k ω, (1 : ℝ))) P :=
    hindepT.comp (fun _ x ↦ (x, (1 : ℝ))) (fun _ ↦ measurable_id.prodMk measurable_const)
  have hint := TauCeti.Probability.integrable_completedRenewalReward hT_meas
    (fun _ ↦ measurable_const) hind_pair hidT
    (fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable)
    hzero (integrable_const (1 : ℝ)) (fun _ _ ↦ zero_le_one) t
  have heq :
      TauCeti.Probability.completedRenewalReward T (fun _ _ ↦ (1 : ℝ)) t =
        fun ω ↦ (TauCeti.Probability.renewalCountNat T t ω : ℝ) := by
    funext ω
    simp
  exact heq ▸ hint

private lemma coupledRenewalReward_decomp [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    {T : ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ k, Measurable (T k)) (hindepT : iIndepFun T P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hTξ : IndepFun (fun ω k ↦ T k ω) (fun ω k ↦ ξ k ω) P)
    {f : MiningRound m → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hint0 : Integrable (fun ω ↦ f (coupledMiningRound initU initN ξ 0 ω)) P)
    (hint1 : Integrable (fun ω ↦ f (coupledMiningRound initU initN ξ 1 ω)) P)
    (t : ℝ≥0) :
    Integrable
      (TauCeti.Probability.completedRenewalReward T
        (fun k ω ↦ f (coupledMiningRound initU initN ξ k ω)) t) P ∧
      Integrable
        (fun ω ↦
          if 0 < TauCeti.Probability.renewalCountNat T t ω then
            f (coupledMiningRound initU initN ξ 0 ω) -
              ∫ ω', f (coupledMiningRound initU initN ξ 1 ω') ∂P
          else 0) P ∧
      (∫ ω, TauCeti.Probability.completedRenewalReward T
          (fun k ω' ↦ f (coupledMiningRound initU initN ξ k ω')) t ω ∂P) =
        (∫ ω, (TauCeti.Probability.renewalCountNat T t ω : ℝ) ∂P) *
            (∫ ω, f (coupledMiningRound initU initN ξ 1 ω) ∂P) +
          ∫ ω,
            (if 0 < TauCeti.Probability.renewalCountNat T t ω then
              f (coupledMiningRound initU initN ξ 0 ω) -
                ∫ ω', f (coupledMiningRound initU initN ξ 1 ω') ∂P
            else 0) ∂P := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ f (coupledMiningRound initU initN ξ k ω)
  let c₁ : ℝ := ∫ ω, Y 1 ω ∂P
  let Δ : Ω → ℝ := fun ω ↦
    if 0 < TauCeti.Probability.renewalCountNat T t ω then Y 0 ω - c₁ else 0
  have hf : Measurable f := Measurable.of_discrete
  have hc₁_nonneg : 0 ≤ c₁ := integral_nonneg fun ω ↦ hf_nonneg _
  let Z : ℕ → Ω → ℝ := fun k ω ↦ if k = 0 then c₁ else Y k ω
  have hZ_meas (k : ℕ) : Measurable (Z k) := by
    cases k with
    | zero => exact measurable_const
    | succ r => exact hf.comp (measurable_coupledMiningRound initU initN hξ_meas (r + 1))
  have hZ_nonneg (k : ℕ) (ω : Ω) : 0 ≤ Z k ω := by
    cases k with
    | zero => exact hc₁_nonneg
    | succ r => exact hf_nonneg _
  have hZ_int_exp (k : ℕ) : Integrable (Z k) P ∧ ∫ ω, Z k ω ∂P = c₁ := by
    cases k with
    | zero => exact ⟨integrable_const c₁, by simp [Z, c₁]⟩
    | succ r =>
      have hid_r := (identDistrib_coupledMiningRound_succ initU initN hξ_meas hindep hid r).comp hf
      exact ⟨hid_r.integrable_iff.2 hint1, hid_r.integral_eq⟩
  have hZ_indep (k : ℕ) : IndepFun (TauCeti.Probability.arrival T (k + 1)) (Z k) P := by
    cases k with
    | zero => exact indepFun_const_right_prob _ c₁
    | succ r => exact indepFun_arrival_coupledMiningRound_succ initU initN hTξ f r
  have hae_arr := TauCeti.Probability.ae_tendsto_arrival_atTop hindepT hidT hzero
  have hZ_lint :
      (∫⁻ ω, ENNReal.ofReal (TauCeti.Probability.completedRenewalReward T Z t ω) ∂P) =
        (∑' k : ℕ, P {ω | TauCeti.Probability.arrival T (k + 1) ω ≤ t}) *
          ENNReal.ofReal c₁ := by
    have hae : ∀ᵐ ω ∂P,
        ENNReal.ofReal (TauCeti.Probability.completedRenewalReward T Z t ω) =
          ∑' k : ℕ, ENNReal.ofReal
            (if TauCeti.Probability.arrival T (k + 1) ω ≤ t then Z k ω else 0) :=
      hae_arr.mono fun ω hω ↦ ofReal_completedRenewalReward_eq_tsum hω (fun k ↦ hZ_nonneg k ω) t
    have hg_meas (k : ℕ) : Measurable fun ω ↦
        ENNReal.ofReal (if TauCeti.Probability.arrival T (k + 1) ω ≤ t then Z k ω else 0) :=
      (Measurable.ite
        (measurableSet_le (TauCeti.Probability.measurable_arrival hT_meas (k + 1))
          measurable_const) (hZ_meas k) measurable_const).ennreal_ofReal
    rw [lintegral_congr_ae hae, lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
    have hterm (k : ℕ) :
        (∫⁻ ω, ENNReal.ofReal
            (if TauCeti.Probability.arrival T (k + 1) ω ≤ t then Z k ω else 0) ∂P) =
          P {ω | TauCeti.Probability.arrival T (k + 1) ω ≤ t} * ENNReal.ofReal c₁ := by
      rw [lintegral_ite_arrival_le_of_indepFun hT_meas (hZ_meas k) (hZ_nonneg k)
        (hZ_int_exp k).1 k (hZ_indep k) t, (hZ_int_exp k).2]
    simp_rw [hterm]
    exact ENNReal.tsum_mul_right
  have h1_lint :
      (∫⁻ ω, ENNReal.ofReal (TauCeti.Probability.renewalCountNat T t ω : ℝ) ∂P) =
        ∑' k : ℕ, P {ω | TauCeti.Probability.arrival T (k + 1) ω ≤ t} := by
    have hae : ∀ᵐ ω ∂P,
        ENNReal.ofReal (TauCeti.Probability.renewalCountNat T t ω : ℝ) =
          ∑' k : ℕ, ENNReal.ofReal
            (if TauCeti.Probability.arrival T (k + 1) ω ≤ t then (1 : ℝ) else 0) :=
      hae_arr.mono fun ω hω ↦ by
        simpa [TauCeti.Probability.completedRenewalReward_const] using
          ofReal_completedRenewalReward_eq_tsum (R := fun _ _ ↦ (1 : ℝ)) hω
            (fun _ ↦ zero_le_one) t
    have hg_meas (k : ℕ) : Measurable fun ω ↦
        ENNReal.ofReal (if TauCeti.Probability.arrival T (k + 1) ω ≤ t then (1 : ℝ) else 0) :=
      (Measurable.ite
        (measurableSet_le (TauCeti.Probability.measurable_arrival hT_meas (k + 1))
          measurable_const) measurable_const measurable_const).ennreal_ofReal
    rw [lintegral_congr_ae hae, lintegral_tsum fun k ↦ (hg_meas k).aemeasurable]
    refine tsum_congr fun k ↦ ?_
    rw [lintegral_ite_arrival_le_of_indepFun (P := P) hT_meas measurable_const
      (fun _ ↦ zero_le_one) (integrable_const (1 : ℝ)) k (indepFun_const_right_prob _ (1 : ℝ)) t]
    simp
  have hint_N := integrable_renewalCountNat_real hT_meas hindepT hidT hzero t
  have hlint_eq :
      (∫⁻ ω, ENNReal.ofReal (TauCeti.Probability.completedRenewalReward T Z t ω) ∂P) =
        ENNReal.ofReal (∫ ω, (TauCeti.Probability.renewalCountNat T t ω : ℝ) ∂P) *
          ENNReal.ofReal c₁ := by
    rw [hZ_lint, ← h1_lint,
      ← ofReal_integral_eq_lintegral_ofReal hint_N
        (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)]
  have hZ_aesm : AEStronglyMeasurable (TauCeti.Probability.completedRenewalReward T Z t) P :=
    (TauCeti.Probability.measurable_completedRenewalReward hT_meas hZ_meas t).aestronglyMeasurable
  have hint_Z : Integrable (TauCeti.Probability.completedRenewalReward T Z t) P := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hZ_aesm
      (Filter.Eventually.of_forall fun ω ↦
        TauCeti.Probability.completedRenewalReward_nonneg (fun k ↦ hZ_nonneg k ω) t),
      hlint_eq]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  have hint_Z_eq :
      (∫ ω, TauCeti.Probability.completedRenewalReward T Z t ω ∂P) =
        (∫ ω, (TauCeti.Probability.renewalCountNat T t ω : ℝ) ∂P) * c₁ := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun ω ↦
          TauCeti.Probability.completedRenewalReward_nonneg (fun k ↦ hZ_nonneg k ω) t)
        hZ_aesm,
      hlint_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Nat.cast_nonneg _),
      ENNReal.toReal_ofReal hc₁_nonneg]
  have hΔ_meas : Measurable Δ :=
    Measurable.ite
      (measurableSet_lt measurable_const
        (TauCeti.Probability.measurable_renewalCountNat hT_meas t))
      ((hf.comp (measurable_coupledMiningRound initU initN hξ_meas 0)).sub measurable_const)
      measurable_const
  have hint_Δ : Integrable Δ P :=
    (hint0.sub (integrable_const c₁)).norm.mono' hΔ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Δ]
        split_ifs
        · exact le_rfl
        · simp)
  have hpt_eq : TauCeti.Probability.completedRenewalReward T Y t =
      fun ω ↦ TauCeti.Probability.completedRenewalReward T Z t ω + Δ ω := by
    funext ω
    dsimp only [Δ]
    rw [TauCeti.Probability.completedRenewalReward_def,
      TauCeti.Probability.completedRenewalReward_def]
    cases hn : TauCeti.Probability.renewalCountNat T t ω with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp [Z]
  refine ⟨hpt_eq ▸ hint_Z.add hint_Δ, hint_Δ, ?_⟩
  rw [hpt_eq, integral_add hint_Z hint_Δ, hint_Z_eq]

/-- Finite-horizon integrability of the completed renewal-reward process for the coupled two-stage
mining rounds under nonnegative integrable round observables and independence between round
durations `T` and round innovations `ξ`. -/
theorem integrable_completedRenewalReward_coupledMiningRound [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    {T : ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ k, Measurable (T k)) (hindepT : iIndepFun T P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hTξ : IndepFun (fun ω k ↦ T k ω) (fun ω k ↦ ξ k ω) P)
    {f : MiningRound m → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hint0 : Integrable (fun ω ↦ f (coupledMiningRound initU initN ξ 0 ω)) P)
    (hint1 : Integrable (fun ω ↦ f (coupledMiningRound initU initN ξ 1 ω)) P)
    (t : ℝ≥0) :
    Integrable
      (TauCeti.Probability.completedRenewalReward T
        (fun k ω ↦ f (coupledMiningRound initU initN ξ k ω)) t) P :=
  (coupledRenewalReward_decomp initU initN hξ_meas hindep hid hT_meas hindepT hidT hzero hTξ
    hf_nonneg hint0 hint1 t).1

/-- Expected renewal-reward asymptotic rate for the 1-dependent coupled two-stage round process:
when round durations `T` are independent and identically distributed with `P {ω | T 0 ω = 0} < 1`
and integrable mean, the sequence `T` is independent of the round innovations `ξ`, and
`f : MiningRound m → ℝ` is nonnegative and integrable on rounds `0` and `1`, the expected
reward rate `(∫ ω, completedRenewalReward T (f ∘ coupledMiningRound ...) t ω ∂P) / t` converges to
`(∫ ω, f (coupledMiningRound initU initN ξ 1 ω) ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P)` as `t → ∞`. -/
theorem tendsto_integral_completedRenewalReward_coupledMiningRound_div [IsProbabilityMeasure P]
    (initU : ℕ) (initN : MiningPool m)
    (hξ_meas : ∀ k, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hid : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    {T : ℕ → Ω → ℝ≥0}
    (hT_meas : ∀ k, Measurable (T k)) (hindepT : iIndepFun T P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hTξ : IndepFun (fun ω k ↦ T k ω) (fun ω k ↦ ξ k ω) P)
    {f : MiningRound m → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hint0 : Integrable (fun ω ↦ f (coupledMiningRound initU initN ξ 0 ω)) P)
    (hint1 : Integrable (fun ω ↦ f (coupledMiningRound initU initN ξ 1 ω)) P) :
    Tendsto
      (fun t : ℝ≥0 ↦
        (∫ ω, TauCeti.Probability.completedRenewalReward T
          (fun k ω' ↦ f (coupledMiningRound initU initN ξ k ω')) t ω ∂P) / (t : ℝ))
      atTop
      (𝓝 ((∫ ω, f (coupledMiningRound initU initN ξ 1 ω) ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ f (coupledMiningRound initU initN ξ k ω)
  let c₁ : ℝ := ∫ ω, Y 1 ω ∂P
  let Δ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if 0 < TauCeti.Probability.renewalCountNat T t ω then Y 0 ω - c₁ else 0
  have hdec := fun t ↦ coupledRenewalReward_decomp initU initN hξ_meas hindep hid hT_meas hindepT
    hidT hzero hTξ hf_nonneg hint0 hint1 t
  have hrate_N :
      Tendsto (fun t : ℝ≥0 ↦ (∫ ω, (TauCeti.Probability.renewalCountNat T t ω : ℝ) ∂P) / (t : ℝ))
        atTop (𝓝 ((∫ ω, (T 0 ω : ℝ) ∂P)⁻¹)) := by
    have h := TauCeti.Probability.tendsto_integral_renewalCountNat_div hT_meas hindepT hidT hzero
    rwa [toReal_inv_lintegral_coe_eq_inv_integral hintT] at h
  have hΔ_lim : Tendsto (fun t : ℝ≥0 ↦ (∫ ω, Δ t ω ∂P) / (t : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let B : ℝ := ∫ ω, ‖Y 0 ω - c₁‖ ∂P
    have hB_lim : Tendsto (fun t : ℝ≥0 ↦ B / (t : ℝ)) atTop (𝓝 0) := by
      have h0 :=
        (tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).const_mul B
      rw [mul_zero] at h0
      exact h0.congr fun t ↦ (div_eq_mul_inv B (t : ℝ)).symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_lim
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    rw [norm_div, Real.norm_of_nonneg t.coe_nonneg]
    refine div_le_div_of_nonneg_right ?_ t.coe_nonneg
    calc ‖∫ ω, Δ t ω ∂P‖
        ≤ ∫ ω, ‖Δ t ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖Y 0 ω - c₁‖ ∂P := by
          refine integral_mono (hdec t).2.1.norm (hint0.sub (integrable_const c₁)).norm fun ω ↦ ?_
          dsimp only [Δ]
          split_ifs
          · exact le_rfl
          · simp
  have hmain_lim := (hrate_N.mul_const c₁).add hΔ_lim
  have hlim_eq : (∫ ω, (T 0 ω : ℝ) ∂P)⁻¹ * c₁ + 0 = c₁ / ∫ ω, (T 0 ω : ℝ) ∂P := by ring
  rw [hlim_eq] at hmain_lim
  refine hmain_lim.congr fun t ↦ ?_
  rw [(hdec t).2.2, add_div, mul_div_right_comm]

end TwoStageRenewalReward

end Papers.arxiv_2201_10087
