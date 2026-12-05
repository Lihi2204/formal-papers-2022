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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.StrongLaw
public import PaperLib.Probability.Renewal.Reward.Basic
public import Papers.arxiv_2201_10087.BlockRatios

import Mathlib.MeasureTheory.Measure.Real

/-!
# Law of Large Numbers, Asymptotic Key Ratios, and Growth Rate of Blockchain

This module formalizes Section 5, the asymptotic part of Section 6 (Theorem 4), and Section 7
(Lemma 1 and Theorem 5) of Quan-Lin Li, Yan-Xia Chang, and Chi Zhang, *"Tree Representation,
Growth Rate of Blockchain and Reward Allocation in Ethereum with Multiple Mining Pools"*
(`arXiv:2201.10087v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.10087».MiningRound`: single-round stochastic outcome recording the
  terminated round `TerminatedRound m`, the previous round's uncle count `prevUncleCount` (`N_U`),
  and the pool `nephewMiner` owning the nephew block that opens the round.
- `Papers.«arxiv-2201.10087».condMean`, `Papers.«arxiv-2201.10087».mul_condMean_eq_setIntegral`,
  `Papers.«arxiv-2201.10087».integral_eq_sum_miningPool_condMean`: conditional expectation
  `(∫ ω in A, X ω ∂P) / P.real A` and exact finite-partition total expectation over
  `MiningPool m`.
- `Papers.«arxiv-2201.10087».winCount`, `Papers.«arxiv-2201.10087».winSubseqSum`,
  `Papers.«arxiv-2201.10087».ae_tendsto_winSubseqSum_div_nat`,
  `Papers.«arxiv-2201.10087».ae_tendsto_winCount_atTop`,
  `Papers.«arxiv-2201.10087».ae_tendsto_winSubseqSum_div_winCount`: winning-subsequence counts,
  sums, and strong laws of large numbers.
- `Papers.«arxiv-2201.10087».winProb`, `Papers.«arxiv-2201.10087».ae_tendsto_honest_winCount_div`,
  `Papers.«arxiv-2201.10087».ae_tendsto_dishonest_winCount_div`,
  `Papers.«arxiv-2201.10087».winProb_honest_add_sum_dishonest`: Section 5 Theorem 2.
- `Papers.«arxiv-2201.10087».nephewEventCount`, `Papers.«arxiv-2201.10087».uncleEventCount`,
  `Papers.«arxiv-2201.10087».nephewJointProb`, `Papers.«arxiv-2201.10087».uncleJointProb`,
  `Papers.«arxiv-2201.10087».ae_tendsto_nephewEventCount_div`,
  `Papers.«arxiv-2201.10087».ae_tendsto_uncleEventCount_div`: Section 5 Theorem 3 and all eight
  named specialization limits and probability bounds.
- `Papers.«arxiv-2201.10087».condChainQuality`, `Papers.«arxiv-2201.10087».condMainChainRatio`,
  `Papers.«arxiv-2201.10087».condOrphanBlockRatio`,
  `Papers.«arxiv-2201.10087».condUncleBlockRatio`,
  `Papers.«arxiv-2201.10087».condStaleBlockRatio`,
  `Papers.«arxiv-2201.10087».ae_tendsto_chainQuality_avg`,
  `Papers.«arxiv-2201.10087».ae_tendsto_mainChainRatio_avg`,
  `Papers.«arxiv-2201.10087».ae_tendsto_orphanBlockRatio_avg`,
  `Papers.«arxiv-2201.10087».ae_tendsto_uncleBlockRatio_avg`: Section 6 Theorem 4.
- `Papers.«arxiv-2201.10087».condHonestLen`, `Papers.«arxiv-2201.10087».condForkPos`,
  `Papers.«arxiv-2201.10087».condDishonestLen`, `Papers.«arxiv-2201.10087».condPeggedDishonest`:
  Section 7 Lemma 1 (both full-sample `/ N` and winning-subsequence `/ N_H`, `/ N_i` strong laws).
- `Papers.«arxiv-2201.10087».cumulativeMainChainBlocks`,
  `Papers.«arxiv-2201.10087».expected_mainChainLen_eq`,
  `Papers.«arxiv-2201.10087».ae_tendsto_cumulativeMainChainBlocks_div`,
  `Papers.«arxiv-2201.10087».tendsto_integral_cumulativeMainChainBlocks_div`: Section 7 Theorem 5
  (`equ-1` and `equ-2`) on `TauCeti.Probability.completedRenewalReward`.

## Source correspondence

- `LiC-Tree-2022-0130.tex`, `\label{Sec-5:largenumber}` (lines 797–900): finite-horizon identity
  (lines 813–817), Theorem 2 (lines 827–841), nephew/uncle joint counts and Theorem 3
  (lines 843–900).
- `LiC-Tree-2022-0130.tex`, `\label{Sec-6:ratios}` (lines 1049–1153): Theorem 4 and its two-case
  winning-subsequence proof.
- `LiC-Tree-2022-0130.tex`, `\label{Sec-7:growthrate}` (lines 1154–1275): Lemma 1 (lines 1170–1195)
  and Theorem 5 Equations `(equ-1)` and `(equ-2)` (lines 1217–1275).

## Formalization notes

In Section 7 Lemma 1 (`LiC-Tree-2022-0130.tex`, lines 1173–1195), `\overline{v}`, `\overline{k}_i`,
`\overline{l}_i`, and `\overline{\varphi}_i` are written as full-sample `/ N` averages, whereas
`E[M_1] = p_H \cdot \overline{v} + \sum_{i=1}^m p_i \cdot (\overline{k}_i + \overline{\varphi}_i)`
in Theorem 5 (line 1231) and the Case one / Case two steps of Theorem 6 (lines 1569 and 1617) use
the conditional winning-round means (`condHonestLen`, `condForkPos`, `condPeggedDishonest`) over
winning subsequences `/ N_H` and `/ N_i`. Both the full-sample `/ N` limits and the
winning-subsequence `/ N_H`, `/ N_i` conditional-mean limits are proved below; see
`README.md#formalization-notes` and `Papers/arxiv-2201.10087/Errata.lean`.
-/

public section

namespace Papers.arxiv_2201_10087

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-! ### Single-round stochastic carrier `MiningRound` and conditional expectation API -/

/-- Complete stochastic record of a single round of PoW Ethereum mining competition:
the terminated round outcome `round`, the uncle count `prevUncleCount` (`N_U`) from the previous
round referenced by the opening nephew block, and the pool `nephewMiner` owning that nephew block.
-/
@[ext]
structure MiningRound (m : ℕ) : Type where
  /-- Terminated round tree, winning pool, and pegged dishonest block count `φ_i`. -/
  round : TerminatedRound m
  /-- Number `N_U` of uncle blocks in the previous round referenced by the nephew block. -/
  prevUncleCount : ℕ
  /-- Mining pool owning the nephew block that opens this round. -/
  nephewMiner : MiningPool m
  deriving DecidableEq

/-- Canonical two-block-honest round with zero previous uncles and an honest nephew block. -/
def MiningRound.defaultHonest (m : ℕ) : MiningRound m where
  round := TerminatedRound.defaultHonest m
  prevUncleCount := 0
  nephewMiner := .honest

@[simp]
theorem MiningRound.defaultHonest_round (m : ℕ) :
    (MiningRound.defaultHonest m).round = TerminatedRound.defaultHonest m := by rfl

@[simp]
theorem MiningRound.defaultHonest_prevUncleCount (m : ℕ) :
    (MiningRound.defaultHonest m).prevUncleCount = 0 := by rfl

@[simp]
theorem MiningRound.defaultHonest_nephewMiner (m : ℕ) :
    (MiningRound.defaultHonest m).nephewMiner = .honest := by rfl

instance instInhabitedMiningRound (m : ℕ) : Inhabited (MiningRound m) :=
  ⟨MiningRound.defaultHonest m⟩

instance instCountableMiningRound (m : ℕ) : Countable (MiningRound m) := by
  have hinj : Function.Injective
      (fun x : MiningRound m ↦ (x.round, x.prevUncleCount, x.nephewMiner)) := by
    intro x₁ x₂ h
    simp only [Prod.mk.injEq] at h
    exact MiningRound.ext h.1 h.2.1 h.2.2
  exact hinj.countable

instance instMeasurableSpaceMiningRound (m : ℕ) : MeasurableSpace (MiningRound m) := ⊤

instance instDiscreteMeasurableSpaceMiningRound (m : ℕ) :
    DiscreteMeasurableSpace (MiningRound m) := ⟨fun _ ↦ trivial⟩

section CondMean

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Elementary conditional expectation `𝔼[X | A] = (∫ ω in A, X ω ∂P) / P.real A` of `X` given an
event `A` (`0` when `P.real A = 0` by real division convention). -/
noncomputable def condMean (P : Measure Ω) (A : Set Ω) (X : Ω → ℝ) : ℝ :=
  (∫ ω in A, X ω ∂P) / P.real A

theorem condMean_def (P : Measure Ω) (A : Set Ω) :
    condMean P A = fun X ↦ (∫ ω in A, X ω ∂P) / P.real A := by rfl

@[simp]
theorem condMean_apply (P : Measure Ω) (A : Set Ω) (X : Ω → ℝ) :
    condMean P A X = (∫ ω in A, X ω ∂P) / P.real A := by rfl

/-- Unconditional product identity `P.real A * condMean P A X = ∫ ω in A, X ω ∂P`, holding even
when `P.real A = 0`. -/
theorem mul_condMean_eq_setIntegral (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω)
    (X : Ω → ℝ) : P.real A * condMean P A X = ∫ ω in A, X ω ∂P := by
  rw [condMean_apply]
  by_cases hA : P.real A = 0
  · have hPA : P A = 0 := (measureReal_eq_zero_iff).mp hA
    simp [hA, Measure.restrict_eq_zero.mpr hPA]
  · exact mul_div_cancel₀ _ hA

theorem condMean_eq_of_eqOn {P : Measure Ω} {A : Set Ω} (hA : NullMeasurableSet A P)
    {X Y : Ω → ℝ} (hXY : Set.EqOn X Y A) : condMean P A X = condMean P A Y := by
  rw [condMean_apply, condMean_apply, setIntegral_congr_fun₀ hA hXY]

theorem condMean_add {P : Measure Ω} {A : Set Ω} {X Y : Ω → ℝ}
    (hX : IntegrableOn X A P) (hY : IntegrableOn Y A P) :
    condMean P A (fun ω ↦ X ω + Y ω) = condMean P A X + condMean P A Y := by
  rw [condMean_apply, condMean_apply, condMean_apply, integral_add hX hY, add_div]

theorem condMean_const_of_ne_zero {P : Measure Ω} {A : Set Ω} (hA : P.real A ≠ 0) (c : ℝ) :
    condMean P A (fun _ ↦ c) = c := by
  rw [condMean_apply, setIntegral_const, smul_eq_mul, mul_div_cancel_left₀ c hA]

private lemma nullMeasurableSet_preimage_of_discrete {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure Ω} {W : Ω → α} (hW : AEMeasurable W P)
    (S : Set α) : NullMeasurableSet (W ⁻¹' S) P :=
  (hW.measurable_mk (MeasurableSet.of_discrete (s := S))).nullMeasurableSet.congr
    (hW.ae_eq_mk.symm.mono fun _ hω ↦ by simp only [Set.mem_preimage, hω])

private lemma aemeasurable_comp_miningRound {α : Type*} [MeasurableSpace α] {P : Measure Ω}
    {X : Ω → MiningRound m} (hX : AEMeasurable X P) (f : MiningRound m → α) :
    AEMeasurable (fun ω ↦ f (X ω)) P :=
  (Measurable.of_discrete (f := f)).comp_aemeasurable hX

private lemma integral_biUnion_finset_nullMeasurable {ι : Type*} {P : Measure Ω} {f : Ω → ℝ}
    (t : Finset ι) {s : ι → Set Ω} (hs : ∀ i ∈ t, NullMeasurableSet (s i) P)
    (hdisj : Set.PairwiseDisjoint (↑t) s) (hf : ∀ i ∈ t, IntegrableOn f (s i) P) :
    ∫ ω in ⋃ i ∈ t, s i, f ω ∂P = ∑ i ∈ t, ∫ ω in s i, f ω ∂P := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwiseDisjoint_insert,
      Finset.set_biUnion_insert] at hs hf hdisj ⊢
    have hdisj_au : AEDisjoint P (s a) (⋃ i ∈ u, s i) :=
      (Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj.2 i hi (ne_of_mem_of_not_mem hi hau).symm).aedisjoint
    have hmeas_u : NullMeasurableSet (⋃ i ∈ u, s i) P :=
      NullMeasurableSet.biUnion u.countable_toSet fun i hi ↦ hs.2 i hi
    rw [setIntegral_union₀ hdisj_au hmeas_u hf.1 (integrableOn_finset_iUnion.mpr hf.2),
      Finset.sum_insert hau, ih hs.2 hdisj.1 hf.2]

/-- Total expectation decomposed across the `m + 1` outcomes of an a.e.-measurable pool-valued
random variable `W : Ω → MiningPool m`. -/
theorem integral_eq_sum_miningPool_condMean_of_aemeasurable {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hint : Integrable X P)
    {W : Ω → MiningPool m} (hW : AEMeasurable W P) :
    ∫ ω, X ω ∂P =
      P.real {ω | W ω = .honest} * condMean P {ω | W ω = .honest} X +
        ∑ ζ : Fin m, P.real {ω | W ω = .dishonest ζ} *
          condMean P {ω | W ω = .dishonest ζ} X := by
  let s : MiningPool m → Set Ω := fun p ↦ {ω | W ω = p}
  have hs_meas : ∀ p ∈ (Finset.univ : Finset (MiningPool m)), NullMeasurableSet (s p) P :=
    fun p _ ↦ nullMeasurableSet_preimage_of_discrete hW {p}
  have hs_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (MiningPool m))) s :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hs_union : (⋃ p ∈ (Finset.univ : Finset (MiningPool m)), s p) = Set.univ := by
    ext ω; simp [s]
  calc ∫ ω, X ω ∂P
      = ∫ ω in ⋃ p ∈ (Finset.univ : Finset (MiningPool m)), s p, X ω ∂P := by
        rw [hs_union, setIntegral_univ]
    _ = ∑ p : MiningPool m, ∫ ω in s p, X ω ∂P :=
        integral_biUnion_finset_nullMeasurable Finset.univ hs_meas hs_disj
          (fun _ _ ↦ hint.integrableOn)
    _ = ∑ p : MiningPool m, P.real (s p) * condMean P (s p) X :=
        Finset.sum_congr rfl fun p _ ↦ (mul_condMean_eq_setIntegral P (s p) X).symm
    _ = P.real {ω | W ω = .honest} * condMean P {ω | W ω = .honest} X +
          ∑ ζ : Fin m, P.real {ω | W ω = .dishonest ζ} *
            condMean P {ω | W ω = .dishonest ζ} X := sum_miningPool m _

/-- Finite-partition total expectation over `MiningPool m` for a measurable pool selector `W`. -/
theorem integral_eq_sum_miningPool_condMean {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hint : Integrable X P) {W : Ω → MiningPool m} (hW : Measurable W) :
    ∫ ω, X ω ∂P =
      P.real {ω | W ω = .honest} * condMean P {ω | W ω = .honest} X +
        ∑ ζ : Fin m, P.real {ω | W ω = .dishonest ζ} *
          condMean P {ω | W ω = .dishonest ζ} X :=
  integral_eq_sum_miningPool_condMean_of_aemeasurable hint hW.aemeasurable

end CondMean

/-! ### Winning-subsequence counts, sums, and strong laws of large numbers -/

section SubseqSLLN

variable {m : ℕ} {Ω : Type*}

/-- Number of rounds among `0, ..., N - 1` in which pool `p` sets up the main chain (`N_H`, `N_ζ`).
-/
def winCount (R : ℕ → Ω → MiningRound m) (p : MiningPool m) (N : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range N).filter fun r ↦ (R r ω).round.winner = p).card

theorem winCount_def (R : ℕ → Ω → MiningRound m) (p : MiningPool m) :
    winCount R p =
      fun N ω ↦ ((Finset.range N).filter fun r ↦ (R r ω).round.winner = p).card := by rfl

@[simp]
theorem winCount_apply (R : ℕ → Ω → MiningRound m) (p : MiningPool m) (N : ℕ) (ω : Ω) :
    winCount R p N ω =
      ((Finset.range N).filter fun r ↦ (R r ω).round.winner = p).card := by rfl

theorem winCount_le (R : ℕ → Ω → MiningRound m) (p : MiningPool m) (N : ℕ) (ω : Ω) :
    winCount R p N ω ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Partial sum of `f (R r ω)` over rounds `r < N` in which pool `p` sets up the main chain. -/
def winSubseqSum (R : ℕ → Ω → MiningRound m) (p : MiningPool m) (f : MiningRound m → ℝ)
    (N : ℕ) (ω : Ω) : ℝ :=
  ∑ r ∈ (Finset.range N).filter (fun r ↦ (R r ω).round.winner = p), f (R r ω)

theorem winSubseqSum_def (R : ℕ → Ω → MiningRound m) (p : MiningPool m)
    (f : MiningRound m → ℝ) :
    winSubseqSum R p f = fun N ω ↦
      ∑ r ∈ (Finset.range N).filter (fun r ↦ (R r ω).round.winner = p), f (R r ω) := by rfl

@[simp]
theorem winSubseqSum_apply (R : ℕ → Ω → MiningRound m) (p : MiningPool m)
    (f : MiningRound m → ℝ) (N : ℕ) (ω : Ω) :
    winSubseqSum R p f N ω =
      ∑ r ∈ (Finset.range N).filter (fun r ↦ (R r ω).round.winner = p), f (R r ω) := by rfl

theorem winSubseqSum_eq_sum_ite (R : ℕ → Ω → MiningRound m) (p : MiningPool m)
    (f : MiningRound m → ℝ) (N : ℕ) (ω : Ω) :
    winSubseqSum R p f N ω =
      ∑ r ∈ Finset.range N, if (R r ω).round.winner = p then f (R r ω) else 0 := by
  rw [winSubseqSum_apply, Finset.sum_filter]

theorem winSubseqSum_const_one (R : ℕ → Ω → MiningRound m) (p : MiningPool m) (N : ℕ) (ω : Ω) :
    winSubseqSum R p (fun _ ↦ (1 : ℝ)) N ω = (winCount R p N ω : ℝ) := by
  simp [winSubseqSum_apply, winCount_apply]

theorem winSubseqSum_add (R : ℕ → Ω → MiningRound m) (p : MiningPool m)
    (f g : MiningRound m → ℝ) (N : ℕ) (ω : Ω) :
    winSubseqSum R p (fun x ↦ f x + g x) N ω =
      winSubseqSum R p f N ω + winSubseqSum R p g N ω := by
  rw [winSubseqSum_apply, winSubseqSum_apply, winSubseqSum_apply, Finset.sum_add_distrib]

/-- Partitioning the `N`-round sum across winning pools recovers the full `N`-round sum. -/
theorem sum_miningPool_winSubseqSum (R : ℕ → Ω → MiningRound m) (f : MiningRound m → ℝ)
    (N : ℕ) (ω : Ω) :
    winSubseqSum R .honest f N ω + ∑ ζ : Fin m, winSubseqSum R (.dishonest ζ) f N ω =
      ∑ r ∈ Finset.range N, f (R r ω) := by
  rw [← sum_miningPool m (fun p ↦ winSubseqSum R p f N ω)]
  simp_rw [winSubseqSum_eq_sum_ite]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

variable [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_bounded_miningRound [IsProbabilityMeasure P] {X : Ω → MiningRound m}
    (hX : AEMeasurable X P) (g : MiningRound m → ℝ) (C : ℝ) (h0 : ∀ x, 0 ≤ g x)
    (hC : ∀ x, g x ≤ C) : Integrable (fun ω ↦ g (X ω)) P := by
  refine (integrable_const C).mono' (aemeasurable_comp_miningRound hX g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (h0 (X ω))]
  exact hC (X ω)

/-- Strong law of large numbers for `f : MiningRound m → ℝ` along pairwise i.i.d. rounds `R`. -/
theorem ae_tendsto_miningRound_avg {R : ℕ → Ω → MiningRound m}
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (f : MiningRound m → ℝ)
    (hint : Integrable (fun ω ↦ f (R 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ r ∈ Finset.range N, f (R r ω)) / (N : ℝ)) atTop
      (𝓝 (∫ ω, f (R 0 ω) ∂P)) := by
  have hf : Measurable f := Measurable.of_discrete
  exact strong_law_ae_real (fun r ω ↦ f (R r ω)) hint
    (fun i j hij ↦ (hindep hij).comp hf hf) (fun r ↦ (hid r).comp hf)

/-- **Winning-Subsequence SLLN (Normalized by `N`).** -/
theorem ae_tendsto_winSubseqSum_div_nat [IsProbabilityMeasure P] {R : ℕ → Ω → MiningRound m}
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (p : MiningPool m) (f : MiningRound m → ℝ)
    (hint : Integrable (fun ω ↦ f (R 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ winSubseqSum R p f N ω / (N : ℝ)) atTop
      (𝓝 (P.real {ω | (R 0 ω).round.winner = p} *
        condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ f (R 0 ω)))) := by
  let A : Set Ω := {ω | (R 0 ω).round.winner = p}
  let g : MiningRound m → ℝ := fun x ↦ if x.round.winner = p then f x else 0
  have hA : NullMeasurableSet A P :=
    nullMeasurableSet_preimage_of_discrete (hid 0).aemeasurable_fst {x | x.round.winner = p}
  have hg_ind : (fun ω ↦ g (R 0 ω)) = A.indicator (fun ω ↦ f (R 0 ω)) := by
    funext ω; simp [A, g, Set.indicator_apply]
  have hint_g : Integrable (fun ω ↦ g (R 0 ω)) P :=
    hg_ind ▸ hint.integrableOn.integrable_indicator₀ hA
  have hmean_g : ∫ ω, g (R 0 ω) ∂P = P.real A * condMean P A (fun ω ↦ f (R 0 ω)) := by
    rw [hg_ind, integral_indicator₀ hA, mul_condMean_eq_setIntegral]
  filter_upwards [ae_tendsto_miningRound_avg hindep hid g hint_g] with ω hω
  rw [← hmean_g]
  exact hω.congr fun N ↦ by rw [← winSubseqSum_eq_sum_ite]

theorem ae_tendsto_winCount_div_measureReal [IsProbabilityMeasure P]
    {R : ℕ → Ω → MiningRound m} (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (p : MiningPool m) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (winCount R p N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (P.real {ω | (R 0 ω).round.winner = p})) := by
  have h := ae_tendsto_winSubseqSum_div_nat hindep hid p (fun _ ↦ (1 : ℝ))
    (integrable_const (1 : ℝ))
  have hlim : P.real {ω | (R 0 ω).round.winner = p} *
      condMean P {ω | (R 0 ω).round.winner = p} (fun _ ↦ (1 : ℝ)) =
        P.real {ω | (R 0 ω).round.winner = p} := by
    rw [mul_condMean_eq_setIntegral, setIntegral_one_eq_measureReal]
  rw [hlim] at h
  filter_upwards [h] with ω hω
  simpa only [winSubseqSum_const_one] using hω

/-- When pool `p` has nonzero winning probability, `winCount R p N ω → ∞` almost surely. -/
theorem ae_tendsto_winCount_atTop [IsProbabilityMeasure P] {R : ℕ → Ω → MiningRound m}
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {p : MiningPool m}
    (hp : P.real {ω | (R 0 ω).round.winner = p} ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ winCount R p N ω) atTop atTop := by
  have hpos : 0 < P.real {ω | (R 0 ω).round.winner = p} :=
    lt_of_le_of_ne measureReal_nonneg hp.symm
  filter_upwards [ae_tendsto_winCount_div_measureReal hindep hid p] with ω hω
  refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
  refine (tendsto_natCast_atTop_atTop.atTop_mul_pos hpos hω).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')

/-- **Winning-Subsequence SLLN (Normalized by `winCount`).** -/
theorem ae_tendsto_winSubseqSum_div_winCount [IsProbabilityMeasure P]
    {R : ℕ → Ω → MiningRound m} (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {p : MiningPool m}
    (hp : P.real {ω | (R 0 ω).round.winner = p} ≠ 0) (f : MiningRound m → ℝ)
    (hint : Integrable (fun ω ↦ f (R 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ winSubseqSum R p f N ω / (winCount R p N ω : ℝ)) atTop
      (𝓝 (condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ f (R 0 ω)))) := by
  filter_upwards [ae_tendsto_winSubseqSum_div_nat hindep hid p f hint,
    ae_tendsto_winCount_div_measureReal hindep hid p,
    ae_tendsto_winCount_atTop hindep hid hp] with ω hsum hcnt hatTop
  have hdiv := hsum.div hcnt hp
  rw [mul_div_cancel_left₀ _ hp] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hatTop.eventually_gt_atTop 0] with N hN hW
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hW0 : (winCount R p N ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
  dsimp only [Pi.div_apply]
  field_simp [hN0, hW0]

end SubseqSLLN

/-! ### Section 5: The Law of Large Numbers (Theorems 2 and 3) -/

section LawOfLargeNumbers

variable {m : ℕ} {Ω : Type*}

/-- Finite-horizon round-count conservation `N_H + ∑_{ζ=1}^m N_ζ = N`. -/
theorem winCount_honest_add_sum_dishonest (R : ℕ → Ω → MiningRound m) (N : ℕ) (ω : Ω) :
    winCount R .honest N ω + ∑ ζ : Fin m, winCount R (.dishonest ζ) N ω = N := by
  have h := sum_miningPool_winSubseqSum R (fun _ ↦ (1 : ℝ)) N ω
  simp only [winSubseqSum_const_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at h
  exact_mod_cast h

/-- Finite-horizon relative-frequency identity `N_H / N + ∑_{ζ=1}^m (N_ζ / N) = 1` for `N ≠ 0`. -/
theorem winCount_div_honest_add_sum_dishonest (R : ℕ → Ω → MiningRound m) {N : ℕ} (hN : N ≠ 0)
    (ω : Ω) :
    (winCount R .honest N ω : ℝ) / (N : ℝ) +
      ∑ ζ : Fin m, (winCount R (.dishonest ζ) N ω : ℝ) / (N : ℝ) = 1 := by
  rw [← Finset.sum_div, ← add_div]
  have htot : (winCount R .honest N ω : ℝ) +
      ∑ ζ : Fin m, (winCount R (.dishonest ζ) N ω : ℝ) = (N : ℝ) := by
    exact_mod_cast winCount_honest_add_sum_dishonest R N ω
  rw [htot, div_self (Nat.cast_ne_zero.mpr hN)]

/-- Number `N_{w, p}^{(N)}` of rounds `< N` where `w` wins the main chain and `p` owns the nephew
block. -/
def nephewEventCount (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) (N : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range N).filter fun r ↦ (R r ω).round.winner = w ∧ (R r ω).nephewMiner = p).card

theorem nephewEventCount_def (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) :
    nephewEventCount R w p = fun N ω ↦
      ((Finset.range N).filter fun r ↦
        (R r ω).round.winner = w ∧ (R r ω).nephewMiner = p).card := by rfl

@[simp]
theorem nephewEventCount_apply (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) (N : ℕ)
    (ω : Ω) :
    nephewEventCount R w p N ω =
      ((Finset.range N).filter fun r ↦
        (R r ω).round.winner = w ∧ (R r ω).nephewMiner = p).card := by rfl

/-- Number `N_{w, p}^{(U)}` of rounds `< N` where `w` wins the main chain and `p` contributes an
uncle block. -/
def uncleEventCount (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) (N : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range N).filter fun r ↦
    (R r ω).round.winner = w ∧ ((R r ω).round.poolUncleBlock p).isSome).card

theorem uncleEventCount_def (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) :
    uncleEventCount R w p = fun N ω ↦
      ((Finset.range N).filter fun r ↦
        (R r ω).round.winner = w ∧ ((R r ω).round.poolUncleBlock p).isSome).card := by rfl

@[simp]
theorem uncleEventCount_apply (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) (N : ℕ) (ω : Ω) :
    uncleEventCount R w p N ω =
      ((Finset.range N).filter fun r ↦
        (R r ω).round.winner = w ∧ ((R r ω).round.poolUncleBlock p).isSome).card := by rfl

theorem uncleEventCount_self_eq_zero (R : ℕ → Ω → MiningRound m) (w : MiningPool m) (N : ℕ)
    (ω : Ω) : uncleEventCount R w w N ω = 0 := by
  rw [uncleEventCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro r _ ⟨hw, hsome⟩
  cases w with
  | honest => simp [TerminatedRound.poolUncleBlock_honest_of_honest _ hw] at hsome
  | dishonest i => simp [TerminatedRound.poolUncleBlock_dishonest_of_dishonest _ hw] at hsome

variable [MeasurableSpace Ω]

/-- Single-round main-chain winning probability `p_w = P.real {winner = w}`. -/
noncomputable def winProb (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (p : MiningPool m) : ℝ :=
  P.real {ω | (R 0 ω).round.winner = p}

theorem winProb_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    winProb P R = fun p ↦ P.real {ω | (R 0 ω).round.winner = p} := by rfl

@[simp]
theorem winProb_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (p : MiningPool m) :
    winProb P R p = P.real {ω | (R 0 ω).round.winner = p} := by rfl

theorem winProb_nonneg (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (p : MiningPool m) :
    0 ≤ winProb P R p := measureReal_nonneg

theorem winProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) : winProb P R p ≤ 1 := by
  rw [winProb_apply]
  exact (measureReal_mono (Set.subset_univ _)).trans (by simp)

/-- Joint probability `q_{w, p}^{(N)}` that `w` wins the main chain and `p` owns the nephew block.
-/
noncomputable def nephewJointProb (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w p : MiningPool m) : ℝ :=
  P.real {ω | (R 0 ω).round.winner = w ∧ (R 0 ω).nephewMiner = p}

theorem nephewJointProb_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    nephewJointProb P R =
      fun w p ↦ P.real {ω | (R 0 ω).round.winner = w ∧ (R 0 ω).nephewMiner = p} := by rfl

@[simp]
theorem nephewJointProb_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) :
    nephewJointProb P R w p =
      P.real {ω | (R 0 ω).round.winner = w ∧ (R 0 ω).nephewMiner = p} := by rfl

/-- Joint probability `q_{w, p}^{(U)}` that `w` wins the main chain and `p` contributes an uncle
block. -/
noncomputable def uncleJointProb (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w p : MiningPool m) : ℝ :=
  P.real {ω | (R 0 ω).round.winner = w ∧ ((R 0 ω).round.poolUncleBlock p).isSome}

theorem uncleJointProb_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    uncleJointProb P R = fun w p ↦
      P.real {ω | (R 0 ω).round.winner = w ∧ ((R 0 ω).round.poolUncleBlock p).isSome} := by rfl

@[simp]
theorem uncleJointProb_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) :
    uncleJointProb P R w p =
      P.real {ω | (R 0 ω).round.winner = w ∧ ((R 0 ω).round.poolUncleBlock p).isSome} := by rfl

theorem uncleJointProb_self_eq_zero (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (w : MiningPool m) : uncleJointProb P R w w = 0 := by
  rw [uncleJointProb_apply]
  have hemp : {ω : Ω | (R 0 ω).round.winner = w ∧
      ((R 0 ω).round.poolUncleBlock w).isSome} = ∅ := by
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw, hsome⟩
    cases w with
    | honest => simp [TerminatedRound.poolUncleBlock_honest_of_honest _ hw] at hsome
    | dishonest i => simp [TerminatedRound.poolUncleBlock_dishonest_of_dishonest _ hw] at hsome
  simp [hemp]

theorem nephewJointProb_nonneg (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) :
    0 ≤ nephewJointProb P R w p := measureReal_nonneg

theorem uncleJointProb_nonneg (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) :
    0 ≤ uncleJointProb P R w p := measureReal_nonneg

theorem nephewJointProb_le_winProb (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) :
    nephewJointProb P R w p ≤ winProb P R w :=
  measureReal_mono fun _ h ↦ h.1

theorem nephewJointProb_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) : nephewJointProb P R w p ≤ 1 :=
  (nephewJointProb_le_winProb P R w p).trans (winProb_le_one P R w)

theorem uncleJointProb_le_winProb (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) :
    uncleJointProb P R w p ≤ winProb P R w :=
  measureReal_mono fun _ h ↦ h.1

theorem uncleJointProb_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℕ → Ω → MiningRound m) (w p : MiningPool m) : uncleJointProb P R w p ≤ 1 :=
  (uncleJointProb_le_winProb P R w p).trans (winProb_le_one P R w)

variable {P : Measure Ω} [IsProbabilityMeasure P] {R : ℕ → Ω → MiningRound m}

/-- Almost-sure strong law of large numbers for the empirical win frequency of pool `p`:
`(winCount R p N ω : ℝ) / N → winProb P R p` almost surely. -/
theorem ae_tendsto_winCount_div (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (p : MiningPool m) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (winCount R p N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (winProb P R p)) :=
  ae_tendsto_winCount_div_measureReal hindep hid p

/-- Almost-sure strong law of large numbers for the honest pool win frequency `N_H / N → p_H`. -/
theorem ae_tendsto_honest_winCount_div (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (winCount R .honest N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (winProb P R .honest)) :=
  ae_tendsto_winCount_div hindep hid .honest

/-- Almost-sure strong law of large numbers for dishonest pool `ζ`'s win frequency
`N_ζ / N → p_ζ`. -/
theorem ae_tendsto_dishonest_winCount_div (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (ζ : Fin m) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (winCount R (.dishonest ζ) N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (winProb P R (.dishonest ζ))) :=
  ae_tendsto_winCount_div hindep hid (.dishonest ζ)

/-- Probability conservation over all `m + 1` mining pools: `p_H + ∑_{ζ=1}^m p_ζ = 1`. -/
theorem winProb_honest_add_sum_dishonest (hR0 : AEMeasurable (R 0) P) :
    winProb P R .honest + ∑ ζ : Fin m, winProb P R (.dishonest ζ) = 1 := by
  have hW := aemeasurable_comp_miningRound hR0 (fun x ↦ x.round.winner)
  have h := integral_eq_sum_miningPool_condMean_of_aemeasurable (integrable_const (1 : ℝ)) hW
  rw [integral_const, probReal_univ, one_smul] at h
  simp only [mul_condMean_eq_setIntegral, setIntegral_one_eq_measureReal] at h
  simp only [← winProb_apply] at h
  exact h.symm

private lemma ae_tendsto_event_card_div (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (E : MiningRound m → Prop) [DecidablePred E] :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (((Finset.range N).filter fun r ↦ E (R r ω)).card : ℝ) / (N : ℝ)) atTop
      (𝓝 (P.real {ω | E (R 0 ω)})) := by
  let g : MiningRound m → ℝ := fun x ↦ if E x then 1 else 0
  have hA : NullMeasurableSet {ω | E (R 0 ω)} P :=
    nullMeasurableSet_preimage_of_discrete (hid 0).aemeasurable_fst {x | E x}
  have hg_ind : (fun ω ↦ g (R 0 ω)) = {ω | E (R 0 ω)}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω; simp [g, Set.indicator_apply]
  have hint : Integrable (fun ω ↦ g (R 0 ω)) P :=
    integrable_bounded_miningRound (hid 0).aemeasurable_fst g 1
      (fun x ↦ by dsimp [g]; split_ifs <;> norm_num)
      (fun x ↦ by dsimp [g]; split_ifs <;> norm_num)
  have hmean : ∫ ω, g (R 0 ω) ∂P = P.real {ω | E (R 0 ω)} := by
    rw [hg_ind, integral_indicator₀ hA, setIntegral_one_eq_measureReal]
  filter_upwards [ae_tendsto_miningRound_avg hindep hid g hint] with ω hω
  rw [← hmean]
  exact hω.congr fun N ↦ by congr 1; simp [g, Finset.sum_boole]

/-- Almost-sure convergence of the joint nephew-block frequency:
`nephewEventCount R w p N ω / N → nephewJointProb P R w p`. -/
theorem ae_tendsto_nephewEventCount_div (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (w p : MiningPool m) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (nephewEventCount R w p N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (nephewJointProb P R w p)) :=
  ae_tendsto_event_card_div hindep hid (fun x ↦ x.round.winner = w ∧ x.nephewMiner = p)

/-- Almost-sure convergence of the joint uncle-block frequency:
`uncleEventCount R w p N ω / N → uncleJointProb P R w p`. -/
theorem ae_tendsto_uncleEventCount_div (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (w p : MiningPool m) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (uncleEventCount R w p N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (uncleJointProb P R w p)) :=
  ae_tendsto_event_card_div hindep hid
    (fun x ↦ x.round.winner = w ∧ (x.round.poolUncleBlock p).isSome)

/-- Almost-sure limit `N_{H, H}^{(N)} / N → q_{H, H}^{(N)}` for an honest win with an honest
nephew block. -/
theorem ae_tendsto_honest_honest_nephewEventCount_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (nephewEventCount R .honest .honest N ω : ℝ) / (N : ℝ))
      atTop (𝓝 (nephewJointProb P R .honest .honest)) :=
  ae_tendsto_nephewEventCount_div hindep hid .honest .honest

/-- Almost-sure limit `N_{H, i}^{(N)} / N → q_{H, i}^{(N)}` for an honest win with dishonest
pool `i`'s nephew block. -/
theorem ae_tendsto_honest_dishonest_nephewEventCount_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (i : Fin m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (nephewEventCount R .honest (.dishonest i) N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (nephewJointProb P R .honest (.dishonest i))) :=
  ae_tendsto_nephewEventCount_div hindep hid .honest (.dishonest i)

/-- Almost-sure limit `N_{H, i}^{(U)} / N → q_{H, i}^{(U)}` for an honest win with an uncle
block mined by dishonest pool `i`. -/
theorem ae_tendsto_honest_dishonest_uncleEventCount_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (i : Fin m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (uncleEventCount R .honest (.dishonest i) N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (uncleJointProb P R .honest (.dishonest i))) :=
  ae_tendsto_uncleEventCount_div hindep hid .honest (.dishonest i)

/-- Almost-sure limit `N_{ζ, ζ}^{(N)} / N → q_{ζ, ζ}^{(N)}` for a win by dishonest pool `ζ`
with its own nephew block. -/
theorem ae_tendsto_dishonest_self_nephewEventCount_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (ζ : Fin m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (nephewEventCount R (.dishonest ζ) (.dishonest ζ) N ω : ℝ) / (N : ℝ))
      atTop (𝓝 (nephewJointProb P R (.dishonest ζ) (.dishonest ζ))) :=
  ae_tendsto_nephewEventCount_div hindep hid (.dishonest ζ) (.dishonest ζ)

/-- Almost-sure limit `N_{ζ, H}^{(N)} / N → q_{ζ, H}^{(N)}` for a win by dishonest pool `ζ` with
an honest nephew block. -/
theorem ae_tendsto_dishonest_honest_nephewEventCount_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (ζ : Fin m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (nephewEventCount R (.dishonest ζ) .honest N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (nephewJointProb P R (.dishonest ζ) .honest)) :=
  ae_tendsto_nephewEventCount_div hindep hid (.dishonest ζ) .honest

/-- Almost-sure limit `N_{ζ, H}^{(U)} / N → q_{ζ, H}^{(U)}` for a win by dishonest pool `ζ` with
an honest uncle block. -/
theorem ae_tendsto_dishonest_honest_uncleEventCount_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (ζ : Fin m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (uncleEventCount R (.dishonest ζ) .honest N ω : ℝ) / (N : ℝ)) atTop
      (𝓝 (uncleJointProb P R (.dishonest ζ) .honest)) :=
  ae_tendsto_uncleEventCount_div hindep hid (.dishonest ζ) .honest

/-- Almost-sure limit `N_{ζ, i}^{(N)} / N → q_{ζ, i}^{(N)}` for a win by dishonest pool `ζ` with
dishonest pool `i`'s nephew block. -/
theorem ae_tendsto_dishonest_dishonest_nephewEventCount_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (ζ i : Fin m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (nephewEventCount R (.dishonest ζ) (.dishonest i) N ω : ℝ) / (N : ℝ))
      atTop (𝓝 (nephewJointProb P R (.dishonest ζ) (.dishonest i))) :=
  ae_tendsto_nephewEventCount_div hindep hid (.dishonest ζ) (.dishonest i)

/-- Almost-sure limit `N_{ζ, i}^{(U)} / N → q_{ζ, i}^{(U)}` for a win by dishonest pool `ζ` with
an uncle block mined by dishonest pool `i`. -/
theorem ae_tendsto_dishonest_dishonest_uncleEventCount_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (ζ i : Fin m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (uncleEventCount R (.dishonest ζ) (.dishonest i) N ω : ℝ) / (N : ℝ))
      atTop (𝓝 (uncleJointProb P R (.dishonest ζ) (.dishonest i))) :=
  ae_tendsto_uncleEventCount_div hindep hid (.dishonest ζ) (.dishonest i)

/-- Partition of `winProb P R w` across the nephew-block owner `p : MiningPool m`. -/
theorem sum_nephewJointProb_eq_winProb (hR0 : AEMeasurable (R 0) P) (w : MiningPool m) :
    nephewJointProb P R w .honest +
      ∑ i : Fin m, nephewJointProb P R w (.dishonest i) = winProb P R w := by
  let X : Ω → ℝ := {ω | (R 0 ω).round.winner = w}.indicator (fun _ ↦ (1 : ℝ))
  have hAw : NullMeasurableSet {ω | (R 0 ω).round.winner = w} P :=
    nullMeasurableSet_preimage_of_discrete hR0 {x | x.round.winner = w}
  have hintX : Integrable X P := (integrable_const (1 : ℝ)).integrableOn.integrable_indicator₀ hAw
  have hN := aemeasurable_comp_miningRound hR0 (fun x ↦ x.nephewMiner)
  have h := integral_eq_sum_miningPool_condMean_of_aemeasurable hintX hN
  have hterm (p : MiningPool m) :
      P.real {ω | (R 0 ω).nephewMiner = p} *
          condMean P {ω | (R 0 ω).nephewMiner = p} X = nephewJointProb P R w p := by
    have hAp : NullMeasurableSet {ω | (R 0 ω).nephewMiner = p} P :=
      nullMeasurableSet_preimage_of_discrete hR0 {x | x.nephewMiner = p}
    have hAwp : NullMeasurableSet
        {ω | (R 0 ω).round.winner = w ∧ (R 0 ω).nephewMiner = p} P :=
      nullMeasurableSet_preimage_of_discrete hR0
        {x | x.round.winner = w ∧ x.nephewMiner = p}
    have hind_eq : {ω | (R 0 ω).nephewMiner = p}.indicator X =
        {ω | (R 0 ω).round.winner = w ∧ (R 0 ω).nephewMiner = p}.indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω; by_cases hp : (R 0 ω).nephewMiner = p <;>
        by_cases hw : (R 0 ω).round.winner = w <;> simp [X, hp, hw]
    rw [mul_condMean_eq_setIntegral, ← integral_indicator₀ hAp, hind_eq,
      integral_indicator₀ hAwp, setIntegral_one_eq_measureReal, nephewJointProb_apply]
  simp only [hterm] at h
  dsimp only [X] at h
  rw [integral_indicator₀ hAw, setIntegral_one_eq_measureReal, ← winProb_apply] at h
  exact h.symm

end LawOfLargeNumbers

/-! ### Section 6: Asymptotic Key Ratios of Ethereum (Theorem 4) -/

section AsymptoticRatios

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional mean chain quality `\overline{c}_{Q, p}` given that pool `p` wins. -/
noncomputable def condChainQuality (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.chainQuality)

theorem condChainQuality_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condChainQuality P R = fun p ↦
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.chainQuality) := by rfl

@[simp]
theorem condChainQuality_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (p : MiningPool m) :
    condChainQuality P R p =
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.chainQuality) := by rfl

/-- Conditional mean main-chain length ratio `\overline{r}_{M, p}` given that pool `p` wins. -/
noncomputable def condMainChainRatio (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.mainChainRatio)

theorem condMainChainRatio_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condMainChainRatio P R = fun p ↦
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.mainChainRatio) := by rfl

@[simp]
theorem condMainChainRatio_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (p : MiningPool m) :
    condMainChainRatio P R p =
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.mainChainRatio) := by rfl

/-- Conditional mean orphan block ratio `\overline{r}_{O, p}` given that pool `p` wins. -/
noncomputable def condOrphanBlockRatio (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.orphanBlockRatio)

theorem condOrphanBlockRatio_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condOrphanBlockRatio P R = fun p ↦
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.orphanBlockRatio) := by rfl

@[simp]
theorem condOrphanBlockRatio_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) :
    condOrphanBlockRatio P R p =
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.orphanBlockRatio) := by rfl

/-- Conditional mean uncle block ratio `\overline{r}_{U, p}` given that pool `p` wins. -/
noncomputable def condUncleBlockRatio (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.uncleBlockRatio)

theorem condUncleBlockRatio_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condUncleBlockRatio P R = fun p ↦
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.uncleBlockRatio) := by rfl

@[simp]
theorem condUncleBlockRatio_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) :
    condUncleBlockRatio P R p =
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.uncleBlockRatio) := by rfl

/-- Conditional mean stale block ratio `\overline{r}_{S, p}` given that pool `p` wins. -/
noncomputable def condStaleBlockRatio (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.staleBlockRatio)

theorem condStaleBlockRatio_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condStaleBlockRatio P R = fun p ↦
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.staleBlockRatio) := by rfl

@[simp]
theorem condStaleBlockRatio_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (p : MiningPool m) :
    condStaleBlockRatio P R p =
      condMean P {ω | (R 0 ω).round.winner = p} (fun ω ↦ (R 0 ω).round.staleBlockRatio) := by rfl

variable {P : Measure Ω} [IsProbabilityMeasure P] {R : ℕ → Ω → MiningRound m}

/-- Since `chainQuality = 1` whenever `.honest` wins,
`winProb P R .honest * condChainQuality P R .honest = winProb P R .honest`. -/
theorem winProb_honest_mul_condChainQuality_honest (hR0 : AEMeasurable (R 0) P) :
    winProb P R .honest * condChainQuality P R .honest = winProb P R .honest := by
  have hA : NullMeasurableSet {ω | (R 0 ω).round.winner = .honest} P :=
    nullMeasurableSet_preimage_of_discrete hR0 {x | x.round.winner = .honest}
  rw [winProb_apply, condChainQuality_apply, mul_condMean_eq_setIntegral,
    setIntegral_congr_fun₀ hA fun ω hω ↦ (R 0 ω).round.chainQuality_of_honest hω,
    setIntegral_one_eq_measureReal]

theorem condChainQuality_honest_of_winProb_ne_zero (hR0 : AEMeasurable (R 0) P)
    (hp : winProb P R .honest ≠ 0) : condChainQuality P R .honest = 1 :=
  mul_left_cancel₀ hp ((winProb_honest_mul_condChainQuality_honest hR0).trans (mul_one _).symm)

/-- Almost-sure convergence of the honest-win chain-quality contribution:
`winSubseqSum R .honest (·.round.chainQuality) N ω / N → p_H` almost surely. -/
theorem ae_tendsto_honest_winSubseqSum_chainQuality_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ winSubseqSum R .honest (fun x ↦ x.round.chainQuality) N ω / (N : ℝ)) atTop
      (𝓝 (winProb P R .honest)) := by
  have hint := integrable_bounded_miningRound (hid 0).aemeasurable_fst
    (fun x ↦ x.round.chainQuality) 1
    (fun x ↦ x.round.chainQuality_nonneg) (fun x ↦ x.round.chainQuality_le_one)
  have h := ae_tendsto_winSubseqSum_div_nat hindep hid .honest
    (fun x ↦ x.round.chainQuality) hint
  simpa only [← winProb_apply, ← condChainQuality_apply,
    winProb_honest_mul_condChainQuality_honest (hid 0).aemeasurable_fst] using h

/-- Almost-sure convergence of the dishonest-pool winning-subsequence chain quality (with `N_ζ`
denominator) when `p_ζ ≠ 0`. -/
theorem ae_tendsto_dishonest_winSubseqSum_chainQuality_div_winCount
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {ζ : Fin m}
    (hζ : winProb P R (.dishonest ζ) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ winSubseqSum R (.dishonest ζ) (fun x ↦ x.round.chainQuality) N ω /
        (winCount R (.dishonest ζ) N ω : ℝ)) atTop
      (𝓝 (condChainQuality P R (.dishonest ζ))) :=
  ae_tendsto_winSubseqSum_div_winCount hindep hid hζ (fun x ↦ x.round.chainQuality)
    (integrable_bounded_miningRound (hid 0).aemeasurable_fst (fun x ↦ x.round.chainQuality) 1
      (fun x ↦ x.round.chainQuality_nonneg) (fun x ↦ x.round.chainQuality_le_one))

/-- Almost-sure convergence of the `/ N`-normalized dishonest-pool chain-quality contribution to
`p_ζ * \overline{c}_{Q, ζ}`. -/
theorem ae_tendsto_dishonest_winSubseqSum_chainQuality_div
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (ζ : Fin m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        winSubseqSum R (.dishonest ζ) (fun x ↦ x.round.chainQuality) N ω / (N : ℝ)) atTop
      (𝓝 (winProb P R (.dishonest ζ) * condChainQuality P R (.dishonest ζ))) :=
  ae_tendsto_winSubseqSum_div_nat hindep hid (.dishonest ζ) (fun x ↦ x.round.chainQuality)
    (integrable_bounded_miningRound (hid 0).aemeasurable_fst (fun x ↦ x.round.chainQuality) 1
      (fun x ↦ x.round.chainQuality_nonneg) (fun x ↦ x.round.chainQuality_le_one))

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j u hju ih =>
    simp only [Finset.forall_mem_insert, Finset.sum_insert hju] at hf ⊢
    exact hf.1.add (ih hf.2)

private lemma ae_tendsto_unit_ratio_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (g : MiningRound m → ℝ)
    (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ (∑ r ∈ Finset.range N, g (R r ω)) / (N : ℝ)) atTop
      (𝓝 (winProb P R .honest *
          condMean P {ω | (R 0 ω).round.winner = .honest} (fun ω ↦ g (R 0 ω)) +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) *
          condMean P {ω | (R 0 ω).round.winner = .dishonest ζ} (fun ω ↦ g (R 0 ω)))) := by
  have hint := integrable_bounded_miningRound (hid 0).aemeasurable_fst g 1 h0 h1
  have hhon := ae_tendsto_winSubseqSum_div_nat hindep hid .honest g hint
  have hdis : ∀ᵐ ω ∂P, ∀ ζ : Fin m, Tendsto
      (fun N : ℕ ↦ winSubseqSum R (.dishonest ζ) g N ω / (N : ℝ)) atTop
      (𝓝 (winProb P R (.dishonest ζ) *
        condMean P {ω | (R 0 ω).round.winner = .dishonest ζ} (fun ω ↦ g (R 0 ω)))) :=
    ae_all_iff.mpr fun ζ ↦ ae_tendsto_winSubseqSum_div_nat hindep hid (.dishonest ζ) g hint
  filter_upwards [hhon, hdis] with ω hωh hωd
  rw [winProb_apply]
  refine (hωh.add (tendsto_sum_finset Finset.univ fun ζ _ ↦ hωd ζ)).congr fun N ↦ ?_
  rw [← Finset.sum_div, ← add_div, sum_miningPool_winSubseqSum]

/-- Almost-sure strong law of large numbers for empirical chain quality:
`(∑_{r < N} c_Q^{(r)}) / N → p_H + ∑_ζ p_ζ * \overline{c}_{Q,ζ}`. -/
theorem ae_tendsto_chainQuality_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, (R r ω).round.chainQuality) / (N : ℝ)) atTop
      (𝓝 (winProb P R .honest +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condChainQuality P R (.dishonest ζ))) := by
  have h := ae_tendsto_unit_ratio_avg hindep hid (fun x ↦ x.round.chainQuality)
    (fun x ↦ x.round.chainQuality_nonneg) (fun x ↦ x.round.chainQuality_le_one)
  simpa only [← condChainQuality_apply,
    winProb_honest_mul_condChainQuality_honest (hid 0).aemeasurable_fst] using h

/-- Almost-sure strong law of large numbers for the empirical main-chain length ratio
`(∑_{r < N} r_M^{(r)}) / N → \overline{r}_M`. -/
theorem ae_tendsto_mainChainRatio_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, (R r ω).round.mainChainRatio) / (N : ℝ)) atTop
      (𝓝 (winProb P R .honest * condMainChainRatio P R .honest +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condMainChainRatio P R (.dishonest ζ))) :=
  ae_tendsto_unit_ratio_avg hindep hid (fun x ↦ x.round.mainChainRatio)
    (fun x ↦ x.round.mainChainRatio_nonneg) (fun x ↦ x.round.mainChainRatio_le_one)

/-- Almost-sure strong law of large numbers for the empirical orphan block ratio
`(∑_{r < N} r_O^{(r)}) / N → \overline{r}_O`. -/
theorem ae_tendsto_orphanBlockRatio_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, (R r ω).round.orphanBlockRatio) / (N : ℝ)) atTop
      (𝓝 (winProb P R .honest * condOrphanBlockRatio P R .honest +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condOrphanBlockRatio P R (.dishonest ζ))) :=
  ae_tendsto_unit_ratio_avg hindep hid (fun x ↦ x.round.orphanBlockRatio)
    (fun x ↦ x.round.orphanBlockRatio_nonneg) (fun x ↦ x.round.orphanBlockRatio_le_one)

/-- Almost-sure strong law of large numbers for the empirical uncle block ratio
`(∑_{r < N} r_U^{(r)}) / N → \overline{r}_U`. -/
theorem ae_tendsto_uncleBlockRatio_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, (R r ω).round.uncleBlockRatio) / (N : ℝ)) atTop
      (𝓝 (winProb P R .honest * condUncleBlockRatio P R .honest +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condUncleBlockRatio P R (.dishonest ζ))) :=
  ae_tendsto_unit_ratio_avg hindep hid (fun x ↦ x.round.uncleBlockRatio)
    (fun x ↦ x.round.uncleBlockRatio_nonneg) (fun x ↦ x.round.uncleBlockRatio_le_one)

/-- Almost-sure strong law of large numbers for the empirical stale block ratio
`(∑_{r < N} r_S^{(r)}) / N → \overline{r}_S`. -/
theorem ae_tendsto_staleBlockRatio_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, (R r ω).round.staleBlockRatio) / (N : ℝ)) atTop
      (𝓝 (winProb P R .honest * condStaleBlockRatio P R .honest +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condStaleBlockRatio P R (.dishonest ζ))) :=
  ae_tendsto_unit_ratio_avg hindep hid (fun x ↦ x.round.staleBlockRatio)
    (fun x ↦ x.round.staleBlockRatio_nonneg) (fun x ↦ x.round.staleBlockRatio_le_one)

/-- Asymptotic conservation identity `\overline{r}_M + \overline{r}_O = 1`. -/
theorem asymptotic_mainChainRatio_add_orphanBlockRatio (hR0 : AEMeasurable (R 0) P) :
    (winProb P R .honest * condMainChainRatio P R .honest +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condMainChainRatio P R (.dishonest ζ)) +
      (winProb P R .honest * condOrphanBlockRatio P R .honest +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condOrphanBlockRatio P R (.dishonest ζ)) =
      1 := by
  have hW := aemeasurable_comp_miningRound hR0 (fun x ↦ x.round.winner)
  have hintM := integrable_bounded_miningRound hR0 (fun x ↦ x.round.mainChainRatio) 1
    (fun x ↦ x.round.mainChainRatio_nonneg) (fun x ↦ x.round.mainChainRatio_le_one)
  have hintO := integrable_bounded_miningRound hR0 (fun x ↦ x.round.orphanBlockRatio) 1
    (fun x ↦ x.round.orphanBlockRatio_nonneg) (fun x ↦ x.round.orphanBlockRatio_le_one)
  have hM := integral_eq_sum_miningPool_condMean_of_aemeasurable hintM hW
  have hO := integral_eq_sum_miningPool_condMean_of_aemeasurable hintO hW
  simp only [← winProb_apply, ← condMainChainRatio_apply, ← condOrphanBlockRatio_apply] at hM hO
  rw [← hM, ← hO, ← integral_add hintM hintO]
  simp [TerminatedRound.mainChainRatio_add_orphanBlockRatio]

/-- Asymptotic orphan decomposition `\overline{r}_O = \overline{r}_U + \overline{r}_S`. -/
theorem asymptotic_orphanBlockRatio_eq_uncle_add_stale (hR0 : AEMeasurable (R 0) P) :
    winProb P R .honest * condOrphanBlockRatio P R .honest +
        ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condOrphanBlockRatio P R (.dishonest ζ) =
      (winProb P R .honest * condUncleBlockRatio P R .honest +
          ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condUncleBlockRatio P R (.dishonest ζ)) +
        (winProb P R .honest * condStaleBlockRatio P R .honest +
          ∑ ζ : Fin m, winProb P R (.dishonest ζ) * condStaleBlockRatio P R (.dishonest ζ)) := by
  have hW := aemeasurable_comp_miningRound hR0 (fun x ↦ x.round.winner)
  have hintO := integrable_bounded_miningRound hR0 (fun x ↦ x.round.orphanBlockRatio) 1
    (fun x ↦ x.round.orphanBlockRatio_nonneg) (fun x ↦ x.round.orphanBlockRatio_le_one)
  have hintU := integrable_bounded_miningRound hR0 (fun x ↦ x.round.uncleBlockRatio) 1
    (fun x ↦ x.round.uncleBlockRatio_nonneg) (fun x ↦ x.round.uncleBlockRatio_le_one)
  have hintS := integrable_bounded_miningRound hR0 (fun x ↦ x.round.staleBlockRatio) 1
    (fun x ↦ x.round.staleBlockRatio_nonneg) (fun x ↦ x.round.staleBlockRatio_le_one)
  have hO := integral_eq_sum_miningPool_condMean_of_aemeasurable hintO hW
  have hU := integral_eq_sum_miningPool_condMean_of_aemeasurable hintU hW
  have hS := integral_eq_sum_miningPool_condMean_of_aemeasurable hintS hW
  simp only [← winProb_apply, ← condOrphanBlockRatio_apply, ← condUncleBlockRatio_apply,
    ← condStaleBlockRatio_apply] at hO hU hS
  rw [← hO, ← hU, ← hS, ← integral_add hintU hintS]
  exact congrArg (fun f ↦ ∫ ω, f ω ∂P)
    (funext fun ω ↦ (R 0 ω).round.orphanBlockRatio_eq_uncle_add_stale)

end AsymptoticRatios

/-! ### Section 7: Growth Rate of Blockchain (Lemma 1 and Theorem 5) -/

section GrowthRate

variable {m : ℕ} {Ω : Type*}

/-- Cumulative number `M(t)` of main-chain blocks generated across completed rounds up to epoch
`t : ℝ≥0`, defined on `TauCeti.Probability.completedRenewalReward`. -/
noncomputable def cumulativeMainChainBlocks (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → MiningRound m)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  TauCeti.Probability.completedRenewalReward T
    (fun k ω ↦ ((R k ω).round.mainChainLen : ℝ)) t ω

theorem cumulativeMainChainBlocks_def (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → MiningRound m) :
    cumulativeMainChainBlocks T R = fun t ω ↦
      TauCeti.Probability.completedRenewalReward T
        (fun k ω ↦ ((R k ω).round.mainChainLen : ℝ)) t ω := by rfl

@[simp]
theorem cumulativeMainChainBlocks_apply (T : ℕ → Ω → ℝ≥0) (R : ℕ → Ω → MiningRound m)
    (t : ℝ≥0) (ω : Ω) :
    cumulativeMainChainBlocks T R t ω =
      TauCeti.Probability.completedRenewalReward T
        (fun k ω ↦ ((R k ω).round.mainChainLen : ℝ)) t ω := by rfl

variable [MeasurableSpace Ω]

/-- Conditional mean `\overline{v}` of `honestLen` (`v`) given that `.honest` wins. -/
noncomputable def condHonestLen (P : Measure Ω) (R : ℕ → Ω → MiningRound m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = .honest} (fun ω ↦ ((R 0 ω).round.tree.honestLen : ℝ))

theorem condHonestLen_def (P : Measure Ω) :
    condHonestLen (m := m) P = fun R ↦
      condMean P {ω | (R 0 ω).round.winner = .honest}
        (fun ω ↦ ((R 0 ω).round.tree.honestLen : ℝ)) := by rfl

@[simp]
theorem condHonestLen_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condHonestLen P R =
      condMean P {ω | (R 0 ω).round.winner = .honest}
        (fun ω ↦ ((R 0 ω).round.tree.honestLen : ℝ)) := by rfl

/-- Conditional mean `\overline{k}_i` of `forkPos i` (`k_i`) given that `.dishonest i` wins. -/
noncomputable def condForkPos (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (i : Fin m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = .dishonest i}
    (fun ω ↦ ((R 0 ω).round.tree.forkPos i : ℝ))

theorem condForkPos_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condForkPos P R = fun i ↦
      condMean P {ω | (R 0 ω).round.winner = .dishonest i}
        (fun ω ↦ ((R 0 ω).round.tree.forkPos i : ℝ)) := by rfl

@[simp]
theorem condForkPos_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (i : Fin m) :
    condForkPos P R i =
      condMean P {ω | (R 0 ω).round.winner = .dishonest i}
        (fun ω ↦ ((R 0 ω).round.tree.forkPos i : ℝ)) := by rfl

/-- Conditional mean `\overline{l}_i` of `dishonestLen i` (`l_i`) given that `.dishonest i` wins.
-/
noncomputable def condDishonestLen (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (i : Fin m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = .dishonest i}
    (fun ω ↦ ((R 0 ω).round.tree.dishonestLen i : ℝ))

theorem condDishonestLen_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condDishonestLen P R = fun i ↦
      condMean P {ω | (R 0 ω).round.winner = .dishonest i}
        (fun ω ↦ ((R 0 ω).round.tree.dishonestLen i : ℝ)) := by rfl

@[simp]
theorem condDishonestLen_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (i : Fin m) :
    condDishonestLen P R i =
      condMean P {ω | (R 0 ω).round.winner = .dishonest i}
        (fun ω ↦ ((R 0 ω).round.tree.dishonestLen i : ℝ)) := by rfl

/-- Conditional mean `\overline{\varphi}_i` of `peggedDishonest` (`φ_i`) given that `.dishonest i`
wins. -/
noncomputable def condPeggedDishonest (P : Measure Ω) (R : ℕ → Ω → MiningRound m)
    (i : Fin m) : ℝ :=
  condMean P {ω | (R 0 ω).round.winner = .dishonest i}
    (fun ω ↦ ((R 0 ω).round.peggedDishonest : ℝ))

theorem condPeggedDishonest_def (P : Measure Ω) (R : ℕ → Ω → MiningRound m) :
    condPeggedDishonest P R = fun i ↦
      condMean P {ω | (R 0 ω).round.winner = .dishonest i}
        (fun ω ↦ ((R 0 ω).round.peggedDishonest : ℝ)) := by rfl

@[simp]
theorem condPeggedDishonest_apply (P : Measure Ω) (R : ℕ → Ω → MiningRound m) (i : Fin m) :
    condPeggedDishonest P R i =
      condMean P {ω | (R 0 ω).round.winner = .dishonest i}
        (fun ω ↦ ((R 0 ω).round.peggedDishonest : ℝ)) := by rfl

variable {P : Measure Ω} {R : ℕ → Ω → MiningRound m}

/-- Almost-sure strong law of large numbers for the per-round honest sub-chain length `v^{(r)}`
over all rounds (`/ N` form). -/
theorem ae_tendsto_honestLen_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P)
    (hint : Integrable (fun ω ↦ ((R 0 ω).round.tree.honestLen : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, ((R r ω).round.tree.honestLen : ℝ)) / (N : ℝ)) atTop
      (𝓝 (∫ ω, ((R 0 ω).round.tree.honestLen : ℝ) ∂P)) :=
  ae_tendsto_miningRound_avg hindep hid (fun x ↦ (x.round.tree.honestLen : ℝ)) hint

/-- Almost-sure strong law of large numbers for dishonest pool `i`'s fork position `k_i^{(r)}`
over all rounds (`/ N` form). -/
theorem ae_tendsto_forkPos_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (i : Fin m)
    (hint : Integrable (fun ω ↦ ((R 0 ω).round.tree.forkPos i : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, ((R r ω).round.tree.forkPos i : ℝ)) / (N : ℝ)) atTop
      (𝓝 (∫ ω, ((R 0 ω).round.tree.forkPos i : ℝ) ∂P)) :=
  ae_tendsto_miningRound_avg hindep hid (fun x ↦ (x.round.tree.forkPos i : ℝ)) hint

/-- Almost-sure strong law of large numbers for dishonest pool `i`'s sub-chain length `l_i^{(r)}`
over all rounds (`/ N` form). -/
theorem ae_tendsto_dishonestLen_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (i : Fin m)
    (hint : Integrable (fun ω ↦ ((R 0 ω).round.tree.dishonestLen i : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        (∑ r ∈ Finset.range N, ((R r ω).round.tree.dishonestLen i : ℝ)) / (N : ℝ)) atTop
      (𝓝 (∫ ω, ((R 0 ω).round.tree.dishonestLen i : ℝ) ∂P)) :=
  ae_tendsto_miningRound_avg hindep hid (fun x ↦ (x.round.tree.dishonestLen i : ℝ)) hint

/-- Almost-sure strong law of large numbers for the pegged dishonest block count `φ^{(r)}`
over all rounds (`/ N` form). -/
theorem ae_tendsto_peggedDishonest_avg (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P)
    (hint : Integrable (fun ω ↦ ((R 0 ω).round.peggedDishonest : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (∑ r ∈ Finset.range N, ((R r ω).round.peggedDishonest : ℝ)) / (N : ℝ)) atTop
      (𝓝 (∫ ω, ((R 0 ω).round.peggedDishonest : ℝ) ∂P)) :=
  ae_tendsto_miningRound_avg hindep hid (fun x ↦ (x.round.peggedDishonest : ℝ)) hint

/-- Almost-sure strong law of large numbers for `v^{(r)}` along the subsequence of rounds won by
the honest pool (`/ N_H` form) when `p_H ≠ 0`. -/
theorem ae_tendsto_winSubseq_honestLen_div [IsProbabilityMeasure P]
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) (hp : winProb P R .honest ≠ 0)
    (hint : Integrable (fun ω ↦ ((R 0 ω).round.tree.honestLen : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ winSubseqSum R .honest (fun x ↦ (x.round.tree.honestLen : ℝ)) N ω /
        (winCount R .honest N ω : ℝ)) atTop
      (𝓝 (condHonestLen P R)) :=
  ae_tendsto_winSubseqSum_div_winCount hindep hid hp (fun x ↦ (x.round.tree.honestLen : ℝ)) hint

/-- Almost-sure strong law of large numbers for `k_i^{(r)}` along the subsequence of rounds won by
dishonest pool `i` (`/ N_i` form) when `p_i ≠ 0`. -/
theorem ae_tendsto_winSubseq_forkPos_div [IsProbabilityMeasure P]
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {i : Fin m} (hp : winProb P R (.dishonest i) ≠ 0)
    (hint : Integrable (fun ω ↦ ((R 0 ω).round.tree.forkPos i : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        winSubseqSum R (.dishonest i) (fun x ↦ (x.round.tree.forkPos i : ℝ)) N ω /
          (winCount R (.dishonest i) N ω : ℝ)) atTop
      (𝓝 (condForkPos P R i)) :=
  ae_tendsto_winSubseqSum_div_winCount hindep hid hp (fun x ↦ (x.round.tree.forkPos i : ℝ)) hint

/-- Almost-sure strong law of large numbers for `l_i^{(r)}` along the subsequence of rounds won by
dishonest pool `i` (`/ N_i` form) when `p_i ≠ 0`. -/
theorem ae_tendsto_winSubseq_dishonestLen_div [IsProbabilityMeasure P]
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {i : Fin m} (hp : winProb P R (.dishonest i) ≠ 0)
    (hint : Integrable (fun ω ↦ ((R 0 ω).round.tree.dishonestLen i : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        winSubseqSum R (.dishonest i) (fun x ↦ (x.round.tree.dishonestLen i : ℝ)) N ω /
          (winCount R (.dishonest i) N ω : ℝ)) atTop
      (𝓝 (condDishonestLen P R i)) :=
  ae_tendsto_winSubseqSum_div_winCount hindep hid hp
    (fun x ↦ (x.round.tree.dishonestLen i : ℝ)) hint

/-- Almost-sure strong law of large numbers for `φ_i^{(r)}` along the subsequence of rounds won by
dishonest pool `i` (`/ N_i` form) when `p_i ≠ 0`. -/
theorem ae_tendsto_winSubseq_peggedDishonest_div [IsProbabilityMeasure P]
    (hindep : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hid : ∀ r, IdentDistrib (R r) (R 0) P P) {i : Fin m} (hp : winProb P R (.dishonest i) ≠ 0)
    (hint : Integrable (fun ω ↦ ((R 0 ω).round.peggedDishonest : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦
        winSubseqSum R (.dishonest i) (fun x ↦ (x.round.peggedDishonest : ℝ)) N ω /
          (winCount R (.dishonest i) N ω : ℝ)) atTop
      (𝓝 (condPeggedDishonest P R i)) :=
  ae_tendsto_winSubseqSum_div_winCount hindep hid hp (fun x ↦ (x.round.peggedDishonest : ℝ)) hint

/-- Exact conditional-mean decomposition of the single-round expected main-chain length:
`∫ ω, (R 0 ω).round.mainChainLen ∂P = p_H * \overline{v} + ∑_i p_i * (\overline{k}_i +
\overline{\varphi}_i)`. -/
theorem expected_mainChainLen_eq [IsProbabilityMeasure P] (hR0 : AEMeasurable (R 0) P)
    (hintM : Integrable (fun ω ↦ ((R 0 ω).round.mainChainLen : ℝ)) P) :
    ∫ ω, ((R 0 ω).round.mainChainLen : ℝ) ∂P =
      winProb P R .honest * condHonestLen P R +
        ∑ i : Fin m, winProb P R (.dishonest i) *
          (condForkPos P R i + condPeggedDishonest P R i) := by
  have hW := aemeasurable_comp_miningRound hR0 (fun x ↦ x.round.winner)
  rw [integral_eq_sum_miningPool_condMean_of_aemeasurable hintM hW]
  have hAH := nullMeasurableSet_preimage_of_discrete hR0 {x | x.round.winner = .honest}
  have hhon : condMean P {ω | (R 0 ω).round.winner = .honest}
      (fun ω ↦ ((R 0 ω).round.mainChainLen : ℝ)) = condHonestLen P R := by
    rw [condHonestLen_apply]
    exact condMean_eq_of_eqOn hAH fun ω hω ↦ by
      exact_mod_cast (R 0 ω).round.mainChainLen_of_honest hω
  rw [← winProb_apply, hhon]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← winProb_apply]
  congr 1
  let Ai : Set Ω := {ω | (R 0 ω).round.winner = .dishonest i}
  have hAi := nullMeasurableSet_preimage_of_discrete hR0 {x | x.round.winner = .dishonest i}
  have hR0_Ai : AEMeasurable (R 0) (P.restrict Ai) := hR0.mono_measure Measure.restrict_le_self
  have heq : condMean P Ai (fun ω ↦ ((R 0 ω).round.mainChainLen : ℝ)) =
      condMean P Ai (fun ω ↦ ((R 0 ω).round.tree.forkPos i : ℝ) +
        ((R 0 ω).round.peggedDishonest : ℝ)) :=
    condMean_eq_of_eqOn hAi fun ω hω ↦ by
      rw [(R 0 ω).round.mainChainLen_of_dishonest hω, Nat.cast_add]
  have hint_fk : IntegrableOn (fun ω ↦ ((R 0 ω).round.tree.forkPos i : ℝ)) Ai P := by
    refine hintM.integrableOn.mono'
      (aemeasurable_comp_miningRound hR0_Ai
        (fun x ↦ (x.round.tree.forkPos i : ℝ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem₀ hAi] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), (R 0 ω).round.mainChainLen_of_dishonest hω]
    exact_mod_cast Nat.le_add_right _ _
  have hint_peg : IntegrableOn (fun ω ↦ ((R 0 ω).round.peggedDishonest : ℝ)) Ai P := by
    refine hintM.integrableOn.mono'
      (aemeasurable_comp_miningRound hR0_Ai
        (fun x ↦ (x.round.peggedDishonest : ℝ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem₀ hAi] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), (R 0 ω).round.mainChainLen_of_dishonest hω]
    exact_mod_cast Nat.le_add_left _ _
  rw [heq, condMean_add hint_fk hint_peg, condForkPos_apply, condPeggedDishonest_apply]

/-- Almost-sure blockchain growth rate: `M(t) / t → E[M_1] / E[T_1]` almost surely as `t → ∞`.
-/
theorem ae_tendsto_cumulativeMainChainBlocks_div [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ≥0}
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hintM : Integrable (fun ω ↦ ((R 0 ω).round.mainChainLen : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ cumulativeMainChainBlocks T R t ω / (t : ℝ)) atTop
      (𝓝 ((∫ ω, ((R 0 ω).round.mainChainLen : ℝ) ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have hφ : Measurable (fun x : MiningRound m ↦ (x.round.mainChainLen : ℝ)) :=
    Measurable.of_discrete
  exact TauCeti.Probability.ae_tendsto_completedRenewalReward_div hindepT hidT hzero hintT
    (fun i j hij ↦ (hindepR hij).comp hφ hφ) (fun k ↦ (hidR k).comp hφ) hintM

/-- Almost-sure blockchain growth rate in conditional-mean decomposed form. -/
theorem ae_tendsto_cumulativeMainChainBlocks_div_decomp [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ≥0}
    (hindepT : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hindepR : Pairwise fun i j ↦ IndepFun (R i) (R j) P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hintM : Integrable (fun ω ↦ ((R 0 ω).round.mainChainLen : ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ cumulativeMainChainBlocks T R t ω / (t : ℝ)) atTop
      (𝓝 ((winProb P R .honest * condHonestLen P R +
            ∑ i : Fin m, winProb P R (.dishonest i) *
              (condForkPos P R i + condPeggedDishonest P R i)) /
          (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  rw [← expected_mainChainLen_eq (hidR 0).aemeasurable_fst hintM]
  exact ae_tendsto_cumulativeMainChainBlocks_div hindepT hidT hzero hintT hindepR hidR hintM

/-- Expected blockchain growth rate: `E[M(t)] / t → E[M_1] / E[T_1]` as `t → ∞`. -/
theorem tendsto_integral_cumulativeMainChainBlocks_div {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ k, Measurable (T k)) (hR : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hintM : Integrable (fun ω ↦ ((R 0 ω).round.mainChainLen : ℝ)) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cumulativeMainChainBlocks T R t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((∫ ω, ((R 0 ω).round.mainChainLen : ℝ) ∂P) / (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have hφ : Measurable (fun x : MiningRound m ↦ (x.round.mainChainLen : ℝ)) :=
    Measurable.of_discrete
  have hM_meas : ∀ k, Measurable (fun ω ↦ ((R k ω).round.mainChainLen : ℝ)) :=
    fun k ↦ hφ.comp (hR k)
  have hindepM : iIndepFun (fun k ω ↦ (T k ω, ((R k ω).round.mainChainLen : ℝ))) P :=
    hindep.comp (fun _ p ↦ (p.1, (p.2.round.mainChainLen : ℝ)))
      (fun _ ↦ measurable_fst.prodMk (hφ.comp measurable_snd))
  exact TauCeti.Probability.tendsto_integral_completedRenewalReward_div hT hM_meas hindepM hidT
    (fun k ↦ (hidR k).comp hφ) hzero hintT hintM (fun _ _ ↦ Nat.cast_nonneg _)

/-- Expected blockchain growth rate in conditional-mean decomposed form. -/
theorem tendsto_integral_cumulativeMainChainBlocks_div_decomp {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ k, Measurable (T k)) (hR : ∀ k, Measurable (R k))
    (hindep : iIndepFun (fun k ω ↦ (T k ω, R k ω)) P)
    (hidT : ∀ k, IdentDistrib (T k) (T 0) P P)
    (hidR : ∀ k, IdentDistrib (R k) (R 0) P P)
    (hzero : P {ω | T 0 ω = 0} < 1)
    (hintT : Integrable (fun ω ↦ (T 0 ω : ℝ)) P)
    (hintM : Integrable (fun ω ↦ ((R 0 ω).round.mainChainLen : ℝ)) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, cumulativeMainChainBlocks T R t ω ∂P) / (t : ℝ)) atTop
      (𝓝 ((winProb P R .honest * condHonestLen P R +
            ∑ i : Fin m, winProb P R (.dishonest i) *
              (condForkPos P R i + condPeggedDishonest P R i)) /
          (∫ ω, (T 0 ω : ℝ) ∂P))) := by
  have := hindep.isProbabilityMeasure
  rw [← expected_mainChainLen_eq (hR 0).aemeasurable hintM]
  exact tendsto_integral_cumulativeMainChainBlocks_div hT hR hindep hidT hidR hzero hintT hintM

end GrowthRate

end Papers.arxiv_2201_10087
