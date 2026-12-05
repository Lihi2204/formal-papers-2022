module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernst Schulte-Geers and Bo Waggoner, "Balls and Bins - Simple Concentration Bounds",
arXiv:2205.14494, https://arxiv.org/abs/2205.14494. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Balls-and-Bins Loads, Waiting Times, and Canonical Product Models

This module establishes the random variables, waiting times, and canonical probability models
for throwing balls independently into finite or countable bins:

- **Bin loads and maximum loads**: `Papers.«arxiv-2205.14494».binLoad`,
  `Papers.«arxiv-2205.14494».maxLoadIn`,
  `Papers.«arxiv-2205.14494».maxLoad`, `Papers.«arxiv-2205.14494».maxLoadFrom`, and
  `Papers.«arxiv-2205.14494».maxLoadSet`, with monotonicity, guarded `1 ≤ k` threshold
  characterizations,
  and measurability / a.e. measurability lemmas.
- **Waiting times**: `Papers.«arxiv-2205.14494».waitTime` (valued in `ℕ` for finite bin types) with
  its
  pigeonhole bound, monotonicity, measurability, and integrability, and
  `Papers.«arxiv-2205.14494».waitTimeSet` (valued in `ℕ∞` for arbitrary subsets of bins).
- **Canonical probability models and law transfer**:
  `Papers.«arxiv-2205.14494».canonicalBallsMeasure`,
  `Papers.«arxiv-2205.14494».canonicalPMFMeasure`, multinomial and binomial pushforward laws via
  `TauCeti.Probability.categoricalMeasure`, `TauCeti.Probability.multinomialMeasure`, and
  `Papers.«arxiv-2205.14494».binomial`, and law-invariance transfer across arbitrary i.i.d.
  sequences.

## Main declarations

* `Papers.«arxiv-2205.14494».binLoad`, `Papers.«arxiv-2205.14494».maxLoadIn`,
  `Papers.«arxiv-2205.14494».maxLoad`,
  `Papers.«arxiv-2205.14494».maxLoadFrom`, `Papers.«arxiv-2205.14494».maxLoadSet`
* `Papers.«arxiv-2205.14494».waitTime`, `Papers.«arxiv-2205.14494».waitTimeSet`
* `Papers.«arxiv-2205.14494».canonicalBallsMeasure`,
  `Papers.«arxiv-2205.14494».canonicalPMFMeasure`,
  `Papers.«arxiv-2205.14494».hasLaw_binLoad_multinomialMeasure`,
  `Papers.«arxiv-2205.14494».hasLaw_binLoad_apply_binomial`,
  `Papers.«arxiv-2205.14494».measureReal_maxLoad_eq_multinomial`,
  `Papers.«arxiv-2205.14494».measureReal_maxLoad_eq_of_hasLaw`

## Source correspondence

Formalizes the stochastic process, loads, waiting times, and distributional laws of
`arXiv:2205.14494` (`max-loaded-bin_fin.tex`):

* Section 1 (lines 70–78, 89–90, 104): `Papers.«arxiv-2205.14494».maxLoad`,
  `Papers.«arxiv-2205.14494».waitTime`,
  `Papers.«arxiv-2205.14494».measureReal_waitTime_le_eq_maxLoad`.
* Section 3 (lines 320–323): `Papers.«arxiv-2205.14494».maxLoadFrom`.
* Section 6 (`\label{sec:inf}`, lines 574–601): `Papers.«arxiv-2205.14494».maxLoadIn`,
  `Papers.«arxiv-2205.14494».maxLoadSet`, `Papers.«arxiv-2205.14494».waitTimeSet`,
  `Papers.«arxiv-2205.14494».canonicalPMFMeasure`.

-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_14494

/-! ### Bin loads and maximum loads -/

section BinLoad

variable {Ω ι : Type*}

private lemma measurable_nat_of_Iic [MeasurableSpace Ω] {f : Ω → ℕ}
    (hf : ∀ r : ℕ, MeasurableSet {ω | f ω ≤ r}) : Measurable f := by
  refine measurable_to_countable' fun k ↦ ?_
  cases k with
  | zero =>
    convert hf 0 using 1
    ext ω
    simp
  | succ k =>
    have hset : f ⁻¹' {k + 1} = {ω | f ω ≤ k + 1} \ {ω | f ω ≤ k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    rw [hset]
    exact (hf (k + 1)).diff (hf k)

private lemma exists_measurable_ae_eq [MeasurableSpace Ω] [MeasurableSpace ι]
    {P : Measure Ω} {X : ℕ → Ω → ι} (hX : ∀ j, AEMeasurable (X j) P) :
    ∃ Y : ℕ → Ω → ι, (∀ j, Measurable (Y j)) ∧ ∀ᵐ ω ∂P, ∀ j, X j ω = Y j ω :=
  ⟨fun j ↦ (hX j).mk (X j), fun j ↦ (hX j).measurable_mk,
    ae_all_iff.mpr fun j ↦ (hX j).ae_eq_mk⟩

/-- The number of balls among the first `m` throws `X 0, ..., X (m - 1)` landing in bin `i`. -/
def binLoad (X : ℕ → Ω → ι) (m : ℕ) (i : ι) (ω : Ω) : ℕ :=
  by classical exact ((Finset.range m).filter fun j ↦ X j ω = i).card

/-- Unfolding formula for `binLoad` with respect to any decidable equality instance on `ι`. -/
theorem binLoad_def [DecidableEq ι] (X : ℕ → Ω → ι) (m : ℕ) (i : ι) (ω : Ω) :
    binLoad X m i ω = ((Finset.range m).filter fun j ↦ X j ω = i).card := by
  classical
  dsimp [binLoad]
  congr 1
  exact Finset.filter_congr_decidable (Finset.range m) (fun j ↦ X j ω = i) _

/-- After zero throws, every bin has load zero. -/
@[simp, grind =]
theorem binLoad_zero (X : ℕ → Ω → ι) (i : ι) (ω : Ω) : binLoad X 0 i ω = 0 := by
  classical simp [binLoad_def]

/-- Throwing ball `m` into bin `i` increments bin `i`'s load by `1`. -/
theorem binLoad_succ_of_eq {X : ℕ → Ω → ι} {m : ℕ} {i : ι} {ω : Ω} (h : X m ω = i) :
    binLoad X (m + 1) i ω = binLoad X m i ω + 1 := by
  classical
  rw [binLoad_def, binLoad_def, Finset.range_add_one, Finset.filter_insert,
    ite_eq_left_iff.mpr fun hne ↦ (hne h).elim, Finset.card_insert_of_notMem]
  simp

/-- Throwing ball `m` into a bin other than `i` leaves bin `i`'s load unchanged. -/
theorem binLoad_succ_of_ne {X : ℕ → Ω → ι} {m : ℕ} {i : ι} {ω : Ω} (h : X m ω ≠ i) :
    binLoad X (m + 1) i ω = binLoad X m i ω := by
  classical
  rw [binLoad_def, binLoad_def, Finset.range_add_one, Finset.filter_insert, ite_eq_right_iff.mpr]
  exact fun heq ↦ (h heq).elim

/-- Recursive step for `binLoad` under decidable equality on `ι`. -/
theorem binLoad_succ [DecidableEq ι] (X : ℕ → Ω → ι) (m : ℕ) (i : ι) (ω : Ω) :
    binLoad X (m + 1) i ω = binLoad X m i ω + if X m ω = i then 1 else 0 := by
  by_cases h : X m ω = i <;> simp [binLoad_succ_of_eq, binLoad_succ_of_ne, h]

/-- The load of any bin after `m` throws is at most `m`. -/
theorem binLoad_le (X : ℕ → Ω → ι) (m : ℕ) (i : ι) (ω : Ω) : binLoad X m i ω ≤ m := by
  classical
  rw [binLoad_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

/-- Bin loads are monotone in the number of throws `m`. -/
theorem binLoad_mono (X : ℕ → Ω → ι) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (i : ι) (ω : Ω) :
    binLoad X m₁ i ω ≤ binLoad X m₂ i ω := by
  classical
  rw [binLoad_def, binLoad_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hm))

/-- A single additional ball increases any bin load by at most `1`. -/
theorem binLoad_succ_le (X : ℕ → Ω → ι) (m : ℕ) (i : ι) (ω : Ω) :
    binLoad X (m + 1) i ω ≤ binLoad X m i ω + 1 := by
  by_cases h : X m ω = i
  · rw [binLoad_succ_of_eq h]
  · rw [binLoad_succ_of_ne h]
    exact Nat.le_succ _

/-- The sum of loads across all bins in a finite bin space equals the number of balls `m`. -/
theorem sum_binLoad [Fintype ι] (X : ℕ → Ω → ι) (m : ℕ) (ω : Ω) :
    ∑ i, binLoad X m i ω = m := by
  classical
  simp_rw [binLoad_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- The sum of loads over any finite subset of bins is at most `m`. -/
theorem sum_binLoad_subset (X : ℕ → Ω → ι) (S : Finset ι) (m : ℕ) (ω : Ω) :
    ∑ i ∈ S, binLoad X m i ω ≤ m := by
  classical
  simp_rw [binLoad_def, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    ∑ j ∈ Finset.range m, ∑ i ∈ S, (if X j ω = i then 1 else 0)
        ≤ ∑ _j ∈ Finset.range m, 1 := Finset.sum_le_sum fun j _ ↦ by
      by_cases hj : X j ω ∈ S
      · rw [Finset.sum_eq_single (X j ω)
          (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h.symm).elim)
          (fun h ↦ (h hj).elim)]
        simp
      · rw [Finset.sum_eq_zero fun i hi ↦ by
          simp [show X j ω ≠ i from fun h ↦ hj (h.symm ▸ hi)]]
        exact Nat.zero_le 1
    _ = m := by simp

private lemma binLoad_eq_sum_indicator (X : ℕ → Ω → ι) (m : ℕ) (i : ι) (ω : Ω) :
    binLoad X m i ω = ∑ j ∈ Finset.range m, Set.indicator {i} (fun _ ↦ (1 : ℕ)) (X j ω) := by
  classical
  rw [binLoad_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [Set.indicator, eq_comm]

/-- `binLoad X m i` is measurable whenever every `X j` is measurable and singletons in `ι` are
measurable. -/
@[fun_prop]
theorem measurable_binLoad [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ℕ → Ω → ι} (hX : ∀ j, Measurable (X j)) (m : ℕ) (i : ι) :
    Measurable (binLoad X m i) := by
  have hfun : binLoad X m i =
      fun ω ↦ ∑ j ∈ Finset.range m, Set.indicator {i} (fun _ ↦ (1 : ℕ)) (X j ω) :=
    funext (binLoad_eq_sum_indicator X m i)
  rw [hfun]
  exact Finset.measurable_sum _ fun j _ ↦
    (measurable_const.indicator (measurableSet_singleton i)).comp (hX j)

/-- `binLoad X m i` is `P`-a.e. measurable whenever every `X j` is `P`-a.e. measurable and
singletons in `ι` are measurable. -/
theorem aemeasurable_binLoad [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {X : ℕ → Ω → ι} (hX : ∀ j, AEMeasurable (X j) P) (m : ℕ) (i : ι) :
    AEMeasurable (binLoad X m i) P := by
  obtain ⟨Y, hY, hae⟩ := exists_measurable_ae_eq hX
  refine ⟨binLoad Y m i, measurable_binLoad hY m i, ?_⟩
  filter_upwards [hae] with ω hω
  simp_rw [binLoad_eq_sum_indicator, hω]

/-- The maximum load among the finite subset of bins `S` after throwing `m` balls. -/
def maxLoadIn (X : ℕ → Ω → ι) (S : Finset ι) (m : ℕ) (ω : Ω) : ℕ :=
  S.sup fun i ↦ binLoad X m i ω

/-- Unfolding formula for `maxLoadIn`. -/
theorem maxLoadIn_def (X : ℕ → Ω → ι) (S : Finset ι) (m : ℕ) (ω : Ω) :
    maxLoadIn X S m ω = S.sup fun i ↦ binLoad X m i ω := (rfl)

/-- The maximum load over the empty set of bins is `0`. -/
@[simp, grind =]
theorem maxLoadIn_empty (X : ℕ → Ω → ι) (m : ℕ) (ω : Ω) : maxLoadIn X ∅ m ω = 0 := by
  simp [maxLoadIn_def]

/-- The maximum load over a singleton bin `{i}` is `binLoad X m i ω`. -/
@[simp, grind =]
theorem maxLoadIn_singleton (X : ℕ → Ω → ι) (i : ι) (m : ℕ) (ω : Ω) :
    maxLoadIn X {i} m ω = binLoad X m i ω := by
  simp [maxLoadIn_def]

/-- After zero throws, the maximum load over any finite set of bins is `0`. -/
@[simp, grind =]
theorem maxLoadIn_zero (X : ℕ → Ω → ι) (S : Finset ι) (ω : Ω) : maxLoadIn X S 0 ω = 0 := by
  simp [maxLoadIn_def]

/-- Every bin in `S` has load at most `maxLoadIn X S m ω`. -/
theorem binLoad_le_maxLoadIn {X : ℕ → Ω → ι} {S : Finset ι} {i : ι} (hi : i ∈ S)
    (m : ℕ) (ω : Ω) : binLoad X m i ω ≤ maxLoadIn X S m ω :=
  Finset.le_sup (f := fun j ↦ binLoad X m j ω) hi

/-- `maxLoadIn X S m ω ≤ k` iff every bin in `S` has load at most `k`. -/
theorem maxLoadIn_le_iff (X : ℕ → Ω → ι) (S : Finset ι) (m k : ℕ) (ω : Ω) :
    maxLoadIn X S m ω ≤ k ↔ ∀ i ∈ S, binLoad X m i ω ≤ k :=
  Finset.sup_le_iff

/-- For `1 ≤ k`, `k ≤ maxLoadIn X S m ω` iff some bin in `S` has load at least `k`. -/
theorem le_maxLoadIn_iff (X : ℕ → Ω → ι) (S : Finset ι) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (ω : Ω) :
    k ≤ maxLoadIn X S m ω ↔ ∃ i ∈ S, k ≤ binLoad X m i ω := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [maxLoadIn_empty] at h; omega
    · obtain ⟨i, hiS, hi⟩ := Finset.exists_mem_eq_sup S hS (fun j ↦ binLoad X m j ω)
      exact ⟨i, hiS, hi ▸ h⟩
  · rintro ⟨i, hiS, hi⟩
    exact hi.trans (binLoad_le_maxLoadIn hiS m ω)

/-- The maximum load over any finite subset of bins after `m` throws is at most `m`. -/
theorem maxLoadIn_le (X : ℕ → Ω → ι) (S : Finset ι) (m : ℕ) (ω : Ω) : maxLoadIn X S m ω ≤ m :=
  (maxLoadIn_le_iff X S m m ω).mpr fun i _ ↦ binLoad_le X m i ω

/-- `maxLoadIn` is monotone in the number of balls `m`. -/
theorem maxLoadIn_mono (X : ℕ → Ω → ι) (S : Finset ι) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ω : Ω) :
    maxLoadIn X S m₁ ω ≤ maxLoadIn X S m₂ ω :=
  Finset.sup_mono_fun fun i _ ↦ binLoad_mono X hm i ω

/-- `maxLoadIn` is monotone in the bin subset `S`. -/
theorem maxLoadIn_mono_set (X : ℕ → Ω → ι) {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) (m : ℕ) (ω : Ω) :
    maxLoadIn X S₁ m ω ≤ maxLoadIn X S₂ m ω :=
  Finset.sup_mono hS

/-- A single additional ball increases `maxLoadIn` by at most `1`. -/
theorem maxLoadIn_succ_le (X : ℕ → Ω → ι) (S : Finset ι) (m : ℕ) (ω : Ω) :
    maxLoadIn X S (m + 1) ω ≤ maxLoadIn X S m ω + 1 :=
  (maxLoadIn_le_iff X S (m + 1) _ ω).mpr fun i hi ↦
    (binLoad_succ_le X m i ω).trans (Nat.add_le_add_right (binLoad_le_maxLoadIn hi m ω) 1)

/-- `maxLoadIn X S m` is measurable whenever every `X j` is measurable and singletons in `ι` are
measurable. -/
@[fun_prop]
theorem measurable_maxLoadIn [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {X : ℕ → Ω → ι} (hX : ∀ j, Measurable (X j)) (S : Finset ι) (m : ℕ) :
    Measurable (maxLoadIn X S m) := by
  refine measurable_nat_of_Iic fun r ↦ ?_
  have hset : {ω | maxLoadIn X S m ω ≤ r} = ⋂ i ∈ S, {ω | binLoad X m i ω ≤ r} := by
    ext ω; simp [maxLoadIn_le_iff]
  rw [hset]
  exact MeasurableSet.biInter S.countable_toSet fun i _ ↦
    (measurable_binLoad hX m i) measurableSet_Iic

/-- `maxLoadIn X S m` is `P`-a.e. measurable whenever every `X j` is `P`-a.e. measurable and
singletons in `ι` are measurable. -/
theorem aemeasurable_maxLoadIn [MeasurableSpace Ω] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {X : ℕ → Ω → ι} (hX : ∀ j, AEMeasurable (X j) P) (S : Finset ι) (m : ℕ) :
    AEMeasurable (maxLoadIn X S m) P := by
  obtain ⟨Y, hY, hae⟩ := exists_measurable_ae_eq hX
  refine ⟨maxLoadIn Y S m, measurable_maxLoadIn hY S m, ?_⟩
  filter_upwards [hae] with ω hω
  simp only [maxLoadIn_def]
  exact Finset.sup_congr rfl fun i _ ↦ by simp_rw [binLoad_eq_sum_indicator, hω]

/-- The maximum load across all bins in a finite bin type `ι` after throwing `m` balls. -/
def maxLoad [Fintype ι] (X : ℕ → Ω → ι) (m : ℕ) (ω : Ω) : ℕ :=
  maxLoadIn X Finset.univ m ω

/-- Unfolding formula for `maxLoad`. -/
theorem maxLoad_def [Fintype ι] (X : ℕ → Ω → ι) (m : ℕ) (ω : Ω) :
    maxLoad X m ω = maxLoadIn X Finset.univ m ω := (rfl)

/-- After zero throws, the maximum load across all bins is `0`. -/
@[simp, grind =]
theorem maxLoad_zero [Fintype ι] (X : ℕ → Ω → ι) (ω : Ω) : maxLoad X 0 ω = 0 :=
  maxLoadIn_zero X Finset.univ ω

/-- Every bin's load is at most `maxLoad`. -/
theorem binLoad_le_maxLoad [Fintype ι] (X : ℕ → Ω → ι) (m : ℕ) (i : ι) (ω : Ω) :
    binLoad X m i ω ≤ maxLoad X m ω :=
  binLoad_le_maxLoadIn (Finset.mem_univ i) m ω

/-- `maxLoadIn` over any finite subset is at most `maxLoad`. -/
theorem maxLoadIn_le_maxLoad [Fintype ι] (X : ℕ → Ω → ι) (S : Finset ι) (m : ℕ) (ω : Ω) :
    maxLoadIn X S m ω ≤ maxLoad X m ω :=
  maxLoadIn_mono_set X (Finset.subset_univ S) m ω

/-- `maxLoad X m ω ≤ k` iff every bin has load at most `k`. -/
theorem maxLoad_le_iff [Fintype ι] (X : ℕ → Ω → ι) (m k : ℕ) (ω : Ω) :
    maxLoad X m ω ≤ k ↔ ∀ i, binLoad X m i ω ≤ k := by
  simpa [maxLoad_def] using maxLoadIn_le_iff X Finset.univ m k ω

/-- For `1 ≤ k`, `k ≤ maxLoad X m ω` iff some bin has load at least `k`. -/
theorem le_maxLoad_iff [Fintype ι] (X : ℕ → Ω → ι) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (ω : Ω) :
    k ≤ maxLoad X m ω ↔ ∃ i, k ≤ binLoad X m i ω := by
  simpa [maxLoad_def] using le_maxLoadIn_iff X Finset.univ hk m ω

/-- The maximum load after `m` balls is at most `m`. -/
theorem maxLoad_le [Fintype ι] (X : ℕ → Ω → ι) (m : ℕ) (ω : Ω) : maxLoad X m ω ≤ m :=
  maxLoadIn_le X Finset.univ m ω

/-- `maxLoad` is monotone in `m`. -/
theorem maxLoad_mono [Fintype ι] (X : ℕ → Ω → ι) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ω : Ω) :
    maxLoad X m₁ ω ≤ maxLoad X m₂ ω :=
  maxLoadIn_mono X Finset.univ hm ω

/-- A single additional ball increases `maxLoad` by at most `1`. -/
theorem maxLoad_succ_le [Fintype ι] (X : ℕ → Ω → ι) (m : ℕ) (ω : Ω) :
    maxLoad X (m + 1) ω ≤ maxLoad X m ω + 1 :=
  maxLoadIn_succ_le X Finset.univ m ω

/-- `maxLoad X m` is measurable whenever every `X j` is measurable and singletons in `ι` are
measurable. -/
@[fun_prop]
theorem measurable_maxLoad [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} (hX : ∀ j, Measurable (X j)) (m : ℕ) :
    Measurable (maxLoad X m) :=
  measurable_maxLoadIn hX Finset.univ m

/-- `maxLoad X m` is `P`-a.e. measurable whenever every `X j` is `P`-a.e. measurable and
singletons in `ι` are measurable. -/
theorem aemeasurable_maxLoad [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {X : ℕ → Ω → ι}
    (hX : ∀ j, AEMeasurable (X j) P) (m : ℕ) : AEMeasurable (maxLoad X m) P :=
  aemeasurable_maxLoadIn hX Finset.univ m

/-- The maximum load among bins `{i : Fin n | j ≤ i.1}` after throwing `m` balls. -/
def maxLoadFrom {n : ℕ} (X : ℕ → Ω → Fin n) (j m : ℕ) (ω : Ω) : ℕ :=
  maxLoadIn X (Finset.univ.filter fun i : Fin n ↦ j ≤ i.1) m ω

/-- Unfolding formula for `maxLoadFrom`. -/
theorem maxLoadFrom_def {n : ℕ} (X : ℕ → Ω → Fin n) (j m : ℕ) (ω : Ω) :
    maxLoadFrom X j m ω = maxLoadIn X (Finset.univ.filter fun i : Fin n ↦ j ≤ i.1) m ω := (rfl)

/-- Starting from index `0` recovers the full `maxLoad`. -/
@[simp, grind =]
theorem maxLoadFrom_zero_left {n : ℕ} (X : ℕ → Ω → Fin n) (m : ℕ) (ω : Ω) :
    maxLoadFrom X 0 m ω = maxLoad X m ω := by
  simp [maxLoadFrom_def, maxLoad_def]

/-- After zero throws, `maxLoadFrom` is `0`. -/
@[simp, grind =]
theorem maxLoadFrom_zero {n : ℕ} (X : ℕ → Ω → Fin n) (j : ℕ) (ω : Ω) :
    maxLoadFrom X j 0 ω = 0 :=
  maxLoadIn_zero X _ ω

/-- When `n ≤ j`, the tail `{i : Fin n | j ≤ i.1}` is empty, so `maxLoadFrom` is `0`. -/
theorem maxLoadFrom_of_le {n : ℕ} (X : ℕ → Ω → Fin n) {j : ℕ} (hj : n ≤ j) (m : ℕ) (ω : Ω) :
    maxLoadFrom X j m ω = 0 := by
  have hempty : (Finset.univ.filter fun i : Fin n ↦ j ≤ i.1) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [maxLoadFrom_def, hempty, maxLoadIn_empty]

/-- At the last index `n - 1` (for `1 ≤ n`), `maxLoadFrom` equals the load of bin `⟨n - 1, _⟩`. -/
theorem maxLoadFrom_last {n : ℕ} [NeZero n] (X : ℕ → Ω → Fin n) (m : ℕ) (ω : Ω) :
    maxLoadFrom X (n - 1) m ω = binLoad X m ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ω := by
  have hsing : (Finset.univ.filter fun i : Fin n ↦ n - 1 ≤ i.1) =
      {⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [maxLoadFrom_def, hsing, maxLoadIn_singleton]

/-- `maxLoadFrom X j m ω ≤ k` iff every bin `i` with `j ≤ i.1` has load at most `k`. -/
theorem maxLoadFrom_le_iff {n : ℕ} (X : ℕ → Ω → Fin n) (j m k : ℕ) (ω : Ω) :
    maxLoadFrom X j m ω ≤ k ↔ ∀ i : Fin n, j ≤ i.1 → binLoad X m i ω ≤ k :=
  (maxLoadIn_le_iff X _ m k ω).trans (by simp)

/-- For `1 ≤ k`, `k ≤ maxLoadFrom X j m ω` iff some bin `i` with `j ≤ i.1` has load at least
`k`. -/
theorem le_maxLoadFrom_iff {n : ℕ} (X : ℕ → Ω → Fin n) (j : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) (ω : Ω) :
    k ≤ maxLoadFrom X j m ω ↔ ∃ i : Fin n, j ≤ i.1 ∧ k ≤ binLoad X m i ω :=
  (le_maxLoadIn_iff X _ hk m ω).trans (by simp)

/-- `maxLoadFrom` is monotone in `m`. -/
theorem maxLoadFrom_mono {n : ℕ} (X : ℕ → Ω → Fin n) (j : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (ω : Ω) : maxLoadFrom X j m₁ ω ≤ maxLoadFrom X j m₂ ω :=
  maxLoadIn_mono X _ hm ω

/-- `maxLoadFrom` is antitone in the starting bin index `j`. -/
theorem maxLoadFrom_antitone_left {n : ℕ} (X : ℕ → Ω → Fin n) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂)
    (m : ℕ) (ω : Ω) : maxLoadFrom X j₂ m ω ≤ maxLoadFrom X j₁ m ω :=
  maxLoadIn_mono_set X (fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega) m ω

/-- `maxLoadFrom X j m` is measurable whenever every `X r` is measurable. -/
@[fun_prop]
theorem measurable_maxLoadFrom {n : ℕ} [MeasurableSpace Ω] {X : ℕ → Ω → Fin n}
    (hX : ∀ r, Measurable (X r)) (j m : ℕ) : Measurable (maxLoadFrom X j m) :=
  measurable_maxLoadIn hX _ m

/-- `maxLoadFrom X j m` is `P`-a.e. measurable whenever every `X r` is `P`-a.e. measurable. -/
theorem aemeasurable_maxLoadFrom {n : ℕ} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Fin n}
    (hX : ∀ r, AEMeasurable (X r) P) (j m : ℕ) : AEMeasurable (maxLoadFrom X j m) P :=
  aemeasurable_maxLoadIn hX _ m

/-- The maximum load among an arbitrary subset of bins `S : Set ι` after throwing `m` balls. -/
def maxLoadSet (X : ℕ → Ω → ι) (S : Set ι) (m : ℕ) (ω : Ω) : ℕ :=
  ⨆ i : S, binLoad X m i.1 ω

/-- Unfolding formula for `maxLoadSet`. -/
theorem maxLoadSet_def (X : ℕ → Ω → ι) (S : Set ι) (m : ℕ) (ω : Ω) :
    maxLoadSet X S m ω = ⨆ i : S, binLoad X m i.1 ω := (rfl)

private lemma bddAbove_range_binLoad (X : ℕ → Ω → ι) (S : Set ι) (m : ℕ) (ω : Ω) :
    BddAbove (Set.range fun i : S ↦ binLoad X m i.1 ω) :=
  ⟨m, by rintro _ ⟨i, rfl⟩; exact binLoad_le X m i.1 ω⟩

/-- Every bin in `S` has load at most `maxLoadSet X S m ω`. -/
theorem binLoad_le_maxLoadSet {X : ℕ → Ω → ι} {S : Set ι} {i : ι} (hi : i ∈ S)
    (m : ℕ) (ω : Ω) : binLoad X m i ω ≤ maxLoadSet X S m ω :=
  le_ciSup (bddAbove_range_binLoad X S m ω) ⟨i, hi⟩

/-- `maxLoadSet X S m ω ≤ k` iff every bin in `S` has load at most `k`. -/
theorem maxLoadSet_le_iff (X : ℕ → Ω → ι) (S : Set ι) (m k : ℕ) (ω : Ω) :
    maxLoadSet X S m ω ≤ k ↔ ∀ i ∈ S, binLoad X m i ω ≤ k := by
  constructor
  · intro h i hi
    exact (binLoad_le_maxLoadSet hi m ω).trans h
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [maxLoadSet_def]
    · have : Nonempty S := hS.to_subtype
      exact ciSup_le fun i ↦ h i.1 i.2

/-- The maximum load over the empty set of bins is `0`. -/
@[simp, grind =]
theorem maxLoadSet_empty (X : ℕ → Ω → ι) (m : ℕ) (ω : Ω) : maxLoadSet X ∅ m ω = 0 := by
  simp [maxLoadSet_def]

/-- The maximum load over a singleton set of bins `{i}` is `binLoad X m i ω`. -/
@[simp, grind =]
theorem maxLoadSet_singleton (X : ℕ → Ω → ι) (i : ι) (m : ℕ) (ω : Ω) :
    maxLoadSet X {i} m ω = binLoad X m i ω :=
  le_antisymm ((maxLoadSet_le_iff X {i} m _ ω).mpr fun _ hj ↦ hj ▸ le_rfl)
    (binLoad_le_maxLoadSet rfl m ω)

/-- After zero throws, `maxLoadSet` is `0`. -/
@[simp, grind =]
theorem maxLoadSet_zero (X : ℕ → Ω → ι) (S : Set ι) (ω : Ω) : maxLoadSet X S 0 ω = 0 :=
  le_antisymm ((maxLoadSet_le_iff X S 0 0 ω).mpr fun _ _ ↦ by simp) (Nat.zero_le _)

/-- For `1 ≤ k`, `k ≤ maxLoadSet X S m ω` iff some bin in `S` has load at least `k`. -/
theorem le_maxLoadSet_iff (X : ℕ → Ω → ι) (S : Set ι) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (ω : Ω) :
    k ≤ maxLoadSet X S m ω ↔ ∃ i ∈ S, k ≤ binLoad X m i ω := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp only [maxLoadSet_empty] at h; omega
    · have : Nonempty S := hS.to_subtype
      obtain ⟨i, hi⟩ := Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_binLoad X S m ω)
      exact ⟨i.1, i.2, le_of_le_of_eq h hi.symm⟩
  · rintro ⟨i, hiS, hi⟩
    exact hi.trans (binLoad_le_maxLoadSet hiS m ω)

/-- On a finite set `S : Finset ι`, `maxLoadSet` coincides with `maxLoadIn`. -/
@[simp, grind =]
theorem maxLoadSet_coe_finset (X : ℕ → Ω → ι) (S : Finset ι) (m : ℕ) (ω : Ω) :
    maxLoadSet X (S : Set ι) m ω = maxLoadIn X S m ω :=
  le_antisymm ((maxLoadSet_le_iff X S m _ ω).mpr fun _ hi ↦ binLoad_le_maxLoadIn hi m ω)
    ((maxLoadIn_le_iff X S m _ ω).mpr fun _ hi ↦ binLoad_le_maxLoadSet hi m ω)

/-- On `Set.univ` of a finite bin type `ι`, `maxLoadSet` coincides with `maxLoad`. -/
@[simp, grind =]
theorem maxLoadSet_univ [Fintype ι] (X : ℕ → Ω → ι) (m : ℕ) (ω : Ω) :
    maxLoadSet X Set.univ m ω = maxLoad X m ω := by
  rw [← Finset.coe_univ, maxLoadSet_coe_finset, maxLoad_def]

/-- The maximum load over any subset `S` after `m` throws is at most `m`. -/
theorem maxLoadSet_le (X : ℕ → Ω → ι) (S : Set ι) (m : ℕ) (ω : Ω) : maxLoadSet X S m ω ≤ m :=
  (maxLoadSet_le_iff X S m m ω).mpr fun i _ ↦ binLoad_le X m i ω

/-- `maxLoadSet` is monotone in `m`. -/
theorem maxLoadSet_mono (X : ℕ → Ω → ι) (S : Set ι) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ω : Ω) :
    maxLoadSet X S m₁ ω ≤ maxLoadSet X S m₂ ω :=
  (maxLoadSet_le_iff X S m₁ _ ω).mpr fun i hi ↦
    (binLoad_mono X hm i ω).trans (binLoad_le_maxLoadSet hi m₂ ω)

/-- `maxLoadSet` is monotone in the subset `S`. -/
theorem maxLoadSet_mono_set (X : ℕ → Ω → ι) {S₁ S₂ : Set ι} (hS : S₁ ⊆ S₂) (m : ℕ) (ω : Ω) :
    maxLoadSet X S₁ m ω ≤ maxLoadSet X S₂ m ω :=
  (maxLoadSet_le_iff X S₁ m _ ω).mpr fun _ hi ↦ binLoad_le_maxLoadSet (hS hi) m ω

/-- `maxLoadSet X S m` is measurable on countable bin types whenever every `X j` is measurable and
singletons in `ι` are measurable. -/
@[fun_prop]
theorem measurable_maxLoadSet [Countable ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} (hX : ∀ j, Measurable (X j))
    (S : Set ι) (m : ℕ) : Measurable (maxLoadSet X S m) := by
  refine measurable_nat_of_Iic fun r ↦ ?_
  have hset : {ω | maxLoadSet X S m ω ≤ r} = ⋂ i : S, {ω | binLoad X m i.1 ω ≤ r} := by
    ext ω; simp [maxLoadSet_le_iff]
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ (measurable_binLoad hX m i.1) measurableSet_Iic

/-- `maxLoadSet X S m` is `P`-a.e. measurable on countable bin types whenever every `X j` is
`P`-a.e. measurable and singletons in `ι` are measurable. -/
theorem aemeasurable_maxLoadSet [Countable ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {X : ℕ → Ω → ι}
    (hX : ∀ j, AEMeasurable (X j) P) (S : Set ι) (m : ℕ) :
    AEMeasurable (maxLoadSet X S m) P := by
  obtain ⟨Y, hY, hae⟩ := exists_measurable_ae_eq hX
  refine ⟨maxLoadSet Y S m, measurable_maxLoadSet hY S m, ?_⟩
  filter_upwards [hae] with ω hω
  simp only [maxLoadSet_def]
  exact congrArg iSup (funext fun i ↦ by simp_rw [binLoad_eq_sum_indicator, hω])

end BinLoad

/-! ### Waiting times -/

section WaitTime

variable {Ω ι : Type*}

/-- The waiting time (number of throws) until the maximum load over the finite bin type `ι` is at
least `k`. -/
def waitTime [Fintype ι] (X : ℕ → Ω → ι) (k : ℕ) (ω : Ω) : ℕ :=
  sInf {m : ℕ | k ≤ maxLoad X m ω}

/-- Unfolding formula for `waitTime`. -/
theorem waitTime_def [Fintype ι] (X : ℕ → Ω → ι) (k : ℕ) (ω : Ω) :
    waitTime X k ω = sInf {m : ℕ | k ≤ maxLoad X m ω} := (rfl)

/-- Pigeonhole principle: after `(k - 1) * card ι + 1` throws into a finite bin space,
some bin has load at least `k`. -/
theorem exists_le_maxLoad_pigeonhole [Fintype ι] (X : ℕ → Ω → ι) (k : ℕ) (ω : Ω) :
    k ≤ maxLoad X ((k - 1) * Fintype.card ι + 1) ω := by
  by_contra hlt
  push Not at hlt
  have hle : ∀ i : ι, binLoad X ((k - 1) * Fintype.card ι + 1) i ω ≤ k - 1 := fun i ↦ by
    have hi := (binLoad_le_maxLoad X ((k - 1) * Fintype.card ι + 1) i ω).trans_lt hlt
    omega
  have hsum := sum_binLoad X ((k - 1) * Fintype.card ι + 1) ω
  have hbound : ∑ i : ι, binLoad X ((k - 1) * Fintype.card ι + 1) i ω ≤
      (k - 1) * Fintype.card ι :=
    (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by simp [mul_comm])
  omega

/-- The waiting time for a `k`-loaded bin in a finite bin space satisfies the pigeonhole bound
`(k - 1) * card ι + 1`. -/
theorem waitTime_le_pigeonhole [Fintype ι] (X : ℕ → Ω → ι) (k : ℕ) (ω : Ω) :
    waitTime X k ω ≤ (k - 1) * Fintype.card ι + 1 :=
  Nat.sInf_le (exists_le_maxLoad_pigeonhole X k ω)

private lemma waitTime_set_nonempty [Fintype ι] (X : ℕ → Ω → ι) (k : ℕ) (ω : Ω) :
    {m : ℕ | k ≤ maxLoad X m ω}.Nonempty :=
  ⟨(k - 1) * Fintype.card ι + 1, exists_le_maxLoad_pigeonhole X k ω⟩

/-- On a finite bin space, `waitTime X k ω ≤ m` iff `k ≤ maxLoad X m ω`. -/
theorem waitTime_le_iff [Fintype ι] (X : ℕ → Ω → ι) (k m : ℕ) (ω : Ω) :
    waitTime X k ω ≤ m ↔ k ≤ maxLoad X m ω :=
  ⟨fun h ↦ (Nat.sInf_mem (waitTime_set_nonempty X k ω)).trans (maxLoad_mono X h ω),
   fun h ↦ Nat.sInf_le h⟩

/-- On a finite bin space, `m < waitTime X k ω` iff `maxLoad X m ω < k`. -/
theorem lt_waitTime_iff [Fintype ι] (X : ℕ → Ω → ι) (k m : ℕ) (ω : Ω) :
    m < waitTime X k ω ↔ maxLoad X m ω < k := by
  rw [← not_le, ← not_le, waitTime_le_iff]

/-- On a finite bin space, the maximum load at time `waitTime X k ω` is at least `k`. -/
theorem le_maxLoad_waitTime [Fintype ι] (X : ℕ → Ω → ι) (k : ℕ) (ω : Ω) :
    k ≤ maxLoad X (waitTime X k ω) ω :=
  Nat.sInf_mem (waitTime_set_nonempty X k ω)

/-- On a finite bin space, reaching load `k` requires at least `k` throws. -/
theorem le_waitTime [Fintype ι] (X : ℕ → Ω → ι) (k : ℕ) (ω : Ω) :
    k ≤ waitTime X k ω :=
  (le_maxLoad_waitTime X k ω).trans (maxLoad_le X (waitTime X k ω) ω)

/-- Waiting time for load `0` is `0`. -/
@[simp, grind =]
theorem waitTime_zero [Fintype ι] (X : ℕ → Ω → ι) (ω : Ω) : waitTime X 0 ω = 0 := by
  simp [waitTime_def]

/-- Waiting time for load `1` on a finite bin space is `1`. -/
@[simp, grind =]
theorem waitTime_one [Fintype ι] (X : ℕ → Ω → ι) (ω : Ω) : waitTime X 1 ω = 1 :=
  le_antisymm (by simpa using waitTime_le_pigeonhole X 1 ω) (le_waitTime X 1 ω)

/-- Waiting time is monotone in the target load `k`. -/
theorem waitTime_mono [Fintype ι] (X : ℕ → Ω → ι) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (ω : Ω) : waitTime X k₁ ω ≤ waitTime X k₂ ω :=
  (waitTime_le_iff X k₁ _ ω).mpr (hk.trans (le_maxLoad_waitTime X k₂ ω))

/-- `waitTime X k` is measurable whenever every `X j` is measurable and singletons in `ι` are
measurable. -/
@[fun_prop]
theorem measurable_waitTime [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} (hX : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable (waitTime X k) := by
  by_cases hι : Nonempty ι
  · refine measurable_nat_of_Iic fun r ↦ ?_
    simp_rw [waitTime_le_iff]
    exact (measurable_maxLoad hX r) measurableSet_Ici
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hconst : waitTime X k = fun _ ↦ 0 := by
      ext ω
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hempty : {m : ℕ | k ≤ maxLoad X m ω} = ∅ := by
          ext m
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          have : maxLoad X m ω = 0 := by simp [maxLoad_def, maxLoadIn_def]
          omega
        simp [waitTime_def, hempty]
    rw [hconst]
    exact measurable_const

/-- `waitTime X k` is `P`-a.e. measurable whenever every `X j` is `P`-a.e. measurable and
singletons in `ι` are measurable. -/
theorem aemeasurable_waitTime [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {X : ℕ → Ω → ι}
    (hX : ∀ j, AEMeasurable (X j) P) (k : ℕ) : AEMeasurable (waitTime X k) P := by
  obtain ⟨Y, hY, hae⟩ := exists_measurable_ae_eq hX
  refine ⟨waitTime Y k, measurable_waitTime hY k, ?_⟩
  filter_upwards [hae] with ω hω
  have hbin : ∀ m i, binLoad X m i ω = binLoad Y m i ω := fun m i ↦ by
    simp_rw [binLoad_eq_sum_indicator, hω]
  have hmax : ∀ m, maxLoad X m ω = maxLoad Y m ω := fun m ↦ by
    simp only [maxLoad_def, maxLoadIn_def]
    exact Finset.sup_congr rfl fun i _ ↦ hbin m i
  simp_rw [waitTime_def, hmax]

/-- Under a finite measure `P`, `(waitTime X k : Ω → ℝ)` is integrable because `waitTime X k` is
uniformly bounded by `(k - 1) * card ι + 1`. -/
theorem integrable_natCast_waitTime [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ι} (hX : ∀ j, AEMeasurable (X j) P) (k : ℕ) :
    Integrable (fun ω ↦ (waitTime X k ω : ℝ)) P := by
  refine Integrable.of_mem_Icc 0 (((k - 1) * Fintype.card ι + 1 : ℕ) : ℝ)
    ((measurable_from_nat (α := ℝ)).comp_aemeasurable (aemeasurable_waitTime hX k))
    (ae_of_all P fun ω ↦ ⟨Nat.cast_nonneg _, ?_⟩)
  exact_mod_cast waitTime_le_pigeonhole X k ω

/-- The `ℕ∞`-valued waiting time until some bin in `S : Set ι` reaches load at least `k`. -/
def waitTimeSet (X : ℕ → Ω → ι) (S : Set ι) (k : ℕ) (ω : Ω) : ℕ∞ :=
  ⨅ m ∈ {m : ℕ | k ≤ maxLoadSet X S m ω}, (m : ℕ∞)

/-- Unfolding formula for `waitTimeSet`. -/
theorem waitTimeSet_def (X : ℕ → Ω → ι) (S : Set ι) (k : ℕ) (ω : Ω) :
    waitTimeSet X S k ω = ⨅ m ∈ {m : ℕ | k ≤ maxLoadSet X S m ω}, (m : ℕ∞) := (rfl)

/-- For any subset `S : Set ι`, `waitTimeSet X S k ω ≤ m` iff `k ≤ maxLoadSet X S m ω`. -/
theorem waitTimeSet_le_coe_iff (X : ℕ → Ω → ι) (S : Set ι) (k m : ℕ) (ω : Ω) :
    waitTimeSet X S k ω ≤ (m : ℕ∞) ↔ k ≤ maxLoadSet X S m ω := by
  classical
  constructor
  · intro h
    by_cases hne : {n : ℕ | k ≤ maxLoadSet X S n ω}.Nonempty
    · let m₀ : ℕ := Nat.find hne
      have hm₀_mem : k ≤ maxLoadSet X S m₀ ω := Nat.find_spec hne
      have hinf : waitTimeSet X S k ω = (m₀ : ℕ∞) := by
        rw [waitTimeSet_def]
        exact le_antisymm (iInf₂_le (m₀ : ℕ) (hm₀_mem : m₀ ∈ {n : ℕ | k ≤ maxLoadSet X S n ω}))
          (le_iInf₂ fun n hn ↦ Nat.cast_le.mpr (Nat.find_min' hne hn))
      rw [hinf, Nat.cast_le] at h
      exact hm₀_mem.trans (maxLoadSet_mono X S h ω)
    · have hempty : ∀ n, ¬ k ≤ maxLoadSet X S n ω := fun n hn ↦ hne ⟨n, hn⟩
      have htop : waitTimeSet X S k ω = ⊤ := by rw [waitTimeSet_def]; simp [hempty]
      rw [htop] at h
      exact absurd h (not_le_of_gt (WithTop.coe_lt_top m))
  · intro h
    rw [waitTimeSet_def]
    exact iInf₂_le (m : ℕ) (h : m ∈ {n : ℕ | k ≤ maxLoadSet X S n ω})

/-- On a finite bin space, `(waitTime X k ω : ℕ∞)` equals `waitTimeSet X Set.univ k ω`. -/
theorem coe_waitTime_eq_waitTimeSet_univ [Fintype ι]
    (X : ℕ → Ω → ι) (k : ℕ) (ω : Ω) :
    (waitTime X k ω : ℕ∞) = waitTimeSet X Set.univ k ω := by
  refine le_antisymm ?_ ?_
  · have hle : waitTimeSet X Set.univ k ω ≤ (waitTime X k ω : ℕ∞) := by
      rw [waitTimeSet_le_coe_iff, maxLoadSet_univ]
      exact le_maxLoad_waitTime X k ω
    by_contra hlt
    push Not at hlt
    rcases eq_or_ne (waitTimeSet X Set.univ k ω) ⊤ with htop | hne
    · rw [htop] at hle
      exact not_le_of_gt (WithTop.coe_lt_top (waitTime X k ω)) hle
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hm_le : waitTimeSet X Set.univ k ω ≤ (m : ℕ∞) := hm.symm.le
      rw [waitTimeSet_le_coe_iff, maxLoadSet_univ, ← waitTime_le_iff] at hm_le
      have hm_lt : m < waitTime X k ω := Nat.cast_lt.mp (hm ▸ hlt)
      omega
  · rw [waitTimeSet_le_coe_iff, maxLoadSet_univ]
    exact le_maxLoad_waitTime X k ω

/-- Waiting time for load `0` on any bin subset is `0`. -/
@[simp, grind =]
theorem waitTimeSet_zero (X : ℕ → Ω → ι) (S : Set ι) (ω : Ω) : waitTimeSet X S 0 ω = 0 := by
  refine le_antisymm ?_ bot_le
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, waitTimeSet_le_coe_iff]
  exact Nat.zero_le _

/-- Waiting time for `1 ≤ k` on the empty set of bins is `⊤`. -/
theorem waitTimeSet_empty (X : ℕ → Ω → ι) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    waitTimeSet X ∅ k ω = ⊤ := by
  rw [waitTimeSet_def]
  simp [Nat.ne_of_gt hk]

/-- `waitTimeSet` is antitone in the subset `S`. -/
theorem waitTimeSet_mono_set (X : ℕ → Ω → ι) {S₁ S₂ : Set ι} (hS : S₁ ⊆ S₂) (k : ℕ) (ω : Ω) :
    waitTimeSet X S₂ k ω ≤ waitTimeSet X S₁ k ω := by
  rw [waitTimeSet_def, waitTimeSet_def]
  exact le_iInf₂ fun m (hm : k ≤ maxLoadSet X S₁ m ω) ↦
    iInf₂_le (m : ℕ) (hm.trans (maxLoadSet_mono_set X hS m ω) :
      m ∈ {n : ℕ | k ≤ maxLoadSet X S₂ n ω})

/-- `waitTimeSet` is monotone in the target load `k`. -/
theorem waitTimeSet_mono_k (X : ℕ → Ω → ι) (S : Set ι) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (ω : Ω) :
    waitTimeSet X S k₁ ω ≤ waitTimeSet X S k₂ ω := by
  rw [waitTimeSet_def, waitTimeSet_def]
  exact le_iInf₂ fun m (hm : k₂ ≤ maxLoadSet X S m ω) ↦
    iInf₂_le (m : ℕ) (hk.trans hm : m ∈ {n : ℕ | k₁ ≤ maxLoadSet X S n ω})

/-- `waitTimeSet X S k` is measurable on countable bin types whenever every `X j` is measurable
and singletons in `ι` are measurable. -/
@[fun_prop]
theorem measurable_waitTimeSet [Countable ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} (hX : ∀ j, Measurable (X j))
    (S : Set ι) (k : ℕ) : Measurable (waitTimeSet X S k) := by
  rw [ENat.measurable_iff]
  intro n
  have hle : ∀ r : ℕ, MeasurableSet {ω | waitTimeSet X S k ω ≤ (r : ℕ∞)} := fun r ↦ by
    simp_rw [waitTimeSet_le_coe_iff]
    exact (measurable_maxLoadSet hX S r) measurableSet_Ici
  cases n with
  | zero =>
    convert hle 0 using 1
    ext ω
    simp [nonpos_iff_eq_zero]
  | succ n =>
    have hset : (waitTimeSet X S k ⁻¹' {((n + 1 : ℕ) : ℕ∞)}) =
        {ω | waitTimeSet X S k ω ≤ ((n + 1 : ℕ) : ℕ∞)} \
          {ω | waitTimeSet X S k ω ≤ (n : ℕ∞)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · intro h
        rw [h]
        refine ⟨le_rfl, fun hle' ↦ ?_⟩
        have : n + 1 ≤ n := WithTop.coe_le_coe.mp hle'
        omega
      · rintro ⟨h1, h2⟩
        rcases eq_or_ne (waitTimeSet X S k ω) ⊤ with htop | hne
        · rw [htop] at h1
          exact absurd h1 (not_le_of_gt (WithTop.coe_lt_top (n + 1)))
        · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
          have h1' : m ≤ n + 1 := WithTop.coe_le_coe.mp (hm.symm ▸ h1)
          have h2' : ¬ m ≤ n := fun hmn ↦ h2 (hm ▸ WithTop.coe_le_coe.mpr hmn)
          rw [← hm, show m = n + 1 by omega]
          rfl
    rw [hset]
    exact (hle (n + 1)).diff (hle n)

/-- `waitTimeSet X S k` is `P`-a.e. measurable on countable bin types whenever every `X j` is
`P`-a.e. measurable and singletons in `ι` are measurable. -/
theorem aemeasurable_waitTimeSet [Countable ι] [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {X : ℕ → Ω → ι}
    (hX : ∀ j, AEMeasurable (X j) P) (S : Set ι) (k : ℕ) :
    AEMeasurable (waitTimeSet X S k) P := by
  obtain ⟨Y, hY, hae⟩ := exists_measurable_ae_eq hX
  refine ⟨waitTimeSet Y S k, measurable_waitTimeSet hY S k, ?_⟩
  filter_upwards [hae] with ω hω
  have hmax : ∀ m, maxLoadSet X S m ω = maxLoadSet Y S m ω := fun m ↦ by
    simp only [maxLoadSet_def]
    exact congrArg iSup (funext fun i ↦ by simp_rw [binLoad_eq_sum_indicator, hω])
  simp_rw [waitTimeSet_def, hmax]

end WaitTime

/-! ### Canonical product measures and distributional laws -/

section CanonicalMeasure

variable {Ω Ω' ι : Type*}

/-- Canonical infinite product probability measure for i.i.d. balls thrown into finite bins `ι`
according to `p : Convexity.StdSimplex ℝ≥0 ι`. -/
def canonicalBallsMeasure [Fintype ι] [MeasurableSpace ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) : Measure (ℕ → ι) :=
  Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure p

/-- Unfolding formula for `canonicalBallsMeasure`. -/
theorem canonicalBallsMeasure_def [Fintype ι] [MeasurableSpace ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    canonicalBallsMeasure p = Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure p := (rfl)

/-- `canonicalBallsMeasure p` is a probability measure. -/
instance isProbabilityMeasure_canonicalBallsMeasure [Fintype ι] [MeasurableSpace ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) : IsProbabilityMeasure (canonicalBallsMeasure p) := by
  rw [canonicalBallsMeasure_def]
  infer_instance

/-- Coordinate projections are jointly independent under `canonicalBallsMeasure p`. -/
theorem iIndepFun_eval_canonicalBallsMeasure [Fintype ι] [MeasurableSpace ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    iIndepFun (fun j (ω : ℕ → ι) ↦ ω j) (canonicalBallsMeasure p) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ι) ↦ x) (fun _ ↦ measurable_id)

/-- Each coordinate throw under `canonicalBallsMeasure p` has law `categoricalMeasure p`. -/
theorem hasLaw_eval_canonicalBallsMeasure [Fintype ι] [MeasurableSpace ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (j : ℕ) :
    HasLaw (fun (ω : ℕ → ι) ↦ ω j) (categoricalMeasure p) (canonicalBallsMeasure p) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ categoricalMeasure p) j).hasLaw

/-- Any i.i.d. sequence with marginal law `categoricalMeasure p` induces `canonicalBallsMeasure p`
on sequence space `ℕ → ι`. -/
theorem hasLaw_pi_canonicalBallsMeasure [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) :
    HasLaw (fun ω j ↦ X j ω) (canonicalBallsMeasure p) P :=
  hind.hasLaw_infinitePi hX (aemeasurable_pi_iff.mpr fun j ↦ (hX j).aemeasurable)

/-- Canonical infinite product probability measure for i.i.d. balls thrown into arbitrary bins `ι`
according to a probability mass function `p : PMF ι`. -/
def canonicalPMFMeasure [MeasurableSpace ι] (p : PMF ι) : Measure (ℕ → ι) :=
  Measure.infinitePi fun _ : ℕ ↦ p.toMeasure

/-- Unfolding formula for `canonicalPMFMeasure`. -/
theorem canonicalPMFMeasure_def [MeasurableSpace ι] (p : PMF ι) :
    canonicalPMFMeasure p = Measure.infinitePi fun _ : ℕ ↦ p.toMeasure := (rfl)

/-- `canonicalPMFMeasure p` is a probability measure. -/
instance isProbabilityMeasure_canonicalPMFMeasure [MeasurableSpace ι] (p : PMF ι) :
    IsProbabilityMeasure (canonicalPMFMeasure p) := by
  rw [canonicalPMFMeasure_def]
  infer_instance

/-- Coordinate projections are jointly independent under `canonicalPMFMeasure p`. -/
theorem iIndepFun_eval_canonicalPMFMeasure [MeasurableSpace ι] (p : PMF ι) :
    iIndepFun (fun j (ω : ℕ → ι) ↦ ω j) (canonicalPMFMeasure p) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ι) ↦ x) (fun _ ↦ measurable_id)

/-- Each coordinate throw under `canonicalPMFMeasure p` has law `p.toMeasure`. -/
theorem hasLaw_eval_canonicalPMFMeasure [MeasurableSpace ι] (p : PMF ι) (j : ℕ) :
    HasLaw (fun (ω : ℕ → ι) ↦ ω j) p.toMeasure (canonicalPMFMeasure p) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ p.toMeasure) j).hasLaw

/-- Any i.i.d. sequence with marginal law `p.toMeasure` induces `canonicalPMFMeasure p` on
sequence space `ℕ → ι`. -/
theorem hasLaw_pi_canonicalPMFMeasure [MeasurableSpace Ω] [MeasurableSpace ι]
    {P : Measure Ω} {p : PMF ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) p.toMeasure P) :
    HasLaw (fun ω j ↦ X j ω) (canonicalPMFMeasure p) P :=
  hind.hasLaw_infinitePi hX (aemeasurable_pi_iff.mpr fun j ↦ (hX j).aemeasurable)

/-- Event equivalence between waiting time `waitTime X k ω ≤ m` and `k ≤ maxLoad X m ω`. -/
theorem measure_waitTime_le_eq_maxLoad [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (X : ℕ → Ω → ι) (k m : ℕ) :
    P {ω | waitTime X k ω ≤ m} = P {ω | k ≤ maxLoad X m ω} := by
  congr 1; ext ω; exact waitTime_le_iff X k m ω

/-- Real probability identity `P.real {ω | waitTime X k ω ≤ m} = P.real {ω | k ≤ maxLoad X m ω}`. -/
theorem measureReal_waitTime_le_eq_maxLoad [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (X : ℕ → Ω → ι) (k m : ℕ) :
    P.real {ω | waitTime X k ω ≤ m} = P.real {ω | k ≤ maxLoad X m ω} := by
  simp [measureReal_def, measure_waitTime_le_eq_maxLoad]

section MultinomialLaw

variable [MeasurableSpace Ω] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}

/-- The bin load vector after `m` i.i.d. categorical throws has the `m`-trial multinomial law. -/
theorem hasLaw_binLoad_multinomialMeasure (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (m : ℕ) :
    HasLaw (fun ω i ↦ binLoad X m i ω) (multinomialMeasure m p) P := by
  classical
  have h := hind.hasLaw_card_filter_multinomialMeasure hX (Finset.range m)
  rw [Finset.card_range] at h
  convert h using 1
  ext ω i
  exact binLoad_def X m i ω

/-- The load of a fixed bin `i` after `m` i.i.d. categorical throws has law
`Bin(m, p.multinomialCellProbability i)`. -/
theorem hasLaw_binLoad_apply_binomial (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (m : ℕ) (i : ι) :
    HasLaw (binLoad X m i) Bin(m, p.multinomialCellProbability i) P := by
  have heval : HasLaw (fun v : ι → ℕ ↦ v i) Bin(m, p.multinomialCellProbability i)
      (multinomialMeasure m p) :=
    ⟨(measurable_pi_apply i).aemeasurable, map_eval_multinomialMeasure m p i⟩
  simpa [Function.comp_def] using heval.comp (hasLaw_binLoad_multinomialMeasure hind hX m)

/-- The maximum load over a finite subset `S` has the pushforward of `multinomialMeasure m p`
under `v ↦ S.sup v`. -/
theorem hasLaw_maxLoadIn_multinomialMeasure (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (S : Finset ι) (m : ℕ) :
    HasLaw (maxLoadIn X S m) ((multinomialMeasure m p).map fun v : ι → ℕ ↦ S.sup v) P := by
  have hsup : Measurable (fun v : ι → ℕ ↦ S.sup v) := measurable_of_countable _
  exact (hasLaw_map hsup.aemeasurable).comp (hasLaw_binLoad_multinomialMeasure hind hX m)

/-- The maximum load over all bins has the pushforward of `multinomialMeasure m p` under
`v ↦ Finset.univ.sup v`. -/
theorem hasLaw_maxLoad_multinomialMeasure (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (m : ℕ) :
    HasLaw (maxLoad X m)
      ((multinomialMeasure m p).map fun v : ι → ℕ ↦ Finset.univ.sup v) P :=
  hasLaw_maxLoadIn_multinomialMeasure hind hX Finset.univ m

/-- The suffix maximum load `maxLoadFrom` has the corresponding pushforward of
`multinomialMeasure m p`. -/
theorem hasLaw_maxLoadFrom_multinomialMeasure {n : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin n)}
    {X : ℕ → Ω → Fin n} (hind : iIndepFun X P)
    (hX : ∀ r, HasLaw (X r) (categoricalMeasure p) P) (j m : ℕ) :
    HasLaw (maxLoadFrom X j m)
      ((multinomialMeasure m p).map fun v : Fin n → ℕ ↦
        (Finset.univ.filter fun i : Fin n ↦ j ≤ i.1).sup v) P :=
  hasLaw_maxLoadIn_multinomialMeasure hind hX _ m

/-- `P.real {ω | k ≤ maxLoadIn X S m ω}` equals the multinomial measure of
`{v | k ≤ S.sup v}`. -/
theorem measureReal_maxLoadIn_eq_multinomial (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (S : Finset ι) (m k : ℕ) :
    P.real {ω | k ≤ maxLoadIn X S m ω} =
      (multinomialMeasure m p).real {v : ι → ℕ | k ≤ S.sup v} := by
  have hlaw := hasLaw_maxLoadIn_multinomialMeasure hind hX S m
  have hIci : {x : ℕ | k ≤ x} = Set.Ici k := rfl
  rw [hlaw.measureReal_eq (p := fun r ↦ k ≤ r) measurableSet_Ici, hIci,
    map_measureReal_apply (measurable_of_countable _) measurableSet_Ici]
  rfl

/-- `P.real {ω | k ≤ maxLoad X m ω}` equals the multinomial measure of
`{v | k ≤ Finset.univ.sup v}`. -/
theorem measureReal_maxLoad_eq_multinomial (hind : iIndepFun X P)
    (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (m k : ℕ) :
    P.real {ω | k ≤ maxLoad X m ω} =
      (multinomialMeasure m p).real {v : ι → ℕ | k ≤ Finset.univ.sup v} :=
  measureReal_maxLoadIn_eq_multinomial hind hX Finset.univ m k

/-- `P.real {ω | k ≤ maxLoadFrom X j m ω}` equals the corresponding multinomial probability. -/
theorem measureReal_maxLoadFrom_eq_multinomial {n : ℕ} {p : Convexity.StdSimplex ℝ≥0 (Fin n)}
    {X : ℕ → Ω → Fin n} (hind : iIndepFun X P)
    (hX : ∀ r, HasLaw (X r) (categoricalMeasure p) P) (j m k : ℕ) :
    P.real {ω | k ≤ maxLoadFrom X j m ω} =
      (multinomialMeasure m p).real
        {v : Fin n → ℕ | k ≤ (Finset.univ.filter fun i : Fin n ↦ j ≤ i.1).sup v} :=
  measureReal_maxLoadIn_eq_multinomial hind hX _ m k

/-- Law transfer for `maxLoadIn` across i.i.d. sequences with law `categoricalMeasure p`. -/
theorem measureReal_maxLoadIn_eq_of_hasLaw [MeasurableSpace Ω']
    {Q : Measure Ω'} {Y : ℕ → Ω' → ι}
    (hindX : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (hindY : iIndepFun Y Q) (hY : ∀ j, HasLaw (Y j) (categoricalMeasure p) Q)
    (S : Finset ι) (m k : ℕ) :
    P.real {ω | k ≤ maxLoadIn X S m ω} = Q.real {ω' | k ≤ maxLoadIn Y S m ω'} := by
  rw [measureReal_maxLoadIn_eq_multinomial hindX hX S m k,
    measureReal_maxLoadIn_eq_multinomial hindY hY S m k]

/-- Law transfer for `maxLoad` between any two i.i.d. sequences with law `categoricalMeasure p`. -/
theorem measureReal_maxLoad_eq_of_hasLaw [MeasurableSpace Ω']
    {Q : Measure Ω'} {Y : ℕ → Ω' → ι}
    (hindX : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (hindY : iIndepFun Y Q) (hY : ∀ j, HasLaw (Y j) (categoricalMeasure p) Q)
    (m k : ℕ) :
    P.real {ω | k ≤ maxLoad X m ω} = Q.real {ω' | k ≤ maxLoad Y m ω'} :=
  measureReal_maxLoadIn_eq_of_hasLaw hindX hX hindY hY Finset.univ m k

/-- Law transfer for `maxLoadFrom` between any two i.i.d. sequences with law
`categoricalMeasure p`. -/
theorem measureReal_maxLoadFrom_eq_of_hasLaw {n : ℕ} [MeasurableSpace Ω']
    {Q : Measure Ω'} {p : Convexity.StdSimplex ℝ≥0 (Fin n)}
    {X : ℕ → Ω → Fin n} {Y : ℕ → Ω' → Fin n}
    (hindX : iIndepFun X P) (hX : ∀ r, HasLaw (X r) (categoricalMeasure p) P)
    (hindY : iIndepFun Y Q) (hY : ∀ r, HasLaw (Y r) (categoricalMeasure p) Q)
    (j m k : ℕ) :
    P.real {ω | k ≤ maxLoadFrom X j m ω} = Q.real {ω' | k ≤ maxLoadFrom Y j m ω'} :=
  measureReal_maxLoadIn_eq_of_hasLaw hindX hX hindY hY _ m k

/-- Law transfer for `waitTime` between any two i.i.d. sequences with law
`categoricalMeasure p`. -/
theorem measureReal_waitTime_le_eq_of_hasLaw [MeasurableSpace Ω']
    {Q : Measure Ω'} {Y : ℕ → Ω' → ι}
    (hindX : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    (hindY : iIndepFun Y Q) (hY : ∀ j, HasLaw (Y j) (categoricalMeasure p) Q)
    (k m : ℕ) :
    P.real {ω | waitTime X k ω ≤ m} = Q.real {ω' | waitTime Y k ω' ≤ m} := by
  rw [measureReal_waitTime_le_eq_maxLoad, measureReal_waitTime_le_eq_maxLoad]
  exact measureReal_maxLoad_eq_of_hasLaw hindX hX hindY hY m k

end MultinomialLaw

/-- Law transfer for `maxLoadSet` between any two i.i.d. sequences with countable `PMF` law
`p.toMeasure`. -/
theorem measureReal_maxLoadSet_eq_of_hasLaw [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {Q : Measure Ω'} {p : PMF ι}
    {X : ℕ → Ω → ι} {Y : ℕ → Ω' → ι}
    (hindX : iIndepFun X P) (hX : ∀ j, HasLaw (X j) p.toMeasure P)
    (hindY : iIndepFun Y Q) (hY : ∀ j, HasLaw (Y j) p.toMeasure Q)
    (S : Set ι) (m k : ℕ) :
    P.real {ω | k ≤ maxLoadSet X S m ω} = Q.real {ω' | k ≤ maxLoadSet Y S m ω'} := by
  have hpiX := hasLaw_pi_canonicalPMFMeasure hindX hX
  have hpiY := hasLaw_pi_canonicalPMFMeasure hindY hY
  have hmeas : Measurable (maxLoadSet (fun j (x : ℕ → ι) ↦ x j) S m) :=
    measurable_maxLoadSet (fun j ↦ measurable_pi_apply j) S m
  have hset : MeasurableSet {x : ℕ → ι | k ≤ maxLoadSet (fun j x ↦ x j) S m x} :=
    hmeas measurableSet_Ici
  have h1 := hpiX.measureReal_eq (p := fun x : ℕ → ι ↦ k ≤ maxLoadSet (fun j y ↦ y j) S m x) hset
  have h2 := hpiY.measureReal_eq (p := fun x : ℕ → ι ↦ k ≤ maxLoadSet (fun j y ↦ y j) S m x) hset
  have hEq1 : {ω | k ≤ maxLoadSet (fun j x ↦ x j) S m (fun j ↦ X j ω)} =
      {ω | k ≤ maxLoadSet X S m ω} := by ext ω; simp [maxLoadSet_def, binLoad_eq_sum_indicator]
  have hEq2 : {ω' | k ≤ maxLoadSet (fun j x ↦ x j) S m (fun j ↦ Y j ω')} =
      {ω' | k ≤ maxLoadSet Y S m ω'} := by ext ω'; simp [maxLoadSet_def, binLoad_eq_sum_indicator]
  rw [hEq1] at h1
  rw [hEq2] at h2
  exact h1.trans h2.symm

end CanonicalMeasure

end Papers.arxiv_2205_14494
