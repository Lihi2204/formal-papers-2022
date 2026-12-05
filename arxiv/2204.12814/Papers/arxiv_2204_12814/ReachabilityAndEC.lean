/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Doyen, Marie van den Bogaard,
   "Bounds for Synchronizing Markov Decision Processes", arXiv:2204.12814,
   https://arxiv.org/abs/2204.12814. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12814.PathMeasure

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Almost-Sure Reachability and End-Components in Finite MDPs

This module proves the two foundational MDP lemmas from Section 2 of Doyen and van den Bogaard
(`arXiv:2204.12814`):

1. **Lemma 1 (`lem:almost-sure-reach-MDP`)**: the nested fixpoint characterization
   `φ_AS = ν Y. μ X. T ∪ APre(Y, X)` of almost-sure reachability, together with the uniform
   step-independent quantitative bound: if `d₀` is not almost-sure winning for `◇ T`, then for
   every strategy `σ` and every step `i`, `Pr_{d₀}^σ(◇^i T) ≤ 1 - α₀ · α^n`.
2. **Lemma 2 (`lem:ec`)**: under every strategy `σ`, the set of states visited infinitely often
   along a path is an end-component with probability `1`, and consequently
   `liminf_{i → ∞} M_i^σ(ℰ) = 1` (in fact `M_i^σ(ℰ) → 1`).

## Main definitions

* `MDP.innerReachIter`, `MDP.innerReach`, `MDP.outerReachIter`, `MDP.almostSureReachSet`:
  the nested fixpoint computation `ν Y. μ X. T ∪ APre(Y, X)`.
* `infStates`: the set `Inf(π)` of states visited infinitely often along an infinite path `π`.

## Main results

* `MDP.mem_almostSureReachSet_iff`: `q ∈ M.almostSureReachSet T` iff `PMF.pure q` is almost-sure
  winning for `reachEvent T`.
* `MDP.not_almostSureReach_bound` (**Lemma 1**): uniform upper bound `1 - α₀ · α^n` on
  `Pr_{d₀}^σ(◇^i T)` when `d₀` is not almost-sure winning for `◇ T`.
* `MDP.pathProb_isEndComponent_infStates`: `Pr_{d₀}^σ(Inf(π) is an end-component) = 1`.
* `MDP.liminf_endComponentUnion_eq_one` (**Lemma 2**): `liminf_{i → ∞} M_i^σ(ℰ) = 1`.
-/

open Filter
open scoped Topology

public section

namespace Papers.arxiv_2204_12814

section HistoryAppendDecomposition

variable {Q A : Type*}

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b
  simp only [PMF.map_apply, PMF.pure_apply]
  rw [tsum_eq_single a]
  · simp
  · intro x hx; simp [hx]

private theorem history_last_append_of_eq {ρ₁ ρ₂ : History Q A} (h : ρ₁.last = ρ₂.first) :
    (ρ₁.append ρ₂).last = ρ₂.last := by
  cases ρ₂ with
  | start q => simpa [History.append_start, History.first_start] using h
  | step _ _ _ => rfl

private theorem historyDist_finite_support [Finite Q] [Finite A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) :
    (M.historyDist d₀ σ k).support.Finite := by
  induction k with
  | zero =>
    rw [MDP.historyDist_zero]
    have hsub : (d₀.map History.start).support ⊆ Set.range (History.start (A := A)) := by
      intro ρ hρ
      rw [PMF.mem_support_map_iff] at hρ
      rcases hρ with ⟨q, _, rfl⟩
      exact ⟨q, rfl⟩
    exact (Set.finite_range _).subset hsub
  | succ k ih =>
    rw [MDP.historyDist_succ]
    have hsub :
        ((M.historyDist d₀ σ k).bind fun ρ =>
          (σ ρ).bind fun a => (M.delta ρ.last a).map (History.step ρ a)).support ⊆
        (fun t : History Q A × A × Q => History.step t.1 t.2.1 t.2.2) ''
          ((M.historyDist d₀ σ k).support ×ˢ (Set.univ : Set (A × Q))) := by
      intro ρ' hρ'
      rw [PMF.mem_support_bind_iff] at hρ'
      rcases hρ' with ⟨ρ, hρ, hρ'⟩
      rw [PMF.mem_support_bind_iff] at hρ'
      rcases hρ' with ⟨a, _, hρ'⟩
      rw [PMF.mem_support_map_iff] at hρ'
      rcases hρ' with ⟨q', _, rfl⟩
      exact ⟨(ρ, a, q'), ⟨hρ, Set.mem_univ _⟩, rfl⟩
    exact ((ih.prod Set.finite_univ).image _).subset hsub

private theorem historyDist_pure_first (M : MDP Q A) (q : Q) (σ : Strategy Q A) (m : ℕ) :
    ∀ ρ ∈ (M.historyDist (PMF.pure q) σ m).support, ρ.first = q := by
  induction m with
  | zero =>
    intro ρ hρ
    rw [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ
    rcases hρ with ⟨q', hq', rfl⟩
    rw [PMF.mem_support_pure_iff] at hq'
    simpa [History.first_start] using hq'
  | succ m ih =>
    intro ρ hρ
    rw [MDP.historyDist_succ, PMF.mem_support_bind_iff] at hρ
    rcases hρ with ⟨ρ₀, hρ₀, hρ⟩
    rw [PMF.mem_support_bind_iff] at hρ
    rcases hρ with ⟨a, _, hρ⟩
    rw [PMF.mem_support_map_iff] at hρ
    rcases hρ with ⟨q', _, rfl⟩
    exact ih ρ₀ hρ₀

private theorem historyDist_add (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (m₁ m₂ : ℕ) :
    M.historyDist d₀ σ (m₁ + m₂) =
      (M.historyDist d₀ σ m₁).bind fun ρ =>
        (M.historyDist (PMF.pure ρ.last) (σ.shift ρ) m₂).map (ρ.append ·) := by
  induction m₂ with
  | zero =>
    simp only [Nat.add_zero, MDP.historyDist_zero, pmf_map_pure]
    ext ρ
    simp only [PMF.bind_apply, PMF.pure_apply, History.append_start]
    rw [tsum_eq_single ρ]
    · simp
    · intro ρ' hρ'; simp [hρ'.symm]
  | succ m₂ ih =>
    rw [← Nat.add_assoc, MDP.historyDist_succ, ih, PMF.bind_bind]
    congr 1
    funext ρ
    rw [MDP.historyDist_succ, PMF.bind_map, PMF.map_bind]
    ext z
    simp only [PMF.bind_apply]
    refine tsum_congr fun ρ' => ?_
    by_cases hmem : ρ' ∈ (M.historyDist (PMF.pure ρ.last) (σ.shift ρ) m₂).support
    · congr 1
      dsimp only [Function.comp_apply]
      have hlast : (ρ.append ρ').last = ρ'.last :=
        history_last_append_of_eq (historyDist_pure_first M ρ.last (σ.shift ρ) m₂ ρ' hmem).symm
      rw [hlast, Strategy.shift_apply, PMF.map_bind]
      congr 1
      congr 1
      funext a
      rw [PMF.map_comp]
      rfl
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]

private theorem historyDist_ofMemoryless_shift (M : MDP Q A) (f : Q → PMF A)
    (ρ₀ : History Q A) (m : ℕ) :
    M.historyDist (PMF.pure ρ₀.last) ((Strategy.ofMemoryless f).shift ρ₀) m =
      M.historyDist (PMF.pure ρ₀.last) (Strategy.ofMemoryless f) m := by
  induction m with
  | zero => simp only [MDP.historyDist_zero]
  | succ m ih =>
    rw [MDP.historyDist_succ, MDP.historyDist_succ, ih]
    ext z
    simp only [PMF.bind_apply]
    refine tsum_congr fun ρ => ?_
    by_cases hmem : ρ ∈ (M.historyDist (PMF.pure ρ₀.last) (Strategy.ofMemoryless f) m).support
    · have hlast : (ρ₀.append ρ).last = ρ.last :=
        history_last_append_of_eq (historyDist_pure_first M ρ₀.last _ m ρ hmem).symm
      simp [Strategy.shift_apply, Strategy.ofMemoryless_apply, hlast]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]

private theorem allStatesIn_append {T : Set Q} {ρ₁ ρ₂ : History Q A}
    (hlast : ρ₁.last = ρ₂.first) :
    (ρ₁.append ρ₂).allStatesIn T ↔ ρ₁.allStatesIn T ∧ ρ₂.allStatesIn T := by
  induction ρ₂ with
  | start q =>
    simp only [History.first_start] at hlast
    simp only [History.append_start, History.allStatesIn_start]
    constructor
    · intro h
      have hq : ρ₁.last ∈ T := by
        cases ρ₁ with
        | start q₀ => exact (History.allStatesIn_start T q₀).mp h
        | step ρ' a q₀ => exact ((History.allStatesIn_step T ρ' a q₀).mp h).2
      exact ⟨h, hlast ▸ hq⟩
    · exact fun h => h.1
  | step ρ₂ a q ih =>
    simp only [History.first_step] at hlast
    simp only [History.append_step, History.allStatesIn_step, ih hlast, and_assoc]

private theorem probMass_allStatesIn_add [Finite Q] [Finite A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (T : Set Q)
    [DecidablePred fun ρ : History Q A => ρ.allStatesIn T] (m₁ m₂ : ℕ) :
    probMass (M.historyDist d₀ σ (m₁ + m₂)) {ρ | ρ.allStatesIn T} =
      ∑ ρ ∈ (historyDist_finite_support M d₀ σ m₁).toFinset,
        (M.historyDist d₀ σ m₁ ρ).toReal *
          if ρ.allStatesIn T then
            probMass (M.historyDist (PMF.pure ρ.last) (σ.shift ρ) m₂) {ρ' | ρ'.allStatesIn T}
          else 0 := by
  rw [historyDist_add, probMass_bind_of_finite_support _ (historyDist_finite_support M d₀ σ m₁)]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 1
  rw [probMass_map]
  by_cases hρ : ρ.allStatesIn T
  · simp only [hρ, ↓reduceIte]
    have hEq : ∀ ρ' ∈ (M.historyDist (PMF.pure ρ.last) (σ.shift ρ) m₂).support,
        (ρ' ∈ (fun ρ' => ρ.append ρ') ⁻¹' {r | r.allStatesIn T} ↔
          ρ' ∈ {r | r.allStatesIn T}) := by
      intro ρ' hρ'
      have hf := historyDist_pure_first M ρ.last (σ.shift ρ) m₂ ρ' hρ'
      simp [allStatesIn_append hf.symm, hρ]
    set d := M.historyDist (PMF.pure ρ.last) (σ.shift ρ) m₂
    rw [probMass_eq_toOuterMeasure, probMass_eq_toOuterMeasure]
    congr 1
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun ρ' => ?_
    by_cases hmem : ρ' ∈ d.support
    · by_cases h1 : ρ' ∈ {r : History Q A | r.allStatesIn T}
      · have h2 := (hEq ρ' hmem).mpr h1
        rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]
      · have h2 : ρ' ∉ (fun ρ' => ρ.append ρ') ⁻¹' {r : History Q A | r.allStatesIn T} :=
          fun h => h1 ((hEq ρ' hmem).mp h)
        rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h1]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [Set.indicator, hmem]
  · simp only [hρ, ↓reduceIte]
    rw [probMass_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
    rintro ρ' ⟨hmem, hall⟩
    have hf := historyDist_pure_first M ρ.last (σ.shift ρ) m₂ ρ' hmem
    exact hρ ((allStatesIn_append hf.symm).mp hall).1

private theorem probMass_allStatesIn_succ_pure [Fintype Q] [Fintype A]
    (M : MDP Q A) (q : Q) (σ : Strategy Q A) (T : Set Q) (hq : q ∈ T) (m : ℕ) :
    probMass (M.historyDist (PMF.pure q) σ (m + 1)) {ρ | ρ.allStatesIn T} =
      ∑ a : A, (σ (.start q) a).toReal *
        ∑ q' : Q, (M.delta q a q').toReal *
          probMass (M.historyDist (PMF.pure q') (σ.shift (.step (.start q) a q')) m)
            {ρ | ρ.allStatesIn T} := by
  classical
  have h1 : m + 1 = 1 + m := Nat.add_comm m 1
  rw [h1, probMass_allStatesIn_add]
  have hstep1 : M.historyDist (PMF.pure q) σ 1 =
      (σ (.start q)).bind fun a => (M.delta q a).map (History.step (.start q) a) := by
    rw [MDP.historyDist_succ, MDP.historyDist_zero, pmf_map_pure, PMF.pure_bind]
    rfl
  let f : History Q A → ℝ := fun ρ =>
    if ρ.allStatesIn T then
      probMass (M.historyDist (PMF.pure ρ.last) (σ.shift ρ) m) {ρ' | ρ'.allStatesIn T}
    else 0
  change ∑ ρ ∈ (historyDist_finite_support M (PMF.pure q) σ 1).toFinset,
      (M.historyDist (PMF.pure q) σ 1 ρ).toReal * f ρ = _
  have hts :
      ∑ ρ ∈ (historyDist_finite_support M (PMF.pure q) σ 1).toFinset,
        (M.historyDist (PMF.pure q) σ 1 ρ).toReal * f ρ =
      ∑ a : A, ∑ q' : Q,
        ((σ (.start q) a).toReal * (M.delta q a q').toReal) * f (.step (.start q) a q') := by
    have hsupp : ∀ ρ : History Q A,
        ρ ∈ (M.historyDist (PMF.pure q) σ 1).support →
          ∃ a q', ρ = History.step (.start q) a q' := by
      intro ρ hρ
      rw [hstep1, PMF.mem_support_bind_iff] at hρ
      rcases hρ with ⟨a, _, hρ⟩
      rw [PMF.mem_support_map_iff] at hρ
      rcases hρ with ⟨q', _, rfl⟩
      exact ⟨a, q', rfl⟩
    have hval : ∀ a q',
        (M.historyDist (PMF.pure q) σ 1 (.step (.start q) a q')).toReal =
          (σ (.start q) a).toReal * (M.delta q a q').toReal := by
      intro a q'
      rw [M.historyDist_apply_toReal]
      simp [History.len_step, History.len_start, MDP.historyProb_step, MDP.historyProb_start]
    let img : Finset (History Q A) :=
      (Finset.univ : Finset (A × Q)).image fun p => History.step (.start q) p.1 p.2
    have hsub : (historyDist_finite_support M (PMF.pure q) σ 1).toFinset ⊆ img := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      rcases hsupp ρ hρ with ⟨a, q', rfl⟩
      exact Finset.mem_image.mpr ⟨(a, q'), Finset.mem_univ _, rfl⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q' _ => ?_
        rw [hval]
      · rintro ⟨a₁, q₁⟩ _ ⟨a₂, q₂⟩ _ heq
        cases heq; rfl
    · intro ρ _ hnot
      rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hnot
      rw [hnot]; simp
  rw [hts]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ => ?_
  by_cases hq' : q' ∈ T
  · simp [f, hq, hq', mul_assoc]
  · have hzero : probMass (M.historyDist (PMF.pure q') (σ.shift (.step (.start q) a q')) m)
        {ρ | ρ.allStatesIn T} = 0 := by
      rw [probMass_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
      rintro ρ ⟨hmem, hall⟩
      have hf := historyDist_pure_first M q' (σ.shift (.step (.start q) a q')) m ρ hmem
      have hfirst : ∀ r : History Q A, r.allStatesIn T → r.first ∈ T := by
        intro r
        induction r with
        | start x => exact fun h => (History.allStatesIn_start T x).mp h
        | step r' a' x ih => exact fun h => ih ((History.allStatesIn_step T r' a' x).mp h).1
      exact hq' (hf ▸ hfirst ρ hall)
    simp [f, hq, hq', hzero]

end HistoryAppendDecomposition

section Lemma1AlmostSureReach

variable {Q A : Type*}

/-- Inner least-fixpoint iteration `X₀ = ∅`, `X_{k+1} = T ∪ APre(Y, X_k)` for almost-sure
reachability. -/
def MDP.innerReachIter (M : MDP Q A) (T Y : Set Q) : ℕ → Set Q
  | 0 => ∅
  | k + 1 => T ∪ M.apre Y (M.innerReachIter T Y k)

@[simp] theorem MDP.innerReachIter_zero (M : MDP Q A) (T Y : Set Q) :
    M.innerReachIter T Y 0 = ∅ := by rfl

@[simp] theorem MDP.innerReachIter_succ (M : MDP Q A) (T Y : Set Q) (k : ℕ) :
    M.innerReachIter T Y (k + 1) = T ∪ M.apre Y (M.innerReachIter T Y k) := by rfl

/-- The least fixpoint `μ X. T ∪ APre(Y, X)` computed in `|Q|` iterations. -/
def MDP.innerReach [Fintype Q] (M : MDP Q A) (T Y : Set Q) : Set Q :=
  M.innerReachIter T Y (Fintype.card Q)

/-- Formula for `M.innerReach`. -/
theorem MDP.innerReach_eq [Fintype Q] (M : MDP Q A) (T Y : Set Q) :
    M.innerReach T Y = M.innerReachIter T Y (Fintype.card Q) := by rfl

/-- Outer greatest-fixpoint iteration `Y₀ = univ`, `Y_{k+1} = μ X. T ∪ APre(Y_k, X)`. -/
def MDP.outerReachIter [Fintype Q] (M : MDP Q A) (T : Set Q) : ℕ → Set Q
  | 0 => Set.univ
  | k + 1 => M.innerReach T (M.outerReachIter T k)

@[simp] theorem MDP.outerReachIter_zero [Fintype Q] (M : MDP Q A) (T : Set Q) :
    M.outerReachIter T 0 = Set.univ := by rfl

@[simp] theorem MDP.outerReachIter_succ [Fintype Q] (M : MDP Q A) (T : Set Q) (k : ℕ) :
    M.outerReachIter T (k + 1) = M.innerReach T (M.outerReachIter T k) := by rfl

/-- The nested fixpoint `φ_AS = ν Y. μ X. T ∪ APre(Y, X)` characterizing almost-sure
reachability in finite MDPs. -/
def MDP.almostSureReachSet [Fintype Q] (M : MDP Q A) (T : Set Q) : Set Q :=
  M.outerReachIter T (Fintype.card Q)

/-- Formula for `M.almostSureReachSet`. -/
theorem MDP.almostSureReachSet_eq [Fintype Q] (M : MDP Q A) (T : Set Q) :
    M.almostSureReachSet T = M.outerReachIter T (Fintype.card Q) := by rfl

private theorem monotone_seq_stabilizes [Fintype Q] (S : ℕ → Set Q)
    (hmono : Monotone S) (hstep : ∀ k, S k = S (k + 1) → S (k + 1) = S (k + 2)) :
    S (Fintype.card Q) = S (Fintype.card Q + 1) := by
  classical
  by_contra hne
  have hlt : ∀ k ≤ Fintype.card Q, S k ⊂ S (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (hmono (Nat.le_succ k)) fun heq => hne ?_
    have hconst : ∀ d, S (k + d) = S (k + d + 1) := by
      intro d
      induction d with
      | zero => simpa using heq
      | succ d ih => exact hstep (k + d) ih
    have hdiff := hconst (Fintype.card Q - k)
    rwa [Nat.add_sub_cancel' hk] at hdiff
  have hcard : ∀ k ≤ Fintype.card Q + 1, k ≤ (Finset.univ.filter (· ∈ S k)).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hss : Finset.univ.filter (· ∈ S k) ⊂ Finset.univ.filter (· ∈ S (k + 1)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => (hlt k (Nat.le_of_succ_le_succ hk)).ne ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact (hlt k (Nat.le_of_succ_le_succ hk)).le hx
        · ext x
          have := Finset.ext_iff.mp heq x
          simpa using this
      have hlt_card := Finset.card_lt_card hss
      have := ih (Nat.le_of_succ_le hk)
      omega
  have hbig := hcard (Fintype.card Q + 1) le_rfl
  have hle : (Finset.univ.filter (· ∈ S (Fintype.card Q + 1))).card ≤ Fintype.card Q := by
    simpa using Finset.card_le_univ (Finset.univ.filter (· ∈ S (Fintype.card Q + 1)))
  omega

private theorem antitone_seq_stabilizes [Fintype Q] (S : ℕ → Set Q)
    (hanti : Antitone S) (hstep : ∀ k, S k = S (k + 1) → S (k + 1) = S (k + 2)) :
    S (Fintype.card Q) = S (Fintype.card Q + 1) := by
  have hmono : Monotone (fun k => (S k)ᶜ) := fun i j hij => Set.compl_subset_compl.mpr (hanti hij)
  have hstep' : ∀ k, (S k)ᶜ = (S (k + 1))ᶜ → (S (k + 1))ᶜ = (S (k + 2))ᶜ := by
    intro k h
    exact congrArg Set.compl (hstep k (compl_injective h))
  exact compl_injective (monotone_seq_stabilizes (fun k => (S k)ᶜ) hmono hstep')

private theorem innerReachIter_mono_k (M : MDP Q A) (T Y : Set Q) :
    Monotone (M.innerReachIter T Y) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    simp only [MDP.innerReachIter_succ]
    exact Set.union_subset_union_right T (M.apre_mono (subset_refl Y) ih)

private theorem innerReachIter_mono_Y (M : MDP Q A) (T : Set Q) {Y₁ Y₂ : Set Q} (h : Y₁ ⊆ Y₂)
    (k : ℕ) : M.innerReachIter T Y₁ k ⊆ M.innerReachIter T Y₂ k := by
  induction k with
  | zero => exact subset_refl _
  | succ k ih =>
    simp only [MDP.innerReachIter_succ]
    exact Set.union_subset_union_right T (M.apre_mono h ih)

private theorem innerReach_fixpoint [Fintype Q] (M : MDP Q A) (T Y : Set Q) :
    M.innerReach T Y = T ∪ M.apre Y (M.innerReach T Y) := by
  rw [MDP.innerReach_eq]
  exact monotone_seq_stabilizes (M.innerReachIter T Y) (innerReachIter_mono_k M T Y)
    (fun k hk => by rw [MDP.innerReachIter_succ, MDP.innerReachIter_succ, hk])

private theorem innerReach_mono_Y [Fintype Q] (M : MDP Q A) (T : Set Q) {Y₁ Y₂ : Set Q}
    (h : Y₁ ⊆ Y₂) : M.innerReach T Y₁ ⊆ M.innerReach T Y₂ :=
  innerReachIter_mono_Y M T h (Fintype.card Q)

private theorem outerReachIter_anti [Fintype Q] (M : MDP Q A) (T : Set Q) :
    Antitone (M.outerReachIter T) := by
  refine antitone_nat_of_succ_le fun k => ?_
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih =>
    simp only [MDP.outerReachIter_succ]
    exact innerReach_mono_Y M T ih

private theorem almostSureReachSet_fixpoint [Fintype Q] (M : MDP Q A) (T : Set Q) :
    M.almostSureReachSet T = M.innerReach T (M.almostSureReachSet T) := by
  rw [MDP.almostSureReachSet_eq]
  exact antitone_seq_stabilizes (M.outerReachIter T) (outerReachIter_anti M T)
    (fun k hk => by rw [MDP.outerReachIter_succ, MDP.outerReachIter_succ, hk])

private theorem subset_outerReachIter [Fintype Q] (M : MDP Q A) (T : Set Q) (k : ℕ) :
    T ⊆ M.outerReachIter T k := by
  cases k with
  | zero => exact Set.subset_univ T
  | succ k =>
    rw [MDP.outerReachIter_succ, innerReach_fixpoint]
    exact Set.subset_union_left

/-- Uniform memoryless almost-sure reachability strategy: stays inside `M.almostSureReachSet T`
until hitting `T` and achieves uniform geometric decay `(1 - α^n)^r` across every `r * n` steps. -/
theorem MDP.exists_memoryless_almostSureReach_uniform [Fintype Q] [Nonempty Q]
    [Fintype A] [Nonempty A] (M : MDP Q A) (T : Set Q) :
    ∃ act : Q → A,
      (∀ q ∈ M.almostSureReachSet T, q ∉ T → (M.delta q (act q)).support ⊆ M.almostSureReachSet T) ∧
      ∀ r : ℕ, ∀ q ∈ M.almostSureReachSet T,
        probMass (M.historyDist (PMF.pure q) (Strategy.ofMemoryless fun x => PMF.pure (act x))
            (r * Fintype.card Q)) {ρ | ρ.allStatesIn Tᶜ} ≤
          (1 - M.minPosProb ^ Fintype.card Q) ^ r := by
  classical
  set S := M.almostSureReachSet T
  set n := Fintype.card Q
  have hS_eq : S = M.innerReachIter T S n := by
    rw [← MDP.innerReach_eq]
    exact almostSureReachSet_fixpoint M T
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hex_act : ∀ q (hq : q ∈ S ∧ q ∉ T),
      ∃ a : A, (M.delta q a).support ⊆ S ∧
        ((M.delta q a).support ∩
          M.innerReachIter T S (Nat.find (⟨n, hS_eq ▸ hq.1⟩ :
            ∃ m, q ∈ M.innerReachIter T S m) - 1)).Nonempty := by
    intro q ⟨hqS, hqT⟩
    have ex : ∃ m, q ∈ M.innerReachIter T S m := ⟨n, hS_eq ▸ hqS⟩
    set k := Nat.find ex
    have hkpos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      have hmem : q ∈ M.innerReachIter T S k := Nat.find_spec ex
      rw [hk0, MDP.innerReachIter_zero] at hmem
      exact hmem
    have hmem : q ∈ M.innerReachIter T S (k - 1 + 1) := by
      rw [Nat.sub_add_cancel hkpos]
      exact Nat.find_spec ex
    rw [MDP.innerReachIter_succ] at hmem
    exact M.mem_apre_iff.mp (hmem.resolve_left hqT)
  let act : Q → A := fun q =>
    if hq : q ∈ S ∧ q ∉ T then Classical.choose (hex_act q hq) else a₀
  have hact_spec : ∀ q (hqS : q ∈ S) (hqT : q ∉ T),
      (M.delta q (act q)).support ⊆ S ∧
        ((M.delta q (act q)).support ∩
          M.innerReachIter T S
            (Nat.find (⟨n, hS_eq ▸ hqS⟩ : ∃ m, q ∈ M.innerReachIter T S m) - 1)).Nonempty := by
    intro q hqS hqT
    have hq : q ∈ S ∧ q ∉ T := ⟨hqS, hqT⟩
    simpa [act, hq] using Classical.choose_spec (hex_act q hq)
  let f : Q → PMF A := fun q => PMF.pure (act q)
  let σ : Strategy Q A := Strategy.ofMemoryless f
  have hstayS : ∀ m q, q ∈ S →
      ∀ ρ ∈ (M.historyDist (PMF.pure q) σ m).support, ρ.allStatesIn Tᶜ → ρ.last ∈ S := by
    intro m
    induction m with
    | zero =>
      intro q hq ρ hρ _
      rw [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ
      rcases hρ with ⟨q', hq', rfl⟩
      rw [PMF.mem_support_pure_iff] at hq'
      simpa [hq'] using hq
    | succ m ih =>
      intro q hq ρ hρ hall
      rw [MDP.historyDist_succ, PMF.mem_support_bind_iff] at hρ
      rcases hρ with ⟨ρ₀, hρ₀, hρ⟩
      rw [PMF.mem_support_bind_iff] at hρ
      rcases hρ with ⟨a, ha, hρ⟩
      rw [PMF.mem_support_map_iff] at hρ
      rcases hρ with ⟨q', hq', rfl⟩
      have hall' := (History.allStatesIn_step Tᶜ ρ₀ a q').mp hall
      have hlast0 : ρ₀.last ∈ S := ih q hq ρ₀ hρ₀ hall'.1
      have hnotT0 : ρ₀.last ∉ T := by
        cases ρ₀ with
        | start x => exact (History.allStatesIn_start Tᶜ x).mp hall'.1
        | step ρ₁ a₁ x => exact ((History.allStatesIn_step Tᶜ ρ₁ a₁ x).mp hall'.1).2
      have ha_eq : a = act ρ₀.last := by
        simpa [σ, f, Strategy.ofMemoryless_apply, PMF.mem_support_pure_iff] using ha
      rw [ha_eq] at hq'
      exact (hact_spec ρ₀.last hlast0 hnotT0).1 hq'
  have hreach_k : ∀ k q, q ∈ M.innerReachIter T S k →
      M.minPosProb ^ k ≤ probMass (M.historyDist (PMF.pure q) σ k) {ρ | ρ.anyStateIn T} := by
    intro k
    induction k with
    | zero =>
      intro q hq; exact absurd hq (Set.notMem_empty q)
    | succ k ih =>
      intro q hq
      by_cases hqT : q ∈ T
      · have hall1 :
            probMass (M.historyDist (PMF.pure q) σ (k + 1)) {ρ | ρ.anyStateIn T} = 1 := by
          rw [probMass_eq_one_iff]
          intro ρ hρ
          have hf := historyDist_pure_first M q σ (k + 1) ρ hρ
          have hany : ∀ r : History Q A, r.first ∈ T → r.anyStateIn T := by
            intro r
            induction r with
            | start x => exact fun h => (History.anyStateIn_start T x).mpr h
            | step r' a' x ihr =>
              exact fun h => (History.anyStateIn_step T r' a' x).mpr (Or.inl (ihr h))
          exact hany ρ (hf ▸ hqT)
        rw [hall1]
        exact pow_le_one₀ (le_of_lt M.minPosProb_pos) M.minPosProb_le_one
      · have hqS : q ∈ S := by
          by_cases hk : k + 1 ≤ n
          · rw [hS_eq]
            exact innerReachIter_mono_k M T S hk hq
          · have hSfix : T ∪ M.apre S S = S := by
              have h1 := almostSureReachSet_fixpoint M T
              have h2 := innerReach_fixpoint M T S
              change S = M.innerReach T S at h1
              rw [← h1] at h2
              exact h2.symm
            have hfix : ∀ d, M.innerReachIter T S (n + d) = S := by
              intro d
              induction d with
              | zero => exact hS_eq.symm
              | succ d ihd =>
                rw [← Nat.add_assoc, MDP.innerReachIter_succ, ihd, hSfix]
            have heq := hfix (k + 1 - n)
            rw [Nat.add_sub_cancel' (le_of_not_ge hk)] at heq
            rwa [heq] at hq
        have hfind_le :
            Nat.find (⟨n, hS_eq ▸ hqS⟩ : ∃ m, q ∈ M.innerReachIter T S m) ≤ k + 1 :=
          Nat.find_min' _ hq
        obtain ⟨_, ⟨q', hq'supp, hq'mem⟩⟩ := hact_spec q hqS hqT
        have hq'mem' : q' ∈ M.innerReachIter T S k :=
          innerReachIter_mono_k M T S (by omega) hq'mem
        have hcompl_eq : ∀ d : PMF (History Q A),
            probMass d {ρ | ρ.anyStateIn T} = 1 - probMass d {ρ | ρ.allStatesIn Tᶜ} := by
          intro d
          have hset : {ρ : History Q A | ρ.allStatesIn Tᶜ} = {ρ | ρ.anyStateIn T}ᶜ := by
            ext ρ; exact History.allStatesIn_compl_iff ρ T
          rw [hset, probMass_compl]; ring
        rw [hcompl_eq, probMass_allStatesIn_succ_pure M q σ Tᶜ hqT k]
        have hsum_a :
            ∑ a : A, (σ (.start q) a).toReal *
              ∑ x : Q, (M.delta q a x).toReal *
                probMass (M.historyDist (PMF.pure x) (σ.shift (.step (.start q) a x)) k)
                  {ρ | ρ.allStatesIn Tᶜ} =
            ∑ x : Q, (M.delta q (act q) x).toReal *
              probMass (M.historyDist (PMF.pure x) σ k) {ρ | ρ.allStatesIn Tᶜ} := by
          rw [Finset.sum_eq_single (act q)]
          · simp only [σ, f, Strategy.ofMemoryless_apply, History.last_start, PMF.pure_apply_self,
              ENNReal.toReal_one, one_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            have hsh := historyDist_ofMemoryless_shift M f (.step (.start q) (act q) x) k
            simpa only [History.last_step] using congrArg
              (fun d => (M.delta q (act q) x).toReal * probMass d {ρ | ρ.allStatesIn Tᶜ}) hsh
          · intro a _ ha
            simp [σ, f, Strategy.ofMemoryless_apply, PMF.pure_apply_of_ne _ _ ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_a]
        have hsum_one : ∑ x : Q, (M.delta q (act q) x).toReal = 1 := by
          have := probMass_univ (M.delta q (act q))
          rw [probMass_eq_sum] at this
          simpa using this
        have hsub :
            1 - ∑ x : Q, (M.delta q (act q) x).toReal *
              probMass (M.historyDist (PMF.pure x) σ k) {ρ | ρ.allStatesIn Tᶜ} =
            ∑ x : Q, (M.delta q (act q) x).toReal *
              probMass (M.historyDist (PMF.pure x) σ k) {ρ | ρ.anyStateIn T} := by
          calc 1 - ∑ x : Q, (M.delta q (act q) x).toReal *
                  probMass (M.historyDist (PMF.pure x) σ k) {ρ | ρ.allStatesIn Tᶜ}
              = ∑ x : Q, (M.delta q (act q) x).toReal -
                  ∑ x : Q, (M.delta q (act q) x).toReal *
                    probMass (M.historyDist (PMF.pure x) σ k) {ρ | ρ.allStatesIn Tᶜ} := by
                rw [hsum_one]
            _ = ∑ x : Q, (M.delta q (act q) x).toReal *
                  (1 - probMass (M.historyDist (PMF.pure x) σ k) {ρ | ρ.allStatesIn Tᶜ}) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun x _ => by ring
            _ = _ := by
                refine Finset.sum_congr rfl fun x _ => by rw [hcompl_eq]
        rw [hsub]
        have hterm :
            (M.delta q (act q) q').toReal *
              probMass (M.historyDist (PMF.pure q') σ k) {ρ | ρ.anyStateIn T} ≤
            ∑ x : Q, (M.delta q (act q) x).toReal *
              probMass (M.historyDist (PMF.pure x) σ k) {ρ | ρ.anyStateIn T} :=
          Finset.single_le_sum (f := fun x => (M.delta q (act q) x).toReal *
              probMass (M.historyDist (PMF.pure x) σ k) {ρ | ρ.anyStateIn T})
            (fun x _ => mul_nonneg ENNReal.toReal_nonneg (probMass_nonneg _ _))
            (Finset.mem_univ q')
        calc M.minPosProb ^ (k + 1)
            = M.minPosProb * M.minPosProb ^ k := by rw [pow_succ, mul_comm]
          _ ≤ (M.delta q (act q) q').toReal *
                probMass (M.historyDist (PMF.pure q') σ k) {ρ | ρ.anyStateIn T} :=
              mul_le_mul (M.minPosProb_le_of_mem_support hq'supp) (ih q' hq'mem')
                (pow_nonneg (le_of_lt M.minPosProb_pos) k) ENNReal.toReal_nonneg
          _ ≤ _ := hterm
  refine ⟨act, fun q hqS hqT => (hact_spec q hqS hqT).1, ?_⟩
  intro r
  induction r with
  | zero =>
    intro q _
    simpa using probMass_le_one (M.historyDist (PMF.pure q) σ 0) {ρ | ρ.allStatesIn Tᶜ}
  | succ r ihr =>
    intro q hq
    rw [Nat.succ_mul, probMass_allStatesIn_add]
    have hbd_n : ∀ x ∈ S,
        probMass (M.historyDist (PMF.pure x) σ n) {ρ | ρ.allStatesIn Tᶜ} ≤
          1 - M.minPosProb ^ n := by
      intro x hx
      have hset : {ρ : History Q A | ρ.allStatesIn Tᶜ} = {ρ | ρ.anyStateIn T}ᶜ := by
        ext ρ; exact History.allStatesIn_compl_iff ρ T
      rw [hset, probMass_compl]
      linarith [hreach_k n x (hS_eq ▸ hx)]
    calc ∑ ρ ∈ (historyDist_finite_support M (PMF.pure q) σ (r * n)).toFinset,
            (M.historyDist (PMF.pure q) σ (r * n) ρ).toReal *
              (if ρ.allStatesIn Tᶜ then
                probMass (M.historyDist (PMF.pure ρ.last) (σ.shift ρ) n) {ρ' | ρ'.allStatesIn Tᶜ}
              else 0)
        ≤ ∑ ρ ∈ (historyDist_finite_support M (PMF.pure q) σ (r * n)).toFinset,
            (M.historyDist (PMF.pure q) σ (r * n) ρ).toReal *
              (if ρ.allStatesIn Tᶜ then 1 - M.minPosProb ^ n else 0) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          split_ifs with hall
          · rw [historyDist_ofMemoryless_shift M f ρ n]
            exact hbd_n ρ.last
              (hstayS (r * n) q hq ρ ((Set.Finite.mem_toFinset _).mp hρ) hall)
          · exact le_rfl
      _ = (1 - M.minPosProb ^ n) *
            probMass (M.historyDist (PMF.pure q) σ (r * n)) {ρ | ρ.allStatesIn Tᶜ} := by
          have hpm : probMass (M.historyDist (PMF.pure q) σ (r * n)) {ρ | ρ.allStatesIn Tᶜ} =
              ∑ ρ ∈ (historyDist_finite_support M (PMF.pure q) σ (r * n)).toFinset,
                if ρ.allStatesIn Tᶜ then (M.historyDist (PMF.pure q) σ (r * n) ρ).toReal
                else 0 := by
            rw [probMass_eq_toOuterMeasure, PMF.toOuterMeasure_apply,
              tsum_eq_sum (s := (historyDist_finite_support M (PMF.pure q) σ (r * n)).toFinset)]
            · rw [ENNReal.toReal_sum]
              · refine Finset.sum_congr rfl fun ρ _ => ?_
                by_cases hall : ρ.allStatesIn Tᶜ <;> simp [hall]
              · intro ρ _
                by_cases hall : ρ.allStatesIn Tᶜ
                · simpa [hall] using pmf_apply_ne_top _ ρ
                · simp [hall]
            · intro ρ hρ
              rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hρ
              simp [Set.indicator, hρ]
          rw [hpm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          split_ifs <;> ring
      _ ≤ (1 - M.minPosProb ^ n) * (1 - M.minPosProb ^ n) ^ r := by
          refine mul_le_mul_of_nonneg_left (ihr q hq) ?_
          linarith [pow_le_one₀ (le_of_lt M.minPosProb_pos) M.minPosProb_le_one (n := n)]
      _ = (1 - M.minPosProb ^ n) ^ (r + 1) := by rw [pow_succ, mul_comm]

private theorem exists_memoryless_almostSureReach [Fintype Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    ∃ σ : Strategy Q A, ∀ q ∈ M.almostSureReachSet T,
      M.pathProb (PMF.pure q) σ (reachEvent T) = 1 := by
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨act, _, hdecay⟩ := M.exists_memoryless_almostSureReach_uniform T
  let σ : Strategy Q A := Strategy.ofMemoryless fun x => PMF.pure (act x)
  set n := Fintype.card Q
  refine ⟨σ, fun q hq => ?_⟩
  have hzero : M.pathProb (PMF.pure q) σ (alwaysEvent Tᶜ) = 0 := by
    apply le_antisymm _ (M.pathProb_nonneg _ _ _)
    have hle_r : ∀ r : ℕ, M.pathProb (PMF.pure q) σ (alwaysEvent Tᶜ) ≤
        (1 - M.minPosProb ^ n) ^ r := by
      intro r
      rw [M.pathProb_alwaysEvent_eq_iInf]
      calc ⨅ m : ℕ, M.pathProb (PMF.pure q) σ {π | ∀ j ≤ m, (π j).1 ∈ Tᶜ}
          ≤ M.pathProb (PMF.pure q) σ {π | ∀ j ≤ r * n, (π j).1 ∈ Tᶜ} :=
            ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact M.pathProb_nonneg _ _ _⟩ (r * n)
        _ = probMass (M.historyDist (PMF.pure q) σ (r * n)) {ρ | ρ.allStatesIn Tᶜ} :=
            M.pathProb_alwaysUpTo (PMF.pure q) σ (r * n) Tᶜ
        _ ≤ (1 - M.minPosProb ^ n) ^ r := hdecay r q hq
    have hlt1 : 1 - M.minPosProb ^ n < 1 := by
      linarith [pow_pos M.minPosProb_pos n]
    have hnn : 0 ≤ 1 - M.minPosProb ^ n := by
      linarith [pow_le_one₀ (le_of_lt M.minPosProb_pos) M.minPosProb_le_one (n := n)]
    have htend : Tendsto (fun r : ℕ => (1 - M.minPosProb ^ n) ^ r) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1
    exact ge_of_tendsto htend (Eventually.of_forall hle_r)
  linarith [M.pathProb_reachEvent_add_alwaysEvent_compl (PMF.pure q) σ T]

private theorem exists_rank_of_not_mem_outerReachIter [Fintype Q]
    (M : MDP Q A) (T : Set Q) {k : ℕ} {q : Q} (hnot : q ∉ M.outerReachIter T k) :
    ∃ j < k, q ∈ M.outerReachIter T j \ M.outerReachIter T (j + 1) := by
  classical
  have hex : ∃ j, q ∉ M.outerReachIter T j := ⟨k, hnot⟩
  set r := Nat.find hex
  have hr_le : r ≤ k := Nat.find_min' hex hnot
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    have hspec : q ∉ M.outerReachIter T r := Nat.find_spec hex
    rw [hr0, MDP.outerReachIter_zero] at hspec
    exact hspec (Set.mem_univ q)
  refine ⟨r - 1, by omega, ?_, ?_⟩
  · by_contra h
    exact Nat.find_min hex (Nat.sub_lt hr_pos zero_lt_one) h
  · rw [Nat.sub_add_cancel hr_pos]
    exact Nat.find_spec hex

private theorem not_mem_almostSureReachSet_always_compl_ge [Fintype Q] [Nonempty Q]
    [Fintype A] [Nonempty A] (M : MDP Q A) (T : Set Q) :
    ∀ k : ℕ, ∀ q ∈ M.outerReachIter T k \ M.outerReachIter T (k + 1),
      ∀ (σ : Strategy Q A) (m : ℕ),
        M.minPosProb ^ k ≤ probMass (M.historyDist (PMF.pure q) σ m) {ρ | ρ.allStatesIn Tᶜ} := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro q ⟨hqY, hqNotY⟩ σ m
    induction m generalizing q σ with
    | zero =>
      have hqNotT : q ∉ T := fun hT => hqNotY (subset_outerReachIter M T (k + 1) hT)
      rw [MDP.historyDist_zero, pmf_map_pure,
        probMass_pure_of_mem ((History.allStatesIn_start Tᶜ q).mpr hqNotT)]
      exact pow_le_one₀ (le_of_lt M.minPosProb_pos) M.minPosProb_le_one
    | succ m ihm =>
      have hqNotT : q ∉ T := fun hT => hqNotY (subset_outerReachIter M T (k + 1) hT)
      rw [probMass_allStatesIn_succ_pure M q σ Tᶜ hqNotT m]
      have hqNotApre : q ∉ M.apre (M.outerReachIter T k) (M.outerReachIter T (k + 1)) := by
        intro hapre
        apply hqNotY
        rw [MDP.outerReachIter_succ, innerReach_fixpoint]
        exact Or.inr hapre
      have hsum_a_one : ∑ a : A, (σ (.start q) a).toReal = 1 := by
        have := probMass_univ (σ (.start q))
        rw [probMass_eq_sum] at this
        simpa using this
      calc M.minPosProb ^ k
          = ∑ a : A, (σ (.start q) a).toReal * M.minPosProb ^ k := by
            rw [← Finset.sum_mul, hsum_a_one, one_mul]
        _ ≤ ∑ a : A, (σ (.start q) a).toReal *
              ∑ q' : Q, (M.delta q a q').toReal *
                probMass (M.historyDist (PMF.pure q') (σ.shift (.step (.start q) a q')) m)
                  {ρ | ρ.allStatesIn Tᶜ} := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            by_cases hsub : (M.delta q a).support ⊆ M.outerReachIter T k
            · have hdisj : (M.delta q a).support ∩ M.outerReachIter T (k + 1) = ∅ := by
                by_contra hne
                exact hqNotApre (M.mem_apre_iff.mpr ⟨a, hsub, Set.nonempty_iff_ne_empty.mpr hne⟩)
              have hsum_q_one : ∑ q' : Q, (M.delta q a q').toReal = 1 := by
                have := probMass_univ (M.delta q a)
                rw [probMass_eq_sum] at this
                simpa using this
              calc M.minPosProb ^ k
                  = ∑ q' : Q, (M.delta q a q').toReal * M.minPosProb ^ k := by
                    rw [← Finset.sum_mul, hsum_q_one, one_mul]
                _ ≤ _ := by
                    refine Finset.sum_le_sum fun q' _ => ?_
                    by_cases hq' : q' ∈ (M.delta q a).support
                    · have hnot1 : q' ∉ M.outerReachIter T (k + 1) := by
                        intro h1
                        have : q' ∈ (M.delta q a).support ∩ M.outerReachIter T (k + 1) := ⟨hq', h1⟩
                        rw [hdisj] at this
                        exact this
                      exact mul_le_mul_of_nonneg_left
                        (ihm q' (hsub hq') hnot1 (σ.shift (.step (.start q) a q')))
                        ENNReal.toReal_nonneg
                    · rw [PMF.mem_support_iff, not_not] at hq'
                      simp [hq']
            · rw [Set.not_subset] at hsub
              rcases hsub with ⟨q', hq'supp, hq'notY⟩
              obtain ⟨j, hj_lt, hq'j⟩ := exists_rank_of_not_mem_outerReachIter M T hq'notY
              have hih := ihk j hj_lt q' hq'j (σ.shift (.step (.start q) a q')) m
              have hpow : M.minPosProb ^ k ≤ M.minPosProb * M.minPosProb ^ j := by
                calc M.minPosProb ^ k
                    ≤ M.minPosProb ^ (j + 1) :=
                      pow_le_pow_of_le_one (le_of_lt M.minPosProb_pos) M.minPosProb_le_one
                        (Nat.succ_le_of_lt hj_lt)
                  _ = M.minPosProb * M.minPosProb ^ j := by rw [pow_succ, mul_comm]
              calc M.minPosProb ^ k
                  ≤ M.minPosProb * M.minPosProb ^ j := hpow
                _ ≤ (M.delta q a q').toReal *
                      probMass (M.historyDist (PMF.pure q') (σ.shift (.step (.start q) a q')) m)
                        {ρ | ρ.allStatesIn Tᶜ} :=
                    mul_le_mul (M.minPosProb_le_of_mem_support hq'supp) hih
                      (pow_nonneg (le_of_lt M.minPosProb_pos) _) ENNReal.toReal_nonneg
                _ ≤ _ :=
                    Finset.single_le_sum
                      (f := fun x => (M.delta q a x).toReal *
                        probMass (M.historyDist (PMF.pure x) (σ.shift (.step (.start q) a x)) m)
                          {ρ | ρ.allStatesIn Tᶜ})
                      (fun x _ => mul_nonneg ENNReal.toReal_nonneg (probMass_nonneg _ _))
                      (Finset.mem_univ q')

/-- Pure-state almost-sure reachability characterization (`φ_AS = ν Y. μ X. T ∪ APre(Y, X)`). -/
theorem MDP.mem_almostSureReachSet_iff [Fintype Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) (q : Q) :
    q ∈ M.almostSureReachSet T ↔ M.IsAlmostSureWinningEvent (PMF.pure q) (reachEvent T) := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [M.isAlmostSureWinningEvent_iff]
  constructor
  · intro hq
    obtain ⟨σ, hσ⟩ := exists_memoryless_almostSureReach M T
    exact ⟨σ, hσ q hq⟩
  · intro ⟨σ, hσ⟩
    by_contra hnot
    obtain ⟨j, _, hqj⟩ := exists_rank_of_not_mem_outerReachIter M T hnot
    have hcompl_ge : M.minPosProb ^ j ≤ M.pathProb (PMF.pure q) σ (alwaysEvent Tᶜ) := by
      rw [M.pathProb_alwaysEvent_eq_iInf]
      refine le_ciInf fun m => ?_
      rw [M.pathProb_alwaysUpTo]
      exact not_mem_almostSureReachSet_always_compl_ge M T j q hqj σ m
    have hpos : 0 < M.minPosProb ^ j := pow_pos M.minPosProb_pos _
    linarith [M.pathProb_reachEvent_add_alwaysEvent_compl (PMF.pure q) σ T]

/-- Distribution-level almost-sure reachability characterization. -/
theorem MDP.isAlmostSureWinning_reachEvent_iff [Fintype Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    M.IsAlmostSureWinningEvent d₀ (reachEvent T) ↔ d₀.support ⊆ M.almostSureReachSet T := by
  rw [M.isAlmostSureWinningEvent_iff]
  constructor
  · rintro ⟨σ, hσ⟩ q hq
    rw [M.mem_almostSureReachSet_iff, M.isAlmostSureWinningEvent_iff]
    exact ⟨σ, (M.pathProb_eq_one_iff_forall_support d₀ σ (measurableSet_reachEvent T)).mp hσ q hq⟩
  · intro hsub
    obtain ⟨σ, hσ⟩ := exists_memoryless_almostSureReach M T
    refine ⟨σ, (M.pathProb_eq_one_iff_forall_support d₀ σ (measurableSet_reachEvent T)).mpr ?_⟩
    exact fun q hq => hσ q (hsub hq)

/-- **Lemma 1 (`lem:almost-sure-reach-MDP`)**: If a distribution `d₀` is not almost-sure winning
for the reachability objective `◇ T` in a finite MDP `M`, then for every strategy `σ`,
`Pr_{d₀}^σ(□ Tᶜ) ≥ α₀ · α^n`, and hence `Pr_{d₀}^σ(◇ T) ≤ 1 - α₀ · α^n` and
`Pr_{d₀}^σ(◇^i T) = M_i^σ(T) ≤ 1 - α₀ · α^n` for all `i ≥ 0`. -/
theorem MDP.not_almostSureReach_always_compl_ge [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q)
    (hnot : ¬ M.IsAlmostSureWinningEvent d₀ (reachEvent T)) (σ : Strategy Q A) :
    minPosDistProb d₀ * M.minPosProb ^ Fintype.card Q ≤ M.pathProb d₀ σ (alwaysEvent Tᶜ) := by
  rw [M.isAlmostSureWinning_reachEvent_iff, Set.not_subset] at hnot
  rcases hnot with ⟨q₀, hq₀supp, hq₀not⟩
  obtain ⟨j, hj_lt, hq₀j⟩ := exists_rank_of_not_mem_outerReachIter M T hq₀not
  have hq₀_ge : M.minPosProb ^ Fintype.card Q ≤ M.pathProb (PMF.pure q₀) σ (alwaysEvent Tᶜ) := by
    have hpow : M.minPosProb ^ Fintype.card Q ≤ M.minPosProb ^ j :=
      pow_le_pow_of_le_one (le_of_lt M.minPosProb_pos) M.minPosProb_le_one (le_of_lt hj_lt)
    rw [M.pathProb_alwaysEvent_eq_iInf]
    refine hpow.trans (le_ciInf fun m => ?_)
    rw [M.pathProb_alwaysUpTo]
    exact not_mem_almostSureReachSet_always_compl_ge M T j q₀ hq₀j σ m
  rw [M.pathProb_init_sum d₀ σ (measurableSet_alwaysEvent Tᶜ)]
  calc minPosDistProb d₀ * M.minPosProb ^ Fintype.card Q
      ≤ (d₀ q₀).toReal * M.pathProb (PMF.pure q₀) σ (alwaysEvent Tᶜ) :=
        mul_le_mul (minPosDistProb_le_of_mem_support d₀ hq₀supp) hq₀_ge
          (pow_nonneg (le_of_lt M.minPosProb_pos) _) ENNReal.toReal_nonneg
    _ ≤ ∑ q : Q, (d₀ q).toReal * M.pathProb (PMF.pure q) σ (alwaysEvent Tᶜ) :=
        Finset.single_le_sum
          (f := fun q => (d₀ q).toReal * M.pathProb (PMF.pure q) σ (alwaysEvent Tᶜ))
          (fun q _ => mul_nonneg ENNReal.toReal_nonneg (M.pathProb_nonneg _ _ _))
          (Finset.mem_univ q₀)

/-- **Lemma 1 (`lem:almost-sure-reach-MDP`)**: Exact-step reachability bound
`Pr_{d₀}^σ(◇^i T) ≤ 1 - α₀ · α^n` for all strategies `σ` and steps `i ≥ 0`. -/
theorem MDP.not_almostSureReach_bound [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q)
    (hnot : ¬ M.IsAlmostSureWinningEvent d₀ (reachEvent T)) (σ : Strategy Q A) (i : ℕ) :
    M.pathProb d₀ σ (atStepEvent i T) ≤ 1 - minPosDistProb d₀ * M.minPosProb ^ Fintype.card Q := by
  have h1 := M.not_almostSureReach_always_compl_ge d₀ T hnot σ
  have h2 := M.pathProb_reachEvent_add_alwaysEvent_compl d₀ σ T
  have h3 : M.pathProb d₀ σ (atStepEvent i T) ≤ M.pathProb d₀ σ (reachEvent T) := by
    rw [M.pathProb_atStepEvent]
    exact M.probMass_dist_le_pathProb_reachEvent d₀ σ i T
  linarith

/-- Distribution-mass form of Lemma 1: `M_i^σ(T) ≤ 1 - α₀ · α^n`. -/
theorem MDP.not_almostSureReach_probMass_le [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q)
    (hnot : ¬ M.IsAlmostSureWinningEvent d₀ (reachEvent T)) (σ : Strategy Q A) (i : ℕ) :
    probMass (M.dist d₀ σ i) T ≤ 1 - minPosDistProb d₀ * M.minPosProb ^ Fintype.card Q := by
  rw [← M.pathProb_atStepEvent]
  exact M.not_almostSureReach_bound d₀ T hnot σ i

end Lemma1AlmostSureReach

section Lemma2EndComponents

variable {Q A : Type*}

/-- The set `Inf(π)` of states visited infinitely often along an infinite path `π`. -/
def infStates (π : ℕ → Q × A) : Set Q :=
  {q | ∀ N : ℕ, ∃ i ≥ N, (π i).1 = q}

/-- Characterization of membership in `infStates π`. -/
theorem mem_infStates_iff {π : ℕ → Q × A} {q : Q} :
    q ∈ infStates π ↔ ∀ N : ℕ, ∃ i ≥ N, (π i).1 = q :=
  Iff.rfl

private def History.stayFrom (S : Set Q) (N : ℕ) : History Q A → Prop
  | .start q => N = 0 → q ∈ S
  | .step ρ _ q => ρ.stayFrom S N ∧ (N ≤ ρ.len + 1 → q ∈ S)

private theorem History.ofPath_stayFrom_iff (π : ℕ → Q × A) (S : Set Q) (N m : ℕ) :
    (History.ofPath π m).stayFrom S N ↔ ∀ j, N ≤ j → j ≤ m → (π j).1 ∈ S := by
  induction m with
  | zero =>
    simp only [History.ofPath_zero, History.stayFrom, Nat.le_zero]
    constructor
    · intro h j hj1 hj2; subst hj2; exact h (Nat.le_zero.mp hj1)
    · intro h hN; exact h 0 (Nat.le_of_eq hN) rfl
  | succ m ih =>
    simp only [History.ofPath_succ, History.stayFrom, History.len_ofPath, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj1 hj2
      rcases Nat.of_le_succ hj2 with hle | rfl
      · exact h1 j hj1 hle
      · exact h2 hj1
    · intro h
      exact ⟨fun j hj1 hj2 => h j hj1 (Nat.le_succ_of_le hj2), fun hN => h (m + 1) hN le_rfl⟩

private def History.stepCountFrom (inc : Q → Q → Bool) (N : ℕ) : History Q A → ℕ
  | .start _ => 0
  | .step ρ _ q' => ρ.stepCountFrom inc N + if N ≤ ρ.len ∧ inc ρ.last q' then 1 else 0

private theorem History.stepCountFrom_eq_zero_of_le (inc : Q → Q → Bool) (N : ℕ)
    {ρ : History Q A} (hle : ρ.len ≤ N) : ρ.stepCountFrom inc N = 0 := by
  induction ρ with
  | start _ => rfl
  | step ρ a q' ih =>
    simp only [History.len_step] at hle
    have hnot : ¬ N ≤ ρ.len := by omega
    simp [History.stepCountFrom, hnot, ih (by omega)]

private theorem History.stepCountFrom_ofPath_mono (inc : Q → Q → Bool) (N : ℕ)
    (π : ℕ → Q × A) : Monotone (fun m => (History.ofPath π m).stepCountFrom inc N) := by
  refine monotone_nat_of_le_succ fun m => ?_
  simp only [History.ofPath_succ, History.stepCountFrom]
  exact Nat.le_add_right _ _

private theorem History.stepCountFrom_ofPath_succ_of_inc (inc : Q → Q → Bool) (N : ℕ)
    (π : ℕ → Q × A) {t : ℕ} (ht : N ≤ t) (hinc : inc (π t).1 (π (t + 1)).1 = true) :
    (History.ofPath π t).stepCountFrom inc N + 1 =
      (History.ofPath π (t + 1)).stepCountFrom inc N := by
  simp [History.ofPath_succ, History.stepCountFrom, History.len_ofPath, History.last_ofPath,
    ht, hinc]

private theorem probMass_stayFrom_stepCount_le [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (S : Set Q) (inc : Q → Q → Bool) (N : ℕ)
    (hleaky : ∀ q ∈ S, ∀ a : A,
      (∀ q' ∈ (M.delta q a).support, q' ∈ S → inc q q' = false) ∨
        probMass (M.delta q a) S ≤ 1 - M.minPosProb)
    (k m : ℕ) :
    probMass (M.historyDist d₀ σ (N + m))
        {ρ | ρ.stayFrom S N ∧ k ≤ ρ.stepCountFrom inc N} ≤
      (1 - M.minPosProb) ^ k := by
  classical
  let c : ℝ := 1 - M.minPosProb
  have hc_nn : 0 ≤ c := by linarith [M.minPosProb_le_one]
  have hc_le1 : c ≤ 1 := by linarith [M.minPosProb_pos]
  let wt : History Q A → ℝ := fun ρ =>
    if ρ.stayFrom S N then c ^ (k - min (ρ.stepCountFrom inc N) k) else 0
  have hwt_nn : ∀ ρ, 0 ≤ wt ρ := by
    intro ρ; simp only [wt]; split_ifs
    · exact pow_nonneg hc_nn _
    · exact le_rfl
  let V : ℕ → ℝ := fun t =>
    ∑ ρ ∈ (historyDist_finite_support M d₀ σ (N + t)).toFinset,
      (M.historyDist d₀ σ (N + t) ρ).toReal * wt ρ
  have hV_step : ∀ t, V (t + 1) ≤ V t := by
    intro t
    have hV1 : V (t + 1) =
        ∑ ρ ∈ (historyDist_finite_support M d₀ σ (N + t)).toFinset,
          (M.historyDist d₀ σ (N + t) ρ).toReal *
            ∑ a : A, (σ ρ a).toReal *
              ∑ q' : Q, (M.delta ρ.last a q').toReal * wt (.step ρ a q') := by
      let S₀ := (historyDist_finite_support M d₀ σ (N + t)).toFinset
      let S₁ := (historyDist_finite_support M d₀ σ (N + (t + 1))).toFinset
      let img : Finset (History Q A) :=
        (S₀ ×ˢ (Finset.univ : Finset (A × Q))).image fun p => History.step p.1 p.2.1 p.2.2
      have hsub : S₁ ⊆ img := by
        intro ρ' hρ'
        rw [Set.Finite.mem_toFinset] at hρ'
        rw [← Nat.add_assoc, MDP.historyDist_succ, PMF.mem_support_bind_iff] at hρ'
        rcases hρ' with ⟨ρ, hρ, hρ'⟩
        rw [PMF.mem_support_bind_iff] at hρ'
        rcases hρ' with ⟨a, _, hρ'⟩
        rw [PMF.mem_support_map_iff] at hρ'
        rcases hρ' with ⟨q', _, rfl⟩
        exact Finset.mem_image.mpr
          ⟨(ρ, a, q'),
            Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hρ, Finset.mem_univ _⟩, rfl⟩
      have hval : ∀ ρ a q',
          (M.historyDist d₀ σ (N + t + 1) (.step ρ a q')).toReal =
            (M.historyDist d₀ σ (N + t) ρ).toReal * (σ ρ a).toReal *
              (M.delta ρ.last a q').toReal := by
        intro ρ a q'
        rw [M.historyDist_apply_toReal, M.historyDist_apply_toReal, MDP.historyProb_step,
          History.len_step]
        simp only [Nat.add_right_cancel_iff]
        split_ifs <;> ring
      change ∑ ρ' ∈ S₁, (M.historyDist d₀ σ (N + (t + 1)) ρ').toReal * wt ρ' = _
      rw [Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q' _ => ?_
          rw [← Nat.add_assoc, hval]
          ring
        · rintro ⟨ρ₁, a₁, q₁⟩ _ ⟨ρ₂, a₂, q₂⟩ _ heq
          cases heq; rfl
      · intro ρ' _ hnot
        rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hnot
        simp [hnot]
    rw [hV1]
    refine Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hρlen : ρ.len = N + t := by
      have hmem := (Set.Finite.mem_toFinset _).mp hρ
      have hpos : 0 < (M.historyDist d₀ σ (N + t) ρ).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmem) (pmf_apply_ne_top _ _)
      rw [M.historyDist_apply_toReal] at hpos
      by_contra hne
      simp [hne] at hpos
    by_cases hstay : ρ.stayFrom S N
    · have hlastS : ρ.last ∈ S := by
        cases ρ with
        | start q =>
          simp only [History.len_start] at hρlen
          exact hstay (by omega)
        | step ρ' a q =>
          simp only [History.len_step] at hρlen
          exact hstay.2 (by omega)
      have hsum_a_one : ∑ a : A, (σ ρ a).toReal = 1 := by
        have := probMass_univ (σ ρ)
        rw [probMass_eq_sum] at this
        simpa using this
      calc ∑ a : A, (σ ρ a).toReal *
              ∑ q' : Q, (M.delta ρ.last a q').toReal * wt (.step ρ a q')
          ≤ ∑ a : A, (σ ρ a).toReal * wt ρ := by
            refine Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            set j := ρ.stepCountFrom inc N
            have hwtρ : wt ρ = c ^ (k - min j k) := by simp [wt, hstay, j]
            rw [hwtρ]
            have hsum_q_one : ∑ q' : Q, (M.delta ρ.last a q').toReal = 1 := by
              have := probMass_univ (M.delta ρ.last a)
              rw [probMass_eq_sum] at this
              simpa using this
            by_cases hjk : k ≤ j
            · have hmin : min j k = k := min_eq_right hjk
              rw [hmin, Nat.sub_self, pow_zero]
              calc ∑ q' : Q, (M.delta ρ.last a q').toReal * wt (.step ρ a q')
                  ≤ ∑ q' : Q, (M.delta ρ.last a q').toReal * 1 := by
                    refine Finset.sum_le_sum fun q' _ =>
                      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                    simp only [wt]
                    split_ifs
                    · exact pow_le_one₀ hc_nn hc_le1
                    · exact zero_le_one
                _ = 1 := by simp [hsum_q_one]
            · have hjlt : j < k := lt_of_not_ge hjk
              have hmin : min j k = j := min_eq_left (le_of_lt hjlt)
              rw [hmin]
              rcases hleaky ρ.last hlastS a with hnoinc | hleak
              · calc ∑ q' : Q, (M.delta ρ.last a q').toReal * wt (.step ρ a q')
                    ≤ ∑ q' : Q, (M.delta ρ.last a q').toReal * c ^ (k - j) := by
                      refine Finset.sum_le_sum fun q' _ => ?_
                      by_cases hsupp : q' ∈ (M.delta ρ.last a).support
                      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                        by_cases hq'S : q' ∈ S
                        · have hfalse := hnoinc q' hsupp hq'S
                          have hstay' : (History.step ρ a q').stayFrom S N :=
                            ⟨hstay, fun _ => hq'S⟩
                          have hcnt' : (History.step ρ a q').stepCountFrom inc N = j := by
                            simp [History.stepCountFrom, hfalse, j]
                          simp [wt, hstay', hcnt', hmin]
                        · have hnstay' : ¬ (History.step ρ a q').stayFrom S N := by
                            intro h; exact hq'S (h.2 (by omega))
                          simp [wt, hnstay', pow_nonneg hc_nn]
                      · rw [PMF.mem_support_iff, not_not] at hsupp
                        simp [hsupp]
                  _ = c ^ (k - j) := by rw [← Finset.sum_mul, hsum_q_one, one_mul]
              · calc ∑ q' : Q, (M.delta ρ.last a q').toReal * wt (.step ρ a q')
                    ≤ ∑ q' : Q, (if q' ∈ S then (M.delta ρ.last a q').toReal else 0) *
                        c ^ (k - (j + 1)) := by
                      refine Finset.sum_le_sum fun q' _ => ?_
                      by_cases hq'S : q' ∈ S
                      · simp only [hq'S, ↓reduceIte]
                        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                        have hstay' : (History.step ρ a q').stayFrom S N :=
                          ⟨hstay, fun _ => hq'S⟩
                        simp only [wt, hstay', ↓reduceIte]
                        have hle_cnt :
                            min ((History.step ρ a q').stepCountFrom inc N) k ≤ j + 1 := by
                          simp only [History.stepCountFrom, j]
                          split_ifs <;> omega
                        exact pow_le_pow_of_le_one hc_nn hc_le1 (Nat.sub_le_sub_left hle_cnt k)
                      · have hnstay' : ¬ (History.step ρ a q').stayFrom S N := by
                          intro h; exact hq'S (h.2 (by omega))
                        simp [wt, hq'S, hnstay']
                  _ = probMass (M.delta ρ.last a) S * c ^ (k - (j + 1)) := by
                      rw [← Finset.sum_mul, probMass_eq_sum]
                  _ ≤ c * c ^ (k - (j + 1)) :=
                      mul_le_mul_of_nonneg_right hleak (pow_nonneg hc_nn _)
                  _ = c ^ (k - j) := by
                      have hsub1 : k - (j + 1) + 1 = k - j := by omega
                      rw [← pow_succ', hsub1]
        _ = wt ρ := by rw [← Finset.sum_mul, hsum_a_one, one_mul]
    · have hzero : ∀ a q', wt (.step ρ a q') = 0 := by
        intro a q'
        have : ¬ (History.step ρ a q').stayFrom S N := fun h => hstay h.1
        simp [wt, this]
      simp [wt, hstay, hzero]
  have hV_le_V0 : V m ≤ V 0 := by
    induction m with
    | zero => exact le_rfl
    | succ m ihm => exact (hV_step m).trans ihm
  have hV0_le : V 0 ≤ c ^ k := by
    have hsum1 :
        ∑ ρ ∈ (historyDist_finite_support M d₀ σ (N + 0)).toFinset,
          (M.historyDist d₀ σ (N + 0) ρ).toReal = 1 := by
      have h := probMass_univ (M.historyDist d₀ σ (N + 0))
      rw [probMass_eq_toOuterMeasure, PMF.toOuterMeasure_apply,
        tsum_eq_sum (s := (historyDist_finite_support M d₀ σ (N + 0)).toFinset)] at h
      · rw [ENNReal.toReal_sum] at h
        · simpa using h
        · intro ρ _; simpa using pmf_apply_ne_top _ ρ
      · intro ρ hρ
        rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hρ
        simpa using hρ
    calc V 0
        ≤ ∑ ρ ∈ (historyDist_finite_support M d₀ σ (N + 0)).toFinset,
            (M.historyDist d₀ σ (N + 0) ρ).toReal * c ^ k := by
          refine Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hρlen : ρ.len = N := by
            have hmem := (Set.Finite.mem_toFinset _).mp hρ
            have hpos : 0 < (M.historyDist d₀ σ (N + 0) ρ).toReal :=
              ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmem) (pmf_apply_ne_top _ _)
            rw [M.historyDist_apply_toReal] at hpos
            by_contra hne
            simp [hne] at hpos
          have hcnt0 : ρ.stepCountFrom inc N = 0 :=
            History.stepCountFrom_eq_zero_of_le inc N (by omega)
          simp only [wt, hcnt0, Nat.zero_min, Nat.sub_zero]
          split_ifs
          · exact le_rfl
          · exact pow_nonneg hc_nn k
      _ = c ^ k := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hpm_le_V :
      probMass (M.historyDist d₀ σ (N + m)) {ρ | ρ.stayFrom S N ∧ k ≤ ρ.stepCountFrom inc N} ≤
        V m := by
    rw [probMass_eq_toOuterMeasure, PMF.toOuterMeasure_apply,
      tsum_eq_sum (s := (historyDist_finite_support M d₀ σ (N + m)).toFinset)]
    · rw [ENNReal.toReal_sum]
      · refine Finset.sum_le_sum fun ρ _ => ?_
        by_cases hcond : ρ.stayFrom S N ∧ k ≤ ρ.stepCountFrom inc N
        · simp [Set.indicator, hcond, wt]
        · simp only [Set.indicator, Set.mem_ofPred_eq, hcond, ↓reduceIte, ENNReal.toReal_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (hwt_nn ρ)
      · intro ρ _
        by_cases hcond : ρ.stayFrom S N ∧ k ≤ ρ.stepCountFrom inc N
        · simpa [Set.indicator, hcond] using pmf_apply_ne_top _ ρ
        · simp [Set.indicator, hcond]
    · intro ρ hρ
      rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hρ
      simp [Set.indicator, hρ]
  exact hpm_le_V.trans (hV_le_V0.trans hV0_le)

private theorem pathProb_infStates_eq_non_ec_zero [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) {S : Set Q} (hSne : S.Nonempty)
    (hnotEC : ¬ M.IsEndComponent S) (N : ℕ) :
    M.pathProb d₀ σ {π | infStates π = S ∧ ∀ i ≥ N, (π i).1 ∈ S} = 0 := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  have hfrom_inc : ∀ inc : Q → Q → Bool,
      (∀ q ∈ S, ∀ a : A,
        (∀ q' ∈ (M.delta q a).support, q' ∈ S → inc q q' = false) ∨
          probMass (M.delta q a) S ≤ 1 - M.minPosProb) →
      (∀ π : ℕ → Q × A, infStates π = S → (∀ i ≥ N, (π i).1 ∈ S) →
        ∀ k, ∃ m, k ≤ (History.ofPath π (N + m)).stepCountFrom inc N) →
      M.pathProb d₀ σ {π | infStates π = S ∧ ∀ i ≥ N, (π i).1 ∈ S} = 0 := by
    intro inc hleaky hunb
    apply le_antisymm _ (M.pathProb_nonneg _ _ _)
    have hle_k : ∀ k : ℕ,
        M.pathProb d₀ σ {π | infStates π = S ∧ ∀ i ≥ N, (π i).1 ∈ S} ≤
          (1 - M.minPosProb) ^ k := by
      intro k
      let F : ℕ → Set (ℕ → Q × A) := fun m =>
        {π | (∀ i ≥ N, (π i).1 ∈ S) ∧ k ≤ (History.ofPath π (N + m)).stepCountFrom inc N}
      have hsub : {π | infStates π = S ∧ ∀ i ≥ N, (π i).1 ∈ S} ⊆ ⋃ m : ℕ, F m := by
        intro π ⟨hinf, hstay⟩
        rcases hunb π hinf hstay k with ⟨m, hm⟩
        exact Set.mem_iUnion.mpr ⟨m, hstay, hm⟩
      have hmono : Monotone F := fun m₁ m₂ hle π ⟨hstay, hcnt⟩ =>
        ⟨hstay, hcnt.trans (History.stepCountFrom_ofPath_mono inc N π (Nat.add_le_add_left hle N))⟩
      calc M.pathProb d₀ σ {π | infStates π = S ∧ ∀ i ≥ N, (π i).1 ∈ S}
          ≤ M.pathProb d₀ σ (⋃ m : ℕ, F m) := M.pathProb_mono d₀ σ hsub
        _ = ⨆ m : ℕ, M.pathProb d₀ σ (F m) := M.pathProb_iUnion_monotone d₀ σ hmono
        _ ≤ (1 - M.minPosProb) ^ k := by
            refine ciSup_le fun m => ?_
            have hFm_sub : F m ⊆ {π | History.ofPath π (N + m) ∈
                {ρ | ρ.stayFrom S N ∧ k ≤ ρ.stepCountFrom inc N}} := by
              intro π ⟨hstay, hcnt⟩
              refine ⟨?_, hcnt⟩
              rw [History.ofPath_stayFrom_iff]
              exact fun j hj _ => hstay j hj
            calc M.pathProb d₀ σ (F m)
                ≤ M.pathProb d₀ σ {π | History.ofPath π (N + m) ∈
                    {ρ | ρ.stayFrom S N ∧ k ≤ ρ.stepCountFrom inc N}} :=
                  M.pathProb_mono d₀ σ hFm_sub
              _ = probMass (M.historyDist d₀ σ (N + m))
                    {ρ | ρ.stayFrom S N ∧ k ≤ ρ.stepCountFrom inc N} :=
                  M.pathProb_ofPath_mem d₀ σ (N + m) _
              _ ≤ (1 - M.minPosProb) ^ k :=
                  probMass_stayFrom_stepCount_le M d₀ σ S inc N hleaky k m
    have hnn : 0 ≤ 1 - M.minPosProb := by linarith [M.minPosProb_le_one]
    have hlt1 : 1 - M.minPosProb < 1 := by linarith [M.minPosProb_pos]
    exact ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1)
      (Eventually.of_forall hle_k)
  by_cases hclosed : M.IsClosed S
  · have hnotsc : ¬ ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (M.ecEdge S) u v := fun hsc =>
      hnotEC (M.isEndComponent_iff.mpr ⟨hSne, hclosed, hsc⟩)
    push Not at hnotsc
    rcases hnotsc with ⟨u, huS, v, hvS, hnotreach⟩
    let R : Set Q := {w | w ∈ S ∧ Relation.ReflTransGen (M.ecEdge S) u w}
    have huR : u ∈ R := ⟨huS, Relation.ReflTransGen.refl⟩
    have hvNotR : v ∉ R := fun h => hnotreach h.2
    let inc : Q → Q → Bool := fun q q' => decide (q ∈ R ∧ q' ∈ S \ R)
    refine hfrom_inc inc (fun q hqS a => ?_) (fun π hinf hstay k => ?_)
    · by_cases hqR : q ∈ R
      · by_cases hastay : a ∈ M.stayActions S q
        · left
          intro q' hq'supp hq'S
          have hedge : M.ecEdge S q q' := M.ecEdge_iff.mpr ⟨hqS, hq'S, a, hastay, hq'supp⟩
          have hq'R : q' ∈ R := ⟨hq'S, Relation.ReflTransGen.tail hqR.2 hedge⟩
          simp [inc, hq'R]
        · right
          rw [MDP.mem_stayActions_iff, Set.not_subset] at hastay
          rcases hastay with ⟨q'', hq''supp, hq''notS⟩
          have hcompl : M.minPosProb ≤ probMass (M.delta q a) Sᶜ := by
            calc M.minPosProb ≤ (M.delta q a q'').toReal :=
                  M.minPosProb_le_of_mem_support hq''supp
              _ = probMass (M.delta q a) {q''} := (probMass_singleton _ _).symm
              _ ≤ probMass (M.delta q a) Sᶜ :=
                  probMass_mono _ (Set.singleton_subset_iff.mpr hq''notS)
          linarith [probMass_add_compl (M.delta q a) S]
      · left
        intro q' _ _
        simp [inc, hqR]
    · have hex_step : ∀ M₀ ≥ N, ∃ t ≥ M₀, inc (π t).1 (π (t + 1)).1 = true := by
        intro M₀ hM₀
        have hu_inf : u ∈ infStates π := hinf ▸ huS
        have hv_inf : v ∈ infStates π := hinf ▸ hvS
        rcases hu_inf M₀ with ⟨t₁, ht₁M₀, hπt₁⟩
        rcases hv_inf (t₁ + 1) with ⟨t₂, ht₂, hπt₂⟩
        have hbad : ∃ d, (π (t₁ + d)).1 ∉ R :=
          ⟨t₂ - t₁, by rw [Nat.add_sub_cancel' (by omega), hπt₂]; exact hvNotR⟩
        set d := Nat.find hbad
        have hd_pos : 0 < d := by
          by_contra h0
          have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
          have hspec : (π (t₁ + d)).1 ∉ R := Nat.find_spec hbad
          rw [hd0, Nat.add_zero, hπt₁] at hspec
          exact hspec huR
        have hprev : (π (t₁ + (d - 1))).1 ∈ R := by
          by_contra hnot
          exact Nat.find_min hbad (Nat.sub_lt hd_pos zero_lt_one) hnot
        have hnext_notR : (π (t₁ + (d - 1) + 1)).1 ∉ R := by
          rw [Nat.add_assoc, Nat.sub_add_cancel hd_pos]
          exact Nat.find_spec hbad
        have hnextS : (π (t₁ + (d - 1) + 1)).1 ∈ S := hstay _ (by omega)
        refine ⟨t₁ + (d - 1), by omega, ?_⟩
        simp [inc, hprev, hnextS, hnext_notR]
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        rcases ih with ⟨m, hm⟩
        rcases hex_step (N + m) (Nat.le_add_right N m) with ⟨t, ht, hinc⟩
        have hle1 : (History.ofPath π (N + m)).stepCountFrom inc N ≤
            (History.ofPath π t).stepCountFrom inc N :=
          History.stepCountFrom_ofPath_mono inc N π ht
        have hstep1 := History.stepCountFrom_ofPath_succ_of_inc inc N π (by omega) hinc
        refine ⟨t + 1 - N, ?_⟩
        rw [Nat.add_sub_cancel' (by omega), ← hstep1]
        omega
  · rw [MDP.isClosed_iff] at hclosed
    push Not at hclosed
    rcases hclosed with ⟨qstar, hqstarS, hnoact⟩
    let inc : Q → Q → Bool := fun q _ => decide (q = qstar)
    refine hfrom_inc inc (fun q _ a => ?_) (fun π hinf _ k => ?_)
    · by_cases hq : q = qstar
      · right
        subst hq
        have hnotstay : a ∉ M.stayActions S q := by
          rw [hnoact]; exact Set.notMem_empty a
        rw [MDP.mem_stayActions_iff, Set.not_subset] at hnotstay
        rcases hnotstay with ⟨q'', hq''supp, hq''notS⟩
        have hcompl : M.minPosProb ≤ probMass (M.delta q a) Sᶜ := by
          calc M.minPosProb ≤ (M.delta q a q'').toReal :=
                M.minPosProb_le_of_mem_support hq''supp
            _ = probMass (M.delta q a) {q''} := (probMass_singleton _ _).symm
            _ ≤ probMass (M.delta q a) Sᶜ :=
                probMass_mono _ (Set.singleton_subset_iff.mpr hq''notS)
        linarith [probMass_add_compl (M.delta q a) S]
      · left
        intro _ _ _
        simp [inc, hq]
    · induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        rcases ih with ⟨m, hm⟩
        have hq_inf : qstar ∈ infStates π := hinf ▸ hqstarS
        rcases hq_inf (N + m) with ⟨t, ht, hπt⟩
        have hle1 : (History.ofPath π (N + m)).stepCountFrom inc N ≤
            (History.ofPath π t).stepCountFrom inc N :=
          History.stepCountFrom_ofPath_mono inc N π ht
        have hinc : inc (π t).1 (π (t + 1)).1 = true := by simp [inc, hπt]
        have hstep1 := History.stepCountFrom_ofPath_succ_of_inc inc N π (by omega) hinc
        refine ⟨t + 1 - N, ?_⟩
        rw [Nat.add_sub_cancel' (by omega), ← hstep1]
        omega

private theorem eventually_mem_infStates [Finite Q] (π : ℕ → Q × A) :
    ∃ N : ℕ, ∀ i ≥ N, (π i).1 ∈ infStates π := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hfin : ∀ q : Q, q ∉ infStates π → ∃ N : ℕ, ∀ i ≥ N, (π i).1 ≠ q := by
    intro q hq
    simp only [mem_infStates_iff, not_forall, not_exists, not_and] at hq
    exact hq
  let g : Q → ℕ := fun q => if hq : q ∉ infStates π then Classical.choose (hfin q hq) else 0
  refine ⟨Finset.univ.sup g, fun i hi => ?_⟩
  by_contra hnotmem
  have hge : Classical.choose (hfin (π i).1 hnotmem) ≤ i := by
    have hg : g (π i).1 = Classical.choose (hfin (π i).1 hnotmem) := by simp [g, hnotmem]
    rw [← hg]
    exact (Finset.le_sup (Finset.mem_univ (π i).1)).trans hi
  exact Classical.choose_spec (hfin (π i).1 hnotmem) i hge rfl

/-- Under every strategy `σ` in a finite MDP, the set `Inf(π)` of states visited infinitely often
is an end-component with probability `1`. -/
theorem MDP.pathProb_isEndComponent_infStates [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    M.pathProb d₀ σ {π | M.IsEndComponent (infStates π)} = 1 := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  have hmeas_ec : @MeasurableSet _ (pathMeasurableSpace Q A)
      {π | M.IsEndComponent (infStates π)} := by
    let _ : MeasurableSpace (ℕ → Q × A) := pathMeasurableSpace Q A
    have heq : {π : ℕ → Q × A | M.IsEndComponent (infStates π)} =
        ⋃ (S : Set Q) (_ : M.IsEndComponent S), {π | infStates π = S} := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨infStates π, h, rfl⟩, fun ⟨S, hS, heq⟩ => heq ▸ hS⟩
    rw [heq]
    refine MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => ?_
    exact measurableSet_infStatesEq S
  have hcompl_zero : M.pathProb d₀ σ {π | M.IsEndComponent (infStates π)}ᶜ = 0 := by
    apply le_antisymm _ (M.pathProb_nonneg _ _ _)
    have hsub : {π : ℕ → Q × A | M.IsEndComponent (infStates π)}ᶜ ⊆
        ⋃ (p : {S : Set Q // S.Nonempty ∧ ¬ M.IsEndComponent S} × ℕ),
          {π | infStates π = p.1.1 ∧ ∀ i ≥ p.2, (π i).1 ∈ p.1.1} := by
      intro π hnot
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hnot
      obtain ⟨N, hN⟩ := eventually_mem_infStates π
      have hne : (infStates π).Nonempty := ⟨(π N).1, hN N le_rfl⟩
      exact Set.mem_iUnion.mpr ⟨(⟨infStates π, hne, hnot⟩, N), rfl, hN⟩
    have hzero_union :
        M.pathProb d₀ σ
          (⋃ (p : {S : Set Q // S.Nonempty ∧ ¬ M.IsEndComponent S} × ℕ),
            {π | infStates π = p.1.1 ∧ ∀ i ≥ p.2, (π i).1 ∈ p.1.1}) = 0 :=
      M.pathProb_iUnion_eq_zero d₀ σ _ fun ⟨⟨S, hSne, hnotEC⟩, N⟩ =>
        pathProb_infStates_eq_non_ec_zero M d₀ σ hSne hnotEC N
    calc M.pathProb d₀ σ {π | M.IsEndComponent (infStates π)}ᶜ
        ≤ M.pathProb d₀ σ _ := M.pathProb_mono d₀ σ hsub
      _ = 0 := hzero_union
  have hcompl := M.pathProb_compl d₀ σ hmeas_ec
  linarith

/-- Under every strategy `σ` in a finite MDP `M`, `M_i^σ(ℰ) → 1` as `i → ∞`. -/
theorem MDP.tendsto_endComponentUnion_one [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    Tendsto (fun i : ℕ => probMass (M.dist d₀ σ i) M.endComponentUnion) atTop (nhds 1) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let E : ℕ → Set (ℕ → Q × A) := fun N => {π | ∀ i ≥ N, (π i).1 ∈ M.endComponentUnion}
  have hsub : {π : ℕ → Q × A | M.IsEndComponent (infStates π)} ⊆ ⋃ N : ℕ, E N := by
    intro π hEC
    obtain ⟨N, hN⟩ := eventually_mem_infStates π
    exact Set.mem_iUnion.mpr ⟨N, fun i hi =>
      M.mem_endComponentUnion_iff.mpr ⟨infStates π, hEC, hN i hi⟩⟩
  have hmono : Monotone E := fun N₁ N₂ hle π h i hi => h i (hle.trans hi)
  have hsup1 : ⨆ N : ℕ, M.pathProb d₀ σ (E N) = 1 := by
    apply le_antisymm
    · exact ciSup_le fun N => M.pathProb_le_one d₀ σ (E N)
    · rw [← M.pathProb_iUnion_monotone d₀ σ hmono]
      calc (1 : ℝ) = M.pathProb d₀ σ {π | M.IsEndComponent (infStates π)} :=
            (M.pathProb_isEndComponent_infStates d₀ σ).symm
        _ ≤ M.pathProb d₀ σ (⋃ N : ℕ, E N) := M.pathProb_mono d₀ σ hsub
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : 1 - ε < ⨆ N : ℕ, M.pathProb d₀ σ (E N) := by linarith
  rcases exists_lt_of_lt_ciSup hlt with ⟨N, hN⟩
  refine ⟨N, fun i hi => ?_⟩
  have hle : M.pathProb d₀ σ (E N) ≤ probMass (M.dist d₀ σ i) M.endComponentUnion := by
    rw [← M.pathProb_atStepEvent]
    exact M.pathProb_mono d₀ σ fun π h => mem_atStepEvent_iff.mpr (h i hi)
  have hle1 : probMass (M.dist d₀ σ i) M.endComponentUnion ≤ 1 := probMass_le_one _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lemma 2 (`lem:ec`)**: For every strategy `σ` in a finite MDP `M`,
`liminf_{i → ∞} M_i^σ(ℰ) = 1`. -/
theorem MDP.liminf_endComponentUnion_eq_one [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    liminf (fun i : ℕ => probMass (M.dist d₀ σ i) M.endComponentUnion) atTop = 1 :=
  (M.tendsto_endComponentUnion_one d₀ σ).liminf_eq

end Lemma2EndComponents

end Papers.arxiv_2204_12814
