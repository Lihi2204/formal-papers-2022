module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valerie King, Alex Thomo, Quinton Yong,
   "Computing (1+epsilon)-Approximate Degeneracy in Sublinear Time", arXiv:2211.04627,
   https://arxiv.org/abs/2211.04627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04627.QueueImplementation

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (`ApproximateDegeneracy`): Correctness and `O(n log n)` Running Time (Sections 4–5)

This module formalizes the complete multi-iteration Algorithm 1 (`ApproximateDegeneracy`,
`main.tex:182-215`) in the incident-list model and establishes its correctness and `O(n log n)`
running-time guarantees:
- Lemmas `lem:probbounds` and `lem:preconditionsproof` (`main.tex:284-329`): every executed
  while-loop iteration satisfies Conditions (1)–(2) with probability at least `1 - 2 / n^c`.
- Lemma `lem:delta` (`main.tex:333-339`): when Line 31 returns `l` with surviving set `H`,
  `∀ v, c(v) < l * (1 + ε₁)^2`, `∀ v ∈ H, c(v) ≥ l / (1 + (3/2) * ε₁)`, and
  `δ / (1 + ε₁)^2 < l ≤ δ * (1 + (3/2) * ε₁)`.
- Lemma `lem:correctness` (`main.tex:343-346`): Algorithm 1 outputs a `(1 + ε)`-approximation to
  the degeneracy `δ` with probability at least `1 - 2 / n^c`.
- Running Time Lemma (`main.tex:389-391`): Algorithm 1 runs in `O(n log n)` total work with
  probability at least `1 - 2 / n^c`.

Lemma `lem:totalsamples` (`main.tex:398-414`), the disjoint-cliques speedup example
(`main.tex:416`), and the Line 32 fallback counterexample live in `TotalSamplesSpeedup.lean`.

## Main definitions

- `Papers.arxiv_2211_04627.incidencePinnedCoreNumber`,
  `Papers.arxiv_2211_04627.incidenceCoreNumber`,
  `Papers.arxiv_2211_04627.incidenceDegeneracy`: exact peeling computed directly from an
  `IncidenceListGraph`.
- `Papers.arxiv_2211_04627.DegeneracyRun`, `Papers.arxiv_2211_04627.approxDegeneracyPMF`:
  multi-iteration Algorithm 1 as a discrete probability distribution over execution traces.
- `Papers.arxiv_2211_04627.lpLogConst`, `Papers.arxiv_2211_04627.alg1RuntimeConst`:
  explicit running-time constants.

## Main results

- `Papers.arxiv_2211_04627.prob_approxDegeneracyPMF_good`: Lemmas `lem:probbounds` and
  `lem:preconditionsproof`.
- `Papers.arxiv_2211_04627.approxDegeneracy_lemma_delta`: Lemma `lem:delta`.
- `Papers.arxiv_2211_04627.approxDegeneracyPMF_correct`: Lemma `lem:correctness`.
- `Papers.arxiv_2211_04627.approxDegeneracyPMF_correct_and_nlogn`: joint correctness and
  `O(n log n)` total running time (`main.tex:389-391`).
-/

public section

namespace Papers.arxiv_2211_04627

open Finset SimpleGraph Cslib.Probability.PMF

section IncidencePeeling

/-- One `P`-pinned `k`-core peeling step computed directly from incidence-list queries on `A`. -/
def incidenceKCoreStep {n : ℕ} (A : IncidenceListGraph n) (P : Finset (Fin n)) (k : ℕ)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  (S ∩ P) ∪ (S.filter fun v ↦
    k ≤ #(Finset.univ.filter fun j : Fin (A.degQuery v) ↦ A.neighborQuery v j ∈ S))

/-- `P`-pinned `k`-core computed directly from `A`. -/
def incidencePinnedKCoreVerts {n : ℕ} (A : IncidenceListGraph n) (P : Finset (Fin n)) (k : ℕ) :
    Finset (Fin n) :=
  (incidenceKCoreStep A P k)^[n] Finset.univ

private theorem incidencePinnedCoreLevels_nonempty {n : ℕ} (A : IncidenceListGraph n)
    (P : Finset (Fin n)) (v : Fin n) :
    ((Finset.range (n + 1)).filter fun k ↦ v ∈ incidencePinnedKCoreVerts A P k).Nonempty := by
  refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩⟩
  have hzero : ∀ t, (incidenceKCoreStep A P 0)^[t] Finset.univ = Finset.univ := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, incidenceKCoreStep]
      ext x
      simp
  rw [incidencePinnedKCoreVerts, hzero]
  exact Finset.mem_univ v

/-- `P`-pinned core number of `v` computed directly from incidence-list queries on `A`. -/
def incidencePinnedCoreNumber {n : ℕ} (A : IncidenceListGraph n) (P : Finset (Fin n))
    (v : Fin n) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦ v ∈ incidencePinnedKCoreVerts A P k).max'
    (incidencePinnedCoreLevels_nonempty A P v)

/-- Exact core number of `v` computed directly from incidence-list queries on `A`. -/
def incidenceCoreNumber {n : ℕ} (A : IncidenceListGraph n) (v : Fin n) : ℕ :=
  incidencePinnedCoreNumber A ∅ v

/-- Exact graph degeneracy computed directly from incidence-list queries on `A` (Line 32 of
Algorithm 1). -/
def incidenceDegeneracy {n : ℕ} (A : IncidenceListGraph n) : ℕ :=
  Finset.univ.sup (incidenceCoreNumber A)

/-- When `A` represents `G`, `incidenceKCoreStep` agrees with `pinnedKCoreStep`. -/
theorem incidenceKCoreStep_eq_pinnedKCoreStep {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    (P : Finset (Fin n)) (k : ℕ) (S : Finset (Fin n)) :
    incidenceKCoreStep A P k S = pinnedKCoreStep G P k S := by
  ext v
  simp only [incidenceKCoreStep, mem_pinnedKCoreStep_iff, Finset.mem_union, Finset.mem_inter,
    Finset.mem_filter, card_filter_neighborQuery_mem hA S v]
  tauto

/-- When `A` represents `G`, `incidencePinnedKCoreVerts` agrees with `pinnedKCoreVerts`. -/
theorem incidencePinnedKCoreVerts_eq {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    (P : Finset (Fin n)) (k : ℕ) :
    incidencePinnedKCoreVerts A P k = pinnedKCoreVerts G P k := by
  have hfun : incidenceKCoreStep A P k = pinnedKCoreStep G P k :=
    funext (incidenceKCoreStep_eq_pinnedKCoreStep hA P k)
  rw [incidencePinnedKCoreVerts, hfun, pinnedKCoreVerts_eq_iterate, Fintype.card_fin]

/-- When `A` represents `G`, `incidencePinnedCoreNumber` agrees with `pinnedCoreNumber`. -/
theorem incidencePinnedCoreNumber_eq {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    (P : Finset (Fin n)) (v : Fin n) :
    incidencePinnedCoreNumber A P v = pinnedCoreNumber G P v := by
  refine le_antisymm ?_ ?_
  · have hmem : v ∈ incidencePinnedKCoreVerts A P (incidencePinnedCoreNumber A P v) :=
      (Finset.mem_filter.mp (Finset.max'_mem _ (incidencePinnedCoreLevels_nonempty A P v))).2
    have hlt : incidencePinnedCoreNumber A P v < n + 1 := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.max'_mem _ (incidencePinnedCoreLevels_nonempty A P v))).1
    rw [incidencePinnedKCoreVerts_eq hA] at hmem
    exact (le_pinnedCoreNumber_iff G P (by rw [Fintype.card_fin]; omega)).mpr hmem
  · have hle : pinnedCoreNumber G P v ≤ n := by
      simpa only [Fintype.card_fin] using pinnedCoreNumber_le_card G P v
    have hmem : v ∈ pinnedKCoreVerts G P (pinnedCoreNumber G P v) :=
      (le_pinnedCoreNumber_iff G P (by rw [Fintype.card_fin]; exact hle)).mp le_rfl
    rw [← incidencePinnedKCoreVerts_eq hA] at hmem
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩)

/-- When `A` represents `G`, `incidenceCoreNumber` agrees with `coreNumber`. -/
theorem incidenceCoreNumber_eq {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G) (v : Fin n) :
    incidenceCoreNumber A v = coreNumber G v := by
  rw [incidenceCoreNumber, incidencePinnedCoreNumber_eq hA ∅ v, pinnedCoreNumber_empty]

/-- When `A` represents `G`, `incidenceDegeneracy` agrees with `G.degeneracy`. -/
theorem incidenceDegeneracy_eq {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) :
    incidenceDegeneracy A = G.degeneracy := by
  classical
  rw [incidenceDegeneracy, degeneracy_eq_sup_coreNumber]
  exact Finset.sup_congr rfl fun v _ ↦ incidenceCoreNumber_eq hA v

end IncidencePeeling

section Algorithm1Definition

/-- Execution output and trajectory trace of Algorithm 1 (`ApproximateDegeneracy`,
`main.tex:182-215`). -/
structure DegeneracyRun (n : ℕ) where
  /-- Degeneracy estimate returned by Algorithm 1 (either `l` at Line 31 or exact `δ` at
  Line 32). -/
  estimate : ℝ
  /-- Total work: initial `n` degree queries + queue work across executed while-loop iterations +
  Line 32 exact peeling work (`n + ∑ v, deg(v)`) if reached. -/
  totalWork : ℕ
  /-- Sampling and queue-peeling work strictly in Lines 1–31 (initial `n` degree queries plus
  while-loop queue work, excluding Line 32 exact peeling). -/
  samplingWork : ℕ
  /-- `some i` if Line 31 returned `thresholdAt n ε i`; `none` if Line 32 exact peeling ran. -/
  returnedIter : Option ℕ
  /-- Surviving vertex set `H` at Line 26 of the returning iteration (`∅` if Line 32 ran). -/
  survivingH : Finset (Fin n)
  /-- Executed `(iteration index, synchronized peeling trajectory)` pairs from the while-loop. -/
  iterPeelSeqs : List (ℕ × (ℕ → Finset (Fin n)))

/-- Recursive while-loop kernel of Algorithm 1 starting at iteration `i` with `rem` iterations
remaining (`i + rem = maxIters n ε c`). -/
noncomputable def approxDegeneracyLoop {n : ℕ} (A : IncidenceListGraph n) (ε c : ℝ)
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    (i rem : ℕ) → i + rem = maxIters n ε c → ℕ →
      List (ℕ × (ℕ → Finset (Fin n))) → PMF (DegeneracyRun n)
  | _, 0, _, workAcc, seqsAcc =>
    PMF.pure
      { estimate := (incidenceDegeneracy A : ℝ)
        totalWork := workAcc + (n + ∑ v : Fin n, A.degQuery v)
        samplingWork := workAcc
        returnedIter := none
        survivingH := ∅
        iterPeelSeqs := seqsAcc }
  | i, rem + 1, hsum, workAcc, seqsAcc =>
    let hl : 0 < thresholdAt n ε i := thresholdAt_pos (by omega) hε0 i
    (iterSamplePMF A (thresholdAt n ε i) ∅ (probAt n ε c i) hl).bind fun samples ↦
      let st := runQueueIter A (thresholdAt n ε i) ∅ (probAt n ε c i) samples
      let work' := workAcc + st.work
      let seqs' :=
        (i, sampledPeelSeq A (thresholdAt n ε i) ∅ (probAt n ε c i) samples) :: seqsAcc
      if st.H.Nonempty then
        PMF.pure
          { estimate := thresholdAt n ε i
            totalWork := work'
            samplingWork := work'
            returnedIter := some i
            survivingH := st.H
            iterPeelSeqs := seqs' }
      else
        approxDegeneracyLoop A ε c hn hε0 hε1 hc (i + 1) rem (by omega) work' seqs'

/-- **Algorithm 1 (`ApproximateDegeneracy`, `main.tex:182-215`)**: starts with `n` initial degree
queries and runs up to `maxIters n ε c` while-loop iterations using `runQueueIter`, returning the
first threshold with nonempty `H` or falling back to exact peeling at Line 32. -/
noncomputable def approxDegeneracyPMF {n : ℕ} (A : IncidenceListGraph n) (ε c : ℝ)
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) : PMF (DegeneracyRun n) :=
  approxDegeneracyLoop A ε c hn hε0 hε1 hc 0 (maxIters n ε c) (Nat.zero_add _) n []

/-- Good event for an execution of Algorithm 1: every executed while-loop iteration `i` satisfies
Conditions (1)–(2) of Lemma `lem:preconditionsproof` (`main.tex:318-326`). -/
def DegeneracyRun.Good {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ε : ℝ)
    (r : DegeneracyRun n) : Prop :=
  ∀ entry ∈ r.iterPeelSeqs,
    SatisfiesPeelingConditions G ∅
      (thresholdAt n ε entry.1 * (1 + eps1 ε))
      (thresholdAt n ε entry.1 / (1 + (3 / 2 : ℝ) * eps1 ε)) entry.2

/-- Extracting the Conditions (1)–(2) guarantee for a recorded iteration from
`DegeneracyRun.Good`. -/
theorem DegeneracyRun.Good.of_mem {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {ε : ℝ}
    {r : DegeneracyRun n} (hgood : r.Good G ε) {i : ℕ} {seq : ℕ → Finset (Fin n)}
    (hmem : (i, seq) ∈ r.iterPeelSeqs) :
    SatisfiesPeelingConditions G ∅
      (thresholdAt n ε i * (1 + eps1 ε))
      (thresholdAt n ε i / (1 + (3 / 2 : ℝ) * eps1 ε)) seq :=
  hgood (i, seq) hmem

/-- Structural invariant satisfied deterministically by every trace in the support of
`approxDegeneracyPMF`. -/
structure DegeneracyRun.Valid {n : ℕ} (A : IncidenceListGraph n) (ε c : ℝ)
    (r : DegeneracyRun n) : Prop where
  /-- Consistency of `returnedIter`, `estimate`, `survivingH`, `totalWork`, `samplingWork`, and
  recorded iteration trajectories. -/
  hcase :
    (∃ i < maxIters n ε c,
      r.returnedIter = some i ∧
      r.estimate = thresholdAt n ε i ∧
      r.survivingH.Nonempty ∧
      r.totalWork = r.samplingWork ∧
      r.samplingWork ≤ n + ∑ k ∈ Finset.range (i + 1),
        (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
          #(activeVerts A (thresholdAt n ε k) ∅)) ∧
      (∃ seq, (i, seq) ∈ r.iterPeelSeqs ∧ seq n = r.survivingH) ∧
      (∀ k < i, ∃ seq, (k, seq) ∈ r.iterPeelSeqs ∧ seq n = ∅)) ∨
    (r.returnedIter = none ∧
      r.estimate = (incidenceDegeneracy A : ℝ) ∧
      r.survivingH = ∅ ∧
      r.totalWork = r.samplingWork + (n + ∑ v : Fin n, A.degQuery v) ∧
      r.samplingWork ≤ n + ∑ k ∈ Finset.range (maxIters n ε c),
        (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
          #(activeVerts A (thresholdAt n ε k) ∅)) ∧
      (∀ k < maxIters n ε c, ∃ seq, (k, seq) ∈ r.iterPeelSeqs ∧ seq n = ∅))

private lemma approxDegeneracyLoop_valid {n : ℕ} {A : IncidenceListGraph n} {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    ∀ (rem i : ℕ) (hsum : i + rem = maxIters n ε c) (workAcc : ℕ)
      (seqsAcc : List (ℕ × (ℕ → Finset (Fin n)))),
      workAcc ≤ n + ∑ k ∈ Finset.range i,
        (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
          #(activeVerts A (thresholdAt n ε k) ∅)) →
      (∀ k < i, ∃ seq, (k, seq) ∈ seqsAcc ∧ seq n = ∅) →
      ∀ r ∈ (approxDegeneracyLoop A ε c hn hε0 hε1 hc i rem hsum workAcc seqsAcc).support,
        r.Valid A ε c
  | 0, i, hsum, workAcc, seqsAcc, hwork, hprev, r, hr => by
    rw [approxDegeneracyLoop, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    have hi : i = maxIters n ε c := by omega
    subst hi
    exact ⟨Or.inr ⟨rfl, rfl, rfl, rfl, hwork, hprev⟩⟩
  | rem + 1, i, hsum, workAcc, seqsAcc, hwork, hprev, r, hr => by
    rw [approxDegeneracyLoop, PMF.mem_support_bind_iff] at hr
    obtain ⟨samples, _, hr'⟩ := hr
    have hl : 0 < thresholdAt n ε i := thresholdAt_pos (by omega) hε0 i
    set st := runQueueIter A (thresholdAt n ε i) ∅ (probAt n ε c i) samples
    set seq := sampledPeelSeq A (thresholdAt n ε i) ∅ (probAt n ε c i) samples
    have hst_H : st.H = seq n :=
      (runQueueIter_H_eq_sampledPeelFinal hl samples).trans
        (sampledPeelFinal_eq_seq_card A (thresholdAt n ε i) ∅ (probAt n ε c i) samples)
    have hst_work : st.work ≤ 2 * iterSampleTotal A (thresholdAt n ε i) ∅ (probAt n ε c i) +
        #(activeVerts A (thresholdAt n ε i) ∅) := runQueueIter_work_le hl samples
    have hwork' : workAcc + st.work ≤ n + ∑ k ∈ Finset.range (i + 1),
        (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
          #(activeVerts A (thresholdAt n ε k) ∅)) := by
      rw [Finset.sum_range_succ]
      omega
    by_cases hne : st.H.Nonempty
    · simp only [hne, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr'
      subst hr'
      refine ⟨Or.inl ⟨i, by omega, rfl, rfl, hne, rfl, hwork',
        ⟨seq, List.mem_cons_self, hst_H.symm⟩, fun k hk ↦ ?_⟩⟩
      obtain ⟨s, hs_mem, hs_empty⟩ := hprev k hk
      exact ⟨s, List.mem_cons_of_mem _ hs_mem, hs_empty⟩
    · simp only [hne, ↓reduceIte] at hr'
      have hH_empty : st.H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hprev' : ∀ k < i + 1, ∃ s, (k, s) ∈ (i, seq) :: seqsAcc ∧ s n = ∅ := by
        intro k hk
        by_cases hki : k = i
        · subst hki
          exact ⟨seq, List.mem_cons_self, hst_H.symm.trans hH_empty⟩
        · obtain ⟨s, hs_mem, hs_empty⟩ := hprev k (by omega)
          exact ⟨s, List.mem_cons_of_mem _ hs_mem, hs_empty⟩
      exact approxDegeneracyLoop_valid hn hε0 hε1 hc rem (i + 1) (by omega)
        (workAcc + st.work) ((i, seq) :: seqsAcc) hwork' hprev' r hr'

/-- Every trace in the support of `approxDegeneracyPMF` satisfies `DegeneracyRun.Valid`. -/
theorem approxDegeneracyPMF_support_valid {n : ℕ} {A : IncidenceListGraph n} {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) {r : DegeneracyRun n}
    (hr : r ∈ (approxDegeneracyPMF A ε c hn hε0 hε1 hc).support) :
    r.Valid A ε c :=
  approxDegeneracyLoop_valid hn hε0 hε1 hc (maxIters n ε c) 0 (Nat.zero_add _) n []
    (by simp) (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) r hr

end Algorithm1Definition

section ProbabilisticCorrectness

private lemma prob_approxDegeneracyLoop_not_good {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    ∀ (rem i : ℕ) (hsum : i + rem = maxIters n ε c) (workAcc : ℕ)
      (seqsAcc : List (ℕ × (ℕ → Finset (Fin n)))),
      (∀ entry ∈ seqsAcc,
        SatisfiesPeelingConditions G ∅
          (thresholdAt n ε entry.1 * (1 + eps1 ε))
          (thresholdAt n ε entry.1 / (1 + (3 / 2 : ℝ) * eps1 ε)) entry.2) →
      ((approxDegeneracyLoop A ε c hn hε0 hε1 hc i rem hsum workAcc seqsAcc).toOuterMeasure
          {r | ¬ r.Good G ε}).toReal ≤
        (rem : ℝ) * (2 * (n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε)))
  | 0, i, hsum, workAcc, seqsAcc, hacc => by
    rw [approxDegeneracyLoop, PMF.toOuterMeasure_pure_apply]
    let r0 : DegeneracyRun n :=
      { estimate := (incidenceDegeneracy A : ℝ)
        totalWork := workAcc + (n + ∑ v : Fin n, A.degQuery v)
        samplingWork := workAcc
        returnedIter := none
        survivingH := ∅
        iterPeelSeqs := seqsAcc }
    have hgood : r0.Good G ε := hacc
    change (({r : DegeneracyRun n | ¬ r.Good G ε}.indicator (1 : DegeneracyRun n → ENNReal)
      r0)).toReal ≤ _
    simp [hgood]
  | rem + 1, i, hsum, workAcc, seqsAcc, hacc => by
    rw [approxDegeneracyLoop]
    set hl : 0 < thresholdAt n ε i := thresholdAt_pos (by omega) hε0 i
    set err : ℝ := 2 * (n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε))
    have herr_nn : 0 ≤ err := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlogb : 0 < logbBase n ε := lt_trans zero_lt_one (one_lt_logbBase hn hε0 hε1)
      dsimp only [err]
      positivity
    let pre : Set (IterSamples A (thresholdAt n ε i) ∅ (probAt n ε c i)) :=
      {s | SatisfiesPeelingConditions G ∅
        (thresholdAt n ε i * (1 + eps1 ε))
        (thresholdAt n ε i / (1 + (3 / 2 : ℝ) * eps1 ε))
        (sampledPeelSeq A (thresholdAt n ε i) ∅ (probAt n ε c i) s)}
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (iterSamplePMF A (thresholdAt n ε i) ∅ (probAt n ε c i) hl)
      (fun samples ↦
        let st := runQueueIter A (thresholdAt n ε i) ∅ (probAt n ε c i) samples
        let work' := workAcc + st.work
        let seqs' :=
          (i, sampledPeelSeq A (thresholdAt n ε i) ∅ (probAt n ε c i) samples) :: seqsAcc
        if st.H.Nonempty then
          PMF.pure
            { estimate := thresholdAt n ε i
              totalWork := work'
              samplingWork := work'
              returnedIter := some i
              survivingH := st.H
              iterPeelSeqs := seqs' }
        else
          approxDegeneracyLoop A ε c hn hε0 hε1 hc (i + 1) rem (by omega) work' seqs')
      pre {r | ¬ r.Good G ε} (mul_nonneg (Nat.cast_nonneg rem) herr_nn)
      (fun samples _ hpre ↦ by
        have hacc' : ∀ entry ∈
            (i, sampledPeelSeq A (thresholdAt n ε i) ∅ (probAt n ε c i) samples) :: seqsAcc,
            SatisfiesPeelingConditions G ∅
              (thresholdAt n ε entry.1 * (1 + eps1 ε))
              (thresholdAt n ε entry.1 / (1 + (3 / 2 : ℝ) * eps1 ε)) entry.2 := by
          intro entry hentry
          rcases List.mem_cons.mp hentry with rfl | hmem
          · exact hpre
          · exact hacc entry hmem
        dsimp only
        split_ifs
        · rw [PMF.toOuterMeasure_pure_apply]
          let r1 : DegeneracyRun n :=
            { estimate := thresholdAt n ε i
              totalWork := workAcc +
                (runQueueIter A (thresholdAt n ε i) ∅ (probAt n ε c i) samples).work
              samplingWork := workAcc +
                (runQueueIter A (thresholdAt n ε i) ∅ (probAt n ε c i) samples).work
              returnedIter := some i
              survivingH := (runQueueIter A (thresholdAt n ε i) ∅ (probAt n ε c i) samples).H
              iterPeelSeqs := (i, sampledPeelSeq A (thresholdAt n ε i) ∅ (probAt n ε c i)
                samples) :: seqsAcc }
          have hgood : r1.Good G ε := hacc'
          change (({r : DegeneracyRun n | ¬ r.Good G ε}.indicator (1 : DegeneracyRun n → ENNReal)
            r1)).toReal ≤ _
          simp only [Set.mem_ofPred_eq, hgood, not_true_eq_false, Set.indicator_of_notMem,
            not_false_eq_true, ENNReal.toReal_zero]
          exact mul_nonneg (Nat.cast_nonneg rem) herr_nn
        · exact prob_approxDegeneracyLoop_not_good hA hn hε0 hε1 hc rem (i + 1) (by omega)
            _ _ hacc')
    have hstep_err :
        ((iterSamplePMF A (thresholdAt n ε i) ∅ (probAt n ε c i) hl).toOuterMeasure preᶜ).toReal ≤
          err := by
      have hp_nn : 0 ≤ probAt n ε c i := (probAt_pos hn hε0 hε1 hc i).le
      have h1 := prob_not_satisfiesPeelingConditions_le (P := ∅) hA hl hp_nn
        (eps1_pos hε0) (eps1_le_one hε1)
      rw [thresholdAt_mul_probAt (by omega) hε0 i, exp_lpProduct_eq hn hε0 hε1] at h1
      exact h1
    calc (((iterSamplePMF A (thresholdAt n ε i) ∅ (probAt n ε c i) hl).bind _).toOuterMeasure
            {r : DegeneracyRun n | ¬ r.Good G ε}).toReal
        ≤ ((iterSamplePMF A (thresholdAt n ε i) ∅ (probAt n ε c i) hl).toOuterMeasure
            preᶜ).toReal + (rem : ℝ) * err := hbind
      _ ≤ err + (rem : ℝ) * err := add_le_add hstep_err le_rfl
      _ = ((rem + 1 : ℕ) : ℝ) * err := by push_cast; ring

/-- **Lemmas `lem:probbounds` and `lem:preconditionsproof` (`main.tex:284-329`)**: the probability
that all executed iterations of Algorithm 1 simultaneously satisfy Conditions (1)–(2) is at least
`1 - 2 / n^c`. -/
theorem prob_approxDegeneracyPMF_good {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    1 - 2 / (n : ℝ) ^ c ≤
      ((approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure
        {r | r.Valid A ε c ∧ r.Good G ε}).toReal := by
  have hbad := prob_approxDegeneracyLoop_not_good hA hn hε0 hε1 hc (maxIters n ε c) 0
    (Nat.zero_add _) n [] (fun _ h ↦ absurd h List.not_mem_nil)
  have hunion : (maxIters n ε c : ℝ) *
      (2 * (n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε))) ≤ 2 / (n : ℝ) ^ c := by
    have hu := union_bound_iters_mul_n_le hn hε0 hε1 hc
    calc (maxIters n ε c : ℝ) * (2 * (n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε)))
        = 2 * ((maxIters n ε c : ℝ) * ((n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε)))) := by
          ring
      _ ≤ 2 * (1 / (n : ℝ) ^ c) := mul_le_mul_of_nonneg_left hu (by norm_num)
      _ = 2 / (n : ℝ) ^ c := by ring
  have hbad_le : ((approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure
      {r | ¬ r.Good G ε}).toReal ≤ 2 / (n : ℝ) ^ c := hbad.trans hunion
  have hcompl_eq : (approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure
      {r | r.Valid A ε c ∧ r.Good G ε} =
      (approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure {r | r.Good G ε} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r ↦ ?_
    by_cases hsup : r ∈ (approxDegeneracyPMF A ε c hn hε0 hε1 hc).support
    · have hval := approxDegeneracyPMF_support_valid hn hε0 hε1 hc hsup
      by_cases hg : r.Good G ε <;> simp [hval, hg]
    · have hz : approxDegeneracyPMF A ε c hn hε0 hε1 hc r = 0 := by
        simpa only [PMF.mem_support_iff, not_not] using hsup
      by_cases h1 : r.Valid A ε c ∧ r.Good G ε <;> by_cases h2 : r.Good G ε <;> simp [h1, h2, hz]
  rw [hcompl_eq]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (approxDegeneracyPMF A ε c hn hε0 hε1 hc) {r | r.Good G ε}
  have hset_compl : ({r : DegeneracyRun n | r.Good G ε})ᶜ = {r | ¬ r.Good G ε} := rfl
  rw [hset_compl] at hadd
  linarith

/-- **Lemma `lem:delta` (`main.tex:333-339`)**: on any valid good execution where Line 31 returns
`l = thresholdAt n ε i` with surviving set `H`, every vertex `v` satisfies
`c(v) < l * (1 + ε₁)^2`, every `v ∈ H` satisfies `c(v) ≥ l / (1 + (3/2) * ε₁)`, and
`δ / (1 + ε₁)^2 < l ≤ δ * (1 + (3/2) * ε₁)`. -/
theorem approxDegeneracy_lemma_delta {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε)
    {r : DegeneracyRun n} (hval : r.Valid A ε c) (hgood : r.Good G ε)
    {i : ℕ} (hret : r.returnedIter = some i) :
    (∀ v : Fin n, (coreNumber G v : ℝ) < r.estimate * (1 + eps1 ε) ^ 2) ∧
    (∀ v ∈ r.survivingH, r.estimate / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber G v : ℝ)) ∧
    ((G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2 < r.estimate ∧
      r.estimate ≤ (G.degeneracy : ℝ) * (1 + (3 / 2 : ℝ) * eps1 ε)) := by
  rcases hval.hcase with ⟨i', _, hret', hest, hHne, _, _, ⟨seq_i, hmem_i, hseq_i⟩, hprev⟩ |
      ⟨hnone, _⟩
  · have hii : i' = i := Option.some.inj (hret'.symm.trans hret)
    cases hii
    have h1pos : 0 < 1 + eps1 ε := by linarith [eps1_pos hε0]
    have h2pos : 0 < 1 + (3 / 2 : ℝ) * eps1 ε := by linarith [eps1_pos hε0]
    have hH_bound : ∀ v ∈ r.survivingH,
        r.estimate / (1 + (3 / 2 : ℝ) * eps1 ε) ≤ (coreNumber G v : ℝ) := by
      intro v hv
      rw [hest]
      rw [← hseq_i] at hv
      exact hconditions_final_H (hgood (i, seq_i) hmem_i)
        (fun _ hu ↦ absurd hu (Finset.notMem_empty _)) v hv
    have hall_bound : ∀ v : Fin n, (coreNumber G v : ℝ) < r.estimate * (1 + eps1 ε) ^ 2 := by
      intro v
      rw [hest]
      cases i with
      | zero =>
        have hlt : (coreNumber G v : ℝ) < (n : ℝ) := by
          have := coreNumber_lt_card G v
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have hcalc : thresholdAt n ε 0 * (1 + eps1 ε) ^ 2 = (n : ℝ) * (1 + eps1 ε) := by
          rw [thresholdAt_zero]
          field_simp
        rw [hcalc]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        nlinarith [eps1_pos hε0]
      | succ k =>
        obtain ⟨seq_k, hmem_k, hseq_k⟩ := hprev k (Nat.lt_succ_self k)
        have hlt := hconditions_final_L (hgood (k, seq_k) hmem_k) v
          (by dsimp only; rw [hseq_k]; exact Finset.notMem_empty v)
        have hthr : thresholdAt n ε (k + 1) * (1 + eps1 ε) ^ 2 =
            thresholdAt n ε k * (1 + eps1 ε) := by
          rw [thresholdAt_succ]
          field_simp
        rwa [hthr]
    have hdeg_bounds : (G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2 < r.estimate ∧
        r.estimate ≤ (G.degeneracy : ℝ) * (1 + (3 / 2 : ℝ) * eps1 ε) := by
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      constructor
      · obtain ⟨v₀, hv₀⟩ := exists_coreNumber_eq_degeneracy G
        have hlt := hall_bound v₀
        rw [hv₀] at hlt
        exact (div_lt_iff₀ (sq_pos_of_pos h1pos)).mpr hlt
      · obtain ⟨u, hu⟩ := hHne
        have hle := hH_bound u hu
        have hcd : (coreNumber G u : ℝ) ≤ (G.degeneracy : ℝ) :=
          Nat.cast_le.mpr (coreNumber_le_degeneracy G u)
        exact (div_le_iff₀ h2pos).mp (hle.trans hcd)
    exact ⟨hall_bound, hH_bound, hdeg_bounds⟩
  · rw [hret] at hnone
    cases hnone

/-- On any valid good execution where Line 32 fallback runs (`returnedIter = none`), every vertex
has core number strictly below `lpProduct n ε c * (1 + ε₁)^2`. -/
theorem coreNumber_lt_of_returnedIter_none {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c)
    {r : DegeneracyRun n} (hval : r.Valid A ε c) (hgood : r.Good G ε)
    (hnone : r.returnedIter = none) (v : Fin n) :
    (coreNumber G v : ℝ) < lpProduct n ε c * (1 + eps1 ε) ^ 2 := by
  have h1pos : 0 < 1 + eps1 ε := by linarith [eps1_pos hε0]
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  rcases hval.hcase with ⟨_, _, hret, _⟩ | ⟨_, _, _, _, _, hprev⟩
  · rw [hnone] at hret; cases hret
  · cases hJ : maxIters n ε c with
    | zero =>
      have hp0 : 1 ≤ probAt n ε c 0 := hJ ▸ one_le_probAt_maxIters hn hε0 hε1 hc
      have hlp : thresholdAt n ε 0 ≤ lpProduct n ε c := by
        rw [← thresholdAt_mul_probAt (by omega) hε0 0]
        exact le_mul_of_one_le_right (thresholdAt_pos (by omega) hε0 0).le hp0
      have hlt : (coreNumber G v : ℝ) < (n : ℝ) := by
        have := coreNumber_lt_card G v
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hn_eq : (n : ℝ) = thresholdAt n ε 0 * (1 + eps1 ε) := by
        rw [thresholdAt_zero]; field_simp
      have hsq : thresholdAt n ε 0 * (1 + eps1 ε) ≤ lpProduct n ε c * (1 + eps1 ε) ^ 2 := by
        have h1 : thresholdAt n ε 0 * (1 + eps1 ε) ≤ lpProduct n ε c * (1 + eps1 ε) :=
          mul_le_mul_of_nonneg_right hlp h1pos.le
        have h2 : lpProduct n ε c * (1 + eps1 ε) ≤ lpProduct n ε c * (1 + eps1 ε) ^ 2 := by
          have hlp_nn : 0 ≤ lpProduct n ε c :=
            (thresholdAt_pos (by omega) hε0 0).le.trans hlp
          nlinarith
        exact h1.trans h2
      linarith
    | succ k =>
      obtain ⟨seq_k, hmem_k, hseq_k⟩ := hprev k (by omega)
      have hlt := hconditions_final_L (hgood (k, seq_k) hmem_k) v
        (by dsimp only; rw [hseq_k]; exact Finset.notMem_empty v)
      have hpJ : 1 ≤ probAt n ε c (k + 1) := hJ ▸ one_le_probAt_maxIters hn hε0 hε1 hc
      have hlp : thresholdAt n ε (k + 1) ≤ lpProduct n ε c := by
        rw [← thresholdAt_mul_probAt (by omega) hε0 (k + 1)]
        exact le_mul_of_one_le_right (thresholdAt_pos (by omega) hε0 (k + 1)).le hpJ
      have hthr : thresholdAt n ε k * (1 + eps1 ε) =
          thresholdAt n ε (k + 1) * (1 + eps1 ε) ^ 2 := by
        rw [thresholdAt_succ]; field_simp
      rw [hthr] at hlt
      exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hlp (sq_nonneg _))

/-- Deterministic `(1 + ε)`-approximation on every valid good execution of Algorithm 1. -/
theorem approxDegeneracy_estimate_approx {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {r : DegeneracyRun n} (hval : r.Valid A ε c) (hgood : r.Good G ε) :
    (G.degeneracy : ℝ) / (1 + ε) ≤ r.estimate ∧
      r.estimate ≤ (1 + ε) * (G.degeneracy : ℝ) := by
  have h1e : 0 < 1 + ε := by linarith
  have h1e1 : 0 < 1 + eps1 ε := by linarith [eps1_pos hε0]
  obtain ⟨hsq_le, h32_le⟩ := approx_factors_le hε0 hε1
  cases hret : r.returnedIter with
  | some i =>
    obtain ⟨_, _, hlo, hhi⟩ := approxDegeneracy_lemma_delta hn hε0 hval hgood hret
    constructor
    · have hdiv : (G.degeneracy : ℝ) / (1 + ε) ≤ (G.degeneracy : ℝ) / (1 + eps1 ε) ^ 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sq_pos_of_pos h1e1) hsq_le
      exact hdiv.trans hlo.le
    · calc r.estimate
          ≤ (G.degeneracy : ℝ) * (1 + (3 / 2 : ℝ) * eps1 ε) := hhi
        _ ≤ (G.degeneracy : ℝ) * (1 + ε) :=
            mul_le_mul_of_nonneg_left h32_le (Nat.cast_nonneg _)
        _ = (1 + ε) * (G.degeneracy : ℝ) := mul_comm _ _
  | none =>
    rcases hval.hcase with ⟨_, _, hsome, _⟩ | ⟨_, hest, _⟩
    · rw [hret] at hsome; cases hsome
    · rw [hest, incidenceDegeneracy_eq hA]
      constructor
      · rw [div_le_iff₀ h1e]
        nlinarith [Nat.cast_nonneg (α := ℝ) G.degeneracy]
      · nlinarith [Nat.cast_nonneg (α := ℝ) G.degeneracy]

/-- **Lemma `lem:correctness` (`main.tex:343-346`)**: with probability at least `1 - 2 / n^c`,
Algorithm 1 outputs a `(1 + ε)`-approximation to `G.degeneracy`. -/
theorem approxDegeneracyPMF_correct {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    1 - 2 / (n : ℝ) ^ c ≤
      ((approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure
        {r | (G.degeneracy : ℝ) / (1 + ε) ≤ r.estimate ∧
          r.estimate ≤ (1 + ε) * (G.degeneracy : ℝ)}).toReal := by
  classical
  refine (prob_approxDegeneracyPMF_good hA hn hε0 hε1 hc).trans ?_
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
  intro r ⟨hval, hgood⟩
  exact approxDegeneracy_estimate_approx hA hn hε0 hε1 hval hgood

end ProbabilisticCorrectness

section RunningTimeAnalysis

/-- Elementary finite geometric sum bound: for `1 < x`,
`∑ k ∈ range m, x^k ≤ x^m / (x - 1)`. -/
theorem geom_sum_le_pow_div {x : ℝ} (hx : 1 < x) (m : ℕ) :
    ∑ k ∈ Finset.range m, x ^ k ≤ x ^ m / (x - 1) := by
  have hx1 : 0 < x - 1 := by linarith
  have hmul : (∑ k ∈ Finset.range m, x ^ k) * (x - 1) = x ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [le_div_iff₀ hx1, hmul]
  linarith

/-- Explicit constant bounding `lpProduct n ε c / Real.log n` uniformly for all `n ≥ 2`. -/
noncomputable def lpLogConst (ε c : ℝ) : ℝ :=
  2 * (1 + c + 1 / Real.log (1 + eps1 ε)) * (1 + eps1 ε) / (eps1 ε) ^ 2

/-- Positivity of `lpLogConst`. -/
theorem lpLogConst_pos {ε c : ℝ} (hε0 : 0 < ε) (hc : 0 ≤ c) : 0 < lpLogConst ε c := by
  have he1 : 0 < eps1 ε := eps1_pos hε0
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have hlog1 : 0 < Real.log (1 + eps1 ε) := Real.log_pos h1gt
  rw [lpLogConst]
  positivity

/-- Uniform logarithmic upper bound `lpProduct n ε c ≤ lpLogConst ε c * Real.log n` for all
`2 ≤ n`, `ε ∈ (0, 1]`, `0 ≤ c`. -/
theorem lpProduct_le_mul_log {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    lpProduct n ε c ≤ lpLogConst ε c * Real.log (n : ℝ) := by
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have hlog1_pos : 0 < Real.log (1 + eps1 ε) := Real.log_pos h1gt
  have hlogb_pos : 0 < logbBase n ε := lt_trans zero_lt_one (one_lt_logbBase hn hε0 hε1)
  have hlog_le : Real.log (logbBase n ε) ≤ logbBase n ε := by
    linarith [Real.log_le_sub_one_of_pos hlogb_pos]
  have hlogb_eq : logbBase n ε = (1 / Real.log (1 + eps1 ε)) * Real.log (n : ℝ) := by
    rw [logbBase_eq_log_div, one_div_mul_eq_div]
  have hnum : (1 + c) * Real.log (n : ℝ) + Real.log (logbBase n ε) ≤
      (1 + c + 1 / Real.log (1 + eps1 ε)) * Real.log (n : ℝ) := by
    linarith [hlog_le, hlogb_eq]
  rw [lpProduct_eq_div, lpLogConst]
  have he_pos : 0 < eps1 ε := eps1_pos hε0
  have hfac : (0 : ℝ) ≤ 2 * (1 + eps1 ε) / (eps1 ε) ^ 2 := by positivity
  calc 2 * ((1 + c) * Real.log (n : ℝ) + Real.log (logbBase n ε)) * (1 + eps1 ε) / (eps1 ε) ^ 2
      = (2 * (1 + eps1 ε) / (eps1 ε) ^ 2) *
          ((1 + c) * Real.log (n : ℝ) + Real.log (logbBase n ε)) := by ring
    _ ≤ (2 * (1 + eps1 ε) / (eps1 ε) ^ 2) *
          ((1 + c + 1 / Real.log (1 + eps1 ε)) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hnum hfac
    _ = 2 * (1 + c + 1 / Real.log (1 + eps1 ε)) * (1 + eps1 ε) / (eps1 ε) ^ 2 *
          Real.log (n : ℝ) := by ring

/-- Sum of sampling probabilities over iterations `0, ..., m - 1` (`m ≥ 1`):
`∑ k ∈ range m, probAt k ≤ lpProduct * (1 + ε₁) / (ε₁ * thresholdAt (m - 1))`. -/
theorem sum_probAt_range_le {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) (m : ℕ) (hm : 0 < m) :
    ∑ k ∈ Finset.range m, probAt n ε c k ≤
      lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * thresholdAt n ε (m - 1)) := by
  have hp0 : 0 < initProb n ε c := initProb_pos hn hε0 hε1 hc
  have he1 : 0 < eps1 ε := eps1_pos hε0
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have hthr_pos : 0 < thresholdAt n ε (m - 1) := thresholdAt_pos (by omega) hε0 (m - 1)
  have hgeom : ∑ k ∈ Finset.range m, (1 + eps1 ε) ^ k ≤ (1 + eps1 ε) ^ m / eps1 ε := by
    simpa only [add_sub_cancel_left] using geom_sum_le_pow_div h1gt m
  have hsum_eq : ∑ k ∈ Finset.range m, probAt n ε c k =
      initProb n ε c * ∑ k ∈ Finset.range m, (1 + eps1 ε) ^ k := by
    simp only [probAt_eq_mul_pow, ← Finset.mul_sum]
  rw [hsum_eq]
  calc initProb n ε c * ∑ k ∈ Finset.range m, (1 + eps1 ε) ^ k
      ≤ initProb n ε c * ((1 + eps1 ε) ^ m / eps1 ε) := mul_le_mul_of_nonneg_left hgeom hp0.le
    _ = probAt n ε c (m - 1) * (1 + eps1 ε) / eps1 ε := by
        rw [probAt_eq_mul_pow]
        have hpow : (1 + eps1 ε) ^ m = (1 + eps1 ε) ^ (m - 1) * (1 + eps1 ε) := by
          cases m with
          | zero => omega
          | succ m' => simp [pow_succ]
        rw [hpow]; ring
    _ = lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * thresholdAt n ε (m - 1)) := by
        rw [← thresholdAt_mul_probAt (by omega) hε0 (m - 1)]
        field_simp

/-- Explicit constant `C(ε, c)` for the `O(n log n)` running-time lemma of Algorithm 1
(`main.tex:389-391`). -/
noncomputable def alg1RuntimeConst (ε c : ℝ) : ℝ :=
  4 + 3 / Real.log (1 + eps1 ε) +
    (4 * (1 + eps1 ε) ^ 3 / eps1 ε + 2 * (1 + eps1 ε) ^ 2) * lpLogConst ε c

/-- Closed-form expansion of `alg1RuntimeConst`. -/
theorem alg1RuntimeConst_eq (ε c : ℝ) :
    alg1RuntimeConst ε c = 4 + 3 / Real.log (1 + eps1 ε) +
      (4 * (1 + eps1 ε) ^ 3 / eps1 ε + 2 * (1 + eps1 ε) ^ 2) * lpLogConst ε c := by
  rfl

/-- Positivity of `alg1RuntimeConst`. -/
theorem alg1RuntimeConst_pos {ε c : ℝ} (hε0 : 0 < ε) (hc : 0 ≤ c) :
    0 < alg1RuntimeConst ε c := by
  have he1 : 0 < eps1 ε := eps1_pos hε0
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have hlog1 : 0 < Real.log (1 + eps1 ε) := Real.log_pos h1gt
  have hlp : 0 < lpLogConst ε c := by rw [lpLogConst]; positivity
  rw [alg1RuntimeConst]
  positivity

/-- Deterministic `O(n log n)` total-work bound on every valid good execution of Algorithm 1. -/
theorem approxDegeneracy_totalWork_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c)
    {r : DegeneracyRun n} (hval : r.Valid A ε c) (hgood : r.Good G ε) :
    (r.totalWork : ℝ) ≤ alg1RuntimeConst ε c * (n : ℝ) * Real.log (n : ℝ) := by
  have he1 : 0 < eps1 ε := eps1_pos hε0
  have h1gt : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have hlog1_pos : 0 < Real.log (1 + eps1 ε) := Real.log_pos h1gt
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlp_le : lpProduct n ε c ≤ lpLogConst ε c * Real.log (n : ℝ) :=
    lpProduct_le_mul_log hn hε0 hε1
  have hlp_nn : 0 ≤ lpLogConst ε c := by rw [lpLogConst]; positivity
  have hbound_iters : ∀ (m : ℕ), m ≤ maxIters n ε c →
      (0 < m → ∀ v : Fin n, (coreNumber G v : ℝ) <
        thresholdAt n ε (m - 1) * (1 + eps1 ε) ^ 2) →
      (∑ k ∈ Finset.range m,
        (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
          #(activeVerts A (thresholdAt n ε k) ∅)) : ℝ) ≤
        (3 / Real.log (1 + eps1 ε) +
          4 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c) * (n : ℝ) * Real.log (n : ℝ) := by
    intro m hm hcore
    cases m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ m' =>
      have hm_pos : 0 < m' + 1 := Nat.succ_pos m'
      have hthr_pos : 0 < thresholdAt n ε m' := thresholdAt_pos (by omega) hε0 m'
      have hper_iter : ∀ k ∈ Finset.range (m' + 1),
          ((2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
            #(activeVerts A (thresholdAt n ε k) ∅) : ℕ) : ℝ) ≤
            2 * probAt n ε c k * (∑ v : Fin n, (G.degree v : ℝ)) + 3 * (n : ℝ) := by
        intro k _
        rw [iterSampleTotal_eq]
        push_cast
        have hsum_sc : ∑ v ∈ activeVerts A (thresholdAt n ε k) ∅,
            (sampleCount A (thresholdAt n ε k) ∅ (probAt n ε c k) v : ℝ) ≤
            probAt n ε c k * (∑ v : Fin n, (G.degree v : ℝ)) + (n : ℝ) := by
          have hp_nn : 0 ≤ probAt n ε c k := (probAt_pos hn hε0 hε1 hc k).le
          calc ∑ v ∈ activeVerts A (thresholdAt n ε k) ∅,
                (sampleCount A (thresholdAt n ε k) ∅ (probAt n ε c k) v : ℝ)
              ≤ ∑ v ∈ activeVerts A (thresholdAt n ε k) ∅,
                  (probAt n ε c k * (G.degree v : ℝ) + 1) := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                rw [sampleCount_of_mem_activeVerts hv, hA.degQuery_eq_degree v]
                exact (Nat.ceil_lt_add_one (mul_nonneg hp_nn (Nat.cast_nonneg _))).le
            _ = probAt n ε c k *
                  (∑ v ∈ activeVerts A (thresholdAt n ε k) ∅, (G.degree v : ℝ)) +
                  (#(activeVerts A (thresholdAt n ε k) ∅) : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                  mul_one]
            _ ≤ probAt n ε c k * (∑ v : Fin n, (G.degree v : ℝ)) + (n : ℝ) := by
                refine add_le_add (mul_le_mul_of_nonneg_left
                  (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _) hp_nn) ?_
                have hcard : #(activeVerts A (thresholdAt n ε k) ∅) ≤ n :=
                  (Finset.card_le_univ _).trans (by simp)
                exact_mod_cast hcard
        have hcardA : (#(activeVerts A (thresholdAt n ε k) ∅) : ℝ) ≤ (n : ℝ) := by
          have hcard : #(activeVerts A (thresholdAt n ε k) ∅) ≤ n :=
            (Finset.card_le_univ _).trans (by simp)
          exact_mod_cast hcard
        linarith
      have hsum_all : (∑ k ∈ Finset.range (m' + 1),
          ((2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
            #(activeVerts A (thresholdAt n ε k) ∅) : ℕ) : ℝ)) ≤
          2 * (∑ k ∈ Finset.range (m' + 1), probAt n ε c k) * (∑ v : Fin n, (G.degree v : ℝ)) +
            3 * ((m' + 1 : ℕ) : ℝ) * (n : ℝ) := by
        calc ∑ k ∈ Finset.range (m' + 1),
              ((2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
                #(activeVerts A (thresholdAt n ε k) ∅) : ℕ) : ℝ)
            ≤ ∑ k ∈ Finset.range (m' + 1),
                (2 * probAt n ε c k * (∑ v : Fin n, (G.degree v : ℝ)) + 3 * (n : ℝ)) :=
              Finset.sum_le_sum hper_iter
          _ = 2 * (∑ k ∈ Finset.range (m' + 1), probAt n ε c k) *
                (∑ v : Fin n, (G.degree v : ℝ)) + 3 * ((m' + 1 : ℕ) : ℝ) * (n : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← Finset.sum_mul, ← Finset.mul_sum]
              ring
      have hdeg_div : ∑ v : Fin n, (G.degree v : ℝ) / thresholdAt n ε m' ≤
          2 * (1 + eps1 ε) ^ 2 * (n : ℝ) := by
        have h := sum_degree_div_weight_le G (w := fun _ ↦ thresholdAt n ε m')
          (α := (1 + eps1 ε) ^ 2) (by positivity) (fun _ ↦ hthr_pos) (fun v ↦ by
            have hv := hcore hm_pos v
            simp only [Nat.add_sub_cancel] at hv
            linarith)
        simpa only [Fintype.card_fin] using h
      have hdeg_sum : (∑ v : Fin n, (G.degree v : ℝ)) / thresholdAt n ε m' ≤
          2 * (1 + eps1 ε) ^ 2 * (n : ℝ) := by
        rwa [Finset.sum_div]
      have hprob_sum := sum_probAt_range_le hn hε0 hε1 hc (m' + 1) hm_pos
      simp only [Nat.add_sub_cancel] at hprob_sum
      have hterm1 : 2 * (∑ k ∈ Finset.range (m' + 1), probAt n ε c k) *
            (∑ v : Fin n, (G.degree v : ℝ)) ≤
          4 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by
        have h1 : 2 * (∑ k ∈ Finset.range (m' + 1), probAt n ε c k) *
              (∑ v : Fin n, (G.degree v : ℝ)) ≤
            2 * (lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * thresholdAt n ε m')) *
              (∑ v : Fin n, (G.degree v : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprob_sum (by norm_num))
            (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        have h2 : 2 * (lpProduct n ε c * (1 + eps1 ε) / (eps1 ε * thresholdAt n ε m')) *
              (∑ v : Fin n, (G.degree v : ℝ)) =
            (2 * lpProduct n ε c * (1 + eps1 ε) / eps1 ε) *
              ((∑ v : Fin n, (G.degree v : ℝ)) / thresholdAt n ε m') := by
          field_simp
        have hlp_pos : 0 ≤ lpProduct n ε c := by
          rw [← thresholdAt_mul_probAt (by omega) hε0 0]
          exact mul_nonneg (thresholdAt_pos (by omega) hε0 0).le (probAt_pos hn hε0 hε1 hc 0).le
        have h3 : (2 * lpProduct n ε c * (1 + eps1 ε) / eps1 ε) *
              ((∑ v : Fin n, (G.degree v : ℝ)) / thresholdAt n ε m') ≤
            (2 * lpProduct n ε c * (1 + eps1 ε) / eps1 ε) *
              (2 * (1 + eps1 ε) ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdeg_sum (by positivity)
        have h4 : (2 * lpProduct n ε c * (1 + eps1 ε) / eps1 ε) *
              (2 * (1 + eps1 ε) ^ 2 * (n : ℝ)) =
            (4 * (1 + eps1 ε) ^ 3 / eps1 ε * (n : ℝ)) * lpProduct n ε c := by ring
        have h5 : (4 * (1 + eps1 ε) ^ 3 / eps1 ε * (n : ℝ)) * lpProduct n ε c ≤
            (4 * (1 + eps1 ε) ^ 3 / eps1 ε * (n : ℝ)) * (lpLogConst ε c * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlp_le (by positivity)
        have h6 : (4 * (1 + eps1 ε) ^ 3 / eps1 ε * (n : ℝ)) *
              (lpLogConst ε c * Real.log (n : ℝ)) =
            4 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by
          ring
        linarith
      have hterm2 : 3 * ((m' + 1 : ℕ) : ℝ) * (n : ℝ) ≤
          3 / Real.log (1 + eps1 ε) * (n : ℝ) * Real.log (n : ℝ) := by
        have hm_le : ((m' + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log (1 + eps1 ε) := by
          rw [← logbBase_eq_log_div]
          exact (Nat.cast_le.mpr hm).trans (maxIters_lt_logbBase hn hε0 hε1 hc).le
        calc 3 * ((m' + 1 : ℕ) : ℝ) * (n : ℝ)
            ≤ 3 * (Real.log (n : ℝ) / Real.log (1 + eps1 ε)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by norm_num))
                (Nat.cast_nonneg _)
          _ = 3 / Real.log (1 + eps1 ε) * (n : ℝ) * Real.log (n : ℝ) := by ring
      have hcast_eq : (∑ k ∈ Finset.range (m' + 1),
          ((2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
            #(activeVerts A (thresholdAt n ε k) ∅) : ℕ) : ℝ)) =
          (∑ k ∈ Finset.range (m' + 1),
            (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
              #(activeVerts A (thresholdAt n ε k) ∅)) : ℝ) := by
        push_cast; rfl
      rw [← hcast_eq]
      calc ∑ k ∈ Finset.range (m' + 1),
            ((2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
              #(activeVerts A (thresholdAt n ε k) ∅) : ℕ) : ℝ)
          ≤ 2 * (∑ k ∈ Finset.range (m' + 1), probAt n ε c k) *
              (∑ v : Fin n, (G.degree v : ℝ)) + 3 * ((m' + 1 : ℕ) : ℝ) * (n : ℝ) := hsum_all
        _ ≤ 4 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) +
              3 / Real.log (1 + eps1 ε) * (n : ℝ) * Real.log (n : ℝ) := add_le_add hterm1 hterm2
        _ = (3 / Real.log (1 + eps1 ε) +
              4 * (1 + eps1 ε) ^ 3 / eps1 ε * lpLogConst ε c) * (n : ℝ) * Real.log (n : ℝ) := by
            ring
  rcases hval.hcase with ⟨i, hi, hret, hest, _, htot, hsamp, _, _⟩ |
      ⟨hnone, _, _, htot, hsamp, hprev⟩
  · have hcore : ∀ v : Fin n, (coreNumber G v : ℝ) < thresholdAt n ε i * (1 + eps1 ε) ^ 2 := by
      have h := (approxDegeneracy_lemma_delta hn hε0 hval hgood hret).1
      simpa only [hest] using h
    have hiter := hbound_iters (i + 1) (by omega)
      (fun _ ↦ by simpa only [Nat.add_sub_cancel] using hcore)
    have hsamp' : (r.totalWork : ℝ) ≤ (n : ℝ) +
        (∑ k ∈ Finset.range (i + 1),
          (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
            #(activeVerts A (thresholdAt n ε k) ∅)) : ℝ) := by
      rw [htot]
      exact_mod_cast hsamp
    have hn_le : (n : ℝ) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    have hnonneg : (0 : ℝ) ≤ (2 + 2 * (1 + eps1 ε) ^ 2 * lpLogConst ε c) *
        (n : ℝ) * Real.log (n : ℝ) := by positivity
    rw [alg1RuntimeConst]
    linarith
  · have hcore : 0 < maxIters n ε c → ∀ v : Fin n,
        (coreNumber G v : ℝ) < thresholdAt n ε (maxIters n ε c - 1) * (1 + eps1 ε) ^ 2 := by
      intro hJ v
      obtain ⟨seq_k, hmem_k, hseq_k⟩ := hprev (maxIters n ε c - 1) (by omega)
      have hlt := hconditions_final_L (hgood (maxIters n ε c - 1, seq_k) hmem_k) v
        (by dsimp only; rw [hseq_k]; exact Finset.notMem_empty v)
      have hthr_nn : 0 ≤ thresholdAt n ε (maxIters n ε c - 1) :=
        (thresholdAt_pos (by omega) hε0 _).le
      nlinarith
    have hiter := hbound_iters (maxIters n ε c) le_rfl hcore
    have hfallback_deg : (∑ v : Fin n, (A.degQuery v : ℝ)) ≤
        2 * (1 + eps1 ε) ^ 2 * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by
      simp_rw [hA.degQuery_eq_degree]
      let K : ℕ := Nat.floor (lpProduct n ε c * (1 + eps1 ε) ^ 2)
      have hall_K : ∀ v : Fin n, coreNumber G v ≤ K := fun v ↦
        Nat.le_floor (coreNumber_lt_of_returnedIter_none hn hε0 hε1 hc hval hgood hnone v).le
      have hfilt : (Finset.univ.filter fun v : Fin n ↦ coreNumber G v ≤ K) = Finset.univ := by
        ext v; simp [hall_K v]
      have hdegK := sum_degree_coreNumber_le G K
      rw [hfilt, Finset.card_univ, Fintype.card_fin] at hdegK
      have hdegK' : (∑ v : Fin n, (G.degree v : ℝ)) ≤ 2 * (K : ℝ) * (n : ℝ) := by
        exact_mod_cast hdegK
      have hK_le : (K : ℝ) ≤ lpProduct n ε c * (1 + eps1 ε) ^ 2 := by
        have hlp_nn : 0 ≤ lpProduct n ε c := by
          rw [← thresholdAt_mul_probAt (by omega) hε0 0]
          exact mul_nonneg (thresholdAt_pos (by omega) hε0 0).le (probAt_pos hn hε0 hε1 hc 0).le
        exact Nat.floor_le (by positivity)
      calc (∑ v : Fin n, (G.degree v : ℝ))
          ≤ 2 * (K : ℝ) * (n : ℝ) := hdegK'
        _ ≤ 2 * (lpProduct n ε c * (1 + eps1 ε) ^ 2) * (n : ℝ) := by nlinarith
        _ ≤ 2 * (lpLogConst ε c * Real.log (n : ℝ) * (1 + eps1 ε) ^ 2) * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_right hlp_le (sq_nonneg (1 + eps1 ε))
            nlinarith
        _ = 2 * (1 + eps1 ε) ^ 2 * lpLogConst ε c * (n : ℝ) * Real.log (n : ℝ) := by ring
    have htot' : (r.totalWork : ℝ) ≤ 2 * (n : ℝ) +
        (∑ k ∈ Finset.range (maxIters n ε c),
          (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
            #(activeVerts A (thresholdAt n ε k) ∅)) : ℝ) +
        (∑ v : Fin n, (A.degQuery v : ℝ)) := by
      have hnat : r.totalWork ≤ n + n +
          ∑ k ∈ Finset.range (maxIters n ε c),
            (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
              #(activeVerts A (thresholdAt n ε k) ∅)) +
          ∑ v : Fin n, A.degQuery v := by omega
      have hcast : (r.totalWork : ℝ) ≤ (n : ℝ) + (n : ℝ) +
          (∑ k ∈ Finset.range (maxIters n ε c),
            (2 * iterSampleTotal A (thresholdAt n ε k) ∅ (probAt n ε c k) +
              #(activeVerts A (thresholdAt n ε k) ∅)) : ℝ) +
          (∑ v : Fin n, (A.degQuery v : ℝ)) := by exact_mod_cast hnat
      linarith
    have h2n_le : 2 * (n : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    rw [alg1RuntimeConst]
    linarith

/-- **Running Time Lemma (`main.tex:389-391`) + Lemma `lem:correctness` jointly**:
with probability at least `1 - 2 / n^c`, Algorithm 1 outputs a `(1 + ε)`-approximation to
`G.degeneracy` AND executes in `≤ alg1RuntimeConst ε c * n * log n` total work. -/
theorem approxDegeneracyPMF_correct_and_nlogn {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : IncidenceListGraph n} (hA : A.Represents G) {ε c : ℝ}
    (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    1 - 2 / (n : ℝ) ^ c ≤
      ((approxDegeneracyPMF A ε c hn hε0 hε1 hc).toOuterMeasure
        {r | ((G.degeneracy : ℝ) / (1 + ε) ≤ r.estimate ∧
              r.estimate ≤ (1 + ε) * (G.degeneracy : ℝ)) ∧
            (r.totalWork : ℝ) ≤ alg1RuntimeConst ε c * (n : ℝ) * Real.log (n : ℝ)}).toReal := by
  classical
  refine (prob_approxDegeneracyPMF_good hA hn hε0 hε1 hc).trans ?_
  refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
  intro r ⟨hval, hgood⟩
  exact ⟨approxDegeneracy_estimate_approx hA hn hε0 hε1 hval hgood,
    approxDegeneracy_totalWork_le hA hn hε0 hε1 hc hval hgood⟩

end RunningTimeAnalysis

end Papers.arxiv_2211_04627
