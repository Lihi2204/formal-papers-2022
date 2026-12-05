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

public import Papers.arxiv_2211_04627.SamplingModel

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single Iteration of Algorithm 1: Sampled Peeling, Conditions (1)–(2), and Pinning Coupling

This module formalizes the mathematical specification and probabilistic analysis of one iteration
of Algorithm 1 (`main.tex:188-209`), parameterized by an optional pinned set `P` of already-labelled
vertices (`P = ∅` for Algorithm 1; `P = S_lab` for the Section 8 extension):

1. **Sampled peeling (`sampledPeelStep`, `sampledPeelSeq`, `sampledPeelFinal`)**: monotone
   greatest-fixed-point peeling on neighbor sample counts (`QueueImplementation.lean` proves that
   the executable queue implementation of Lines 4–25 computes the exact same surviving set).
2. **Conditions (1) and (2) (`SatisfiesPeelingConditions`) and Lemma `lem:hconditions`**
   (`main.tex:231-236`, `272-280`): surviving vertices in `H` have core number `≥ d₂` and peeled
   vertices in `L` have core number `< d₁`.
3. **Vertex-pinning monotonicity coupling & single-iteration probability bound**: decouples each
   vertex `w`'s draws from the adaptive peeling trajectory via the `w`-pinned trajectory and
   reduces the trajectory to two monotone threshold sets per vertex, establishing the exact
   `2 * n * exp(-(ε₁^2 * l * p) / (2 * (1 + ε₁)))` failure bound underlying Lemmas `lem:probbounds`
   and `lem:preconditionsproof` (`main.tex:284-329`).

## Main definitions

- `Papers.arxiv_2211_04627.activeVerts`, `Papers.arxiv_2211_04627.initHigh`,
  `Papers.arxiv_2211_04627.sampleCount`, `Papers.arxiv_2211_04627.IterSamples`,
  `Papers.arxiv_2211_04627.iterSamplePMF`, `Papers.arxiv_2211_04627.iterSampleTotal`.
- `Papers.arxiv_2211_04627.sampledPeelStep`, `Papers.arxiv_2211_04627.sampledPeelSeq`,
  `Papers.arxiv_2211_04627.sampledPeelFinal`.
- `Papers.arxiv_2211_04627.SatisfiesPeelingConditions`.

## Main results

- `Papers.arxiv_2211_04627.hconditions_final_H`,
  `Papers.arxiv_2211_04627.hconditions_final_L` (Lemma `lem:hconditions`).
- `Papers.arxiv_2211_04627.prob_not_satisfiesPeelingConditions_le`: single-iteration failure
  bound `≤ 2 * n * exp(-(ε₁^2 * l * p) / (2 * (1 + ε₁)))`.
-/

public section

namespace Papers.arxiv_2211_04627

open Finset SimpleGraph Cslib.Probability.PMF

section IterSetup

/-- Unpinned high-degree vertices `{v ∉ P | deg(v) ≥ l}` whose neighbors are sampled in an
iteration (`main.tex:188`). -/
noncomputable def activeVerts {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (Finset.univ.filter fun v ↦ l ≤ (A.degQuery v : ℝ)) \ P

/-- Initial high-degree set `H₀ = P ∪ {v | deg(v) ≥ l}` (`main.tex:188`, extended with pinned
already-labelled vertices `P` for Section 8). -/
noncomputable def initHigh {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact P ∪ Finset.univ.filter fun v ↦ l ≤ (A.degQuery v : ℝ)

/-- Number of neighbor samples `k(v) = ⌈p * deg(v)⌉` drawn for `v ∈ activeVerts` (`main.tex:191`),
and `0` for vertices not sampled in this iteration. -/
noncomputable def sampleCount {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (v : Fin n) : ℕ := by
  classical
  exact if v ∈ activeVerts A l P then Nat.ceil (p * (A.degQuery v : ℝ)) else 0

/-- Total number of neighbor samples drawn across all active vertices in one iteration. -/
noncomputable def iterSampleTotal {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) : ℕ :=
  ∑ v ∈ activeVerts A l P, sampleCount A l P p v

/-- Sum expansion of `iterSampleTotal`. -/
theorem iterSampleTotal_eq {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) :
    iterSampleTotal A l P p = ∑ v ∈ activeVerts A l P, sampleCount A l P p v := by
  rfl

/-- Sample outcome space for one iteration: each vertex `v` draws `sampleCount A l P p v`
neighbors. -/
abbrev IterSamples {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) : Type :=
  (v : Fin n) → Fin (sampleCount A l P p v) → Fin n

/-- Membership characterization for `activeVerts`. -/
theorem mem_activeVerts_iff {n : ℕ} {A : IncidenceListGraph n} {l : ℝ} {P : Finset (Fin n)}
    {v : Fin n} : v ∈ activeVerts A l P ↔ l ≤ (A.degQuery v : ℝ) ∧ v ∉ P := by
  classical
  simp [activeVerts]

/-- Membership characterization for `initHigh`. -/
theorem mem_initHigh_iff {n : ℕ} {A : IncidenceListGraph n} {l : ℝ} {P : Finset (Fin n)}
    {v : Fin n} : v ∈ initHigh A l P ↔ v ∈ P ∨ l ≤ (A.degQuery v : ℝ) := by
  classical
  simp [initHigh]

/-- `initHigh` decomposes as the disjoint union `P ∪ activeVerts`. -/
theorem initHigh_eq_union_activeVerts {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) : initHigh A l P = P ∪ activeVerts A l P := by
  ext v
  simp only [mem_initHigh_iff, Finset.mem_union, mem_activeVerts_iff]
  tauto

/-- Every active vertex has strictly positive degree when `0 < l`. -/
theorem degQuery_pos_of_mem_activeVerts {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} (hl : 0 < l) {v : Fin n} (hv : v ∈ activeVerts A l P) :
    0 < A.degQuery v := by
  have hle := (mem_activeVerts_iff.mp hv).1
  have hpos : (0 : ℝ) < (A.degQuery v : ℝ) := lt_of_lt_of_le hl hle
  exact_mod_cast hpos

/-- For `v ∈ activeVerts`, `sampleCount A l P p v = ⌈p * deg(v)⌉`. -/
theorem sampleCount_of_mem_activeVerts {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} {v : Fin n} (hv : v ∈ activeVerts A l P) :
    sampleCount A l P p v = Nat.ceil (p * (A.degQuery v : ℝ)) := by
  classical
  simp [sampleCount, hv]

/-- For `v ∈ activeVerts`, `p * deg(v) ≤ sampleCount A l P p v`. -/
theorem mul_degQuery_le_sampleCount {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} {v : Fin n} (hv : v ∈ activeVerts A l P) :
    p * (A.degQuery v : ℝ) ≤ (sampleCount A l P p v : ℝ) := by
  rw [sampleCount_of_mem_activeVerts hv]
  exact Nat.le_ceil _

/-- Per-vertex sampling distribution for one iteration. -/
noncomputable def vertexIterPMF {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (hl : 0 < l) (v : Fin n) : PMF (Fin (sampleCount A l P p v) → Fin n) := by
  classical
  exact if hv : v ∈ activeVerts A l P then
    vertexSamplePMF A v (sampleCount A l P p v) (degQuery_pos_of_mem_activeVerts hl hv)
  else
    _root_.PMF.pure fun i ↦
      Fin.elim0 (by
        have hzero : sampleCount A l P p v = 0 := by simp [sampleCount, hv]
        exact hzero ▸ i)

/-- Joint product distribution over all vertices' neighbor samples in one iteration. -/
noncomputable def iterSamplePMF {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (hl : 0 < l) : PMF (IterSamples A l P p) :=
  Cslib.Probability.PMF.pi (vertexIterPMF A l P p hl)

/-- The retention threshold condition `t ≥ l * k(v) / deg(v)` (negation of Lines 13 and 23). -/
def keepThreshold {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n)) (p : ℝ)
    (v : Fin n) (t : ℕ) : Prop :=
  l * (sampleCount A l P p v : ℝ) / (A.degQuery v : ℝ) ≤ (t : ℝ)

/-- `keepThreshold` is upward-closed in the sample counter `t`. -/
theorem keepThreshold_mono {n : ℕ} {A : IncidenceListGraph n} {l : ℝ} {P : Finset (Fin n)}
    {p : ℝ} {v : Fin n} {t₁ t₂ : ℕ} (h : keepThreshold A l P p v t₁) (hle : t₁ ≤ t₂) :
    keepThreshold A l P p v t₂ :=
  h.trans (Nat.cast_le.mpr hle)

/-- For any active vertex `v` when `0 < l`, the initial counter `t = k(v)` satisfies
`keepThreshold`. -/
theorem keepThreshold_sampleCount {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} (hl : 0 < l) {v : Fin n} (hv : v ∈ activeVerts A l P) :
    keepThreshold A l P p v (sampleCount A l P p v) := by
  rw [keepThreshold]
  have hdeg_pos : (0 : ℝ) < (A.degQuery v : ℝ) := by
    exact_mod_cast degQuery_pos_of_mem_activeVerts hl hv
  rw [div_le_iff₀ hdeg_pos, mul_comm (sampleCount A l P p v : ℝ)]
  exact mul_le_mul_of_nonneg_right (mem_activeVerts_iff.mp hv).1 (Nat.cast_nonneg _)

end IterSetup

section ParallelSampledPeeling

/-- One synchronized peeling step on sampled neighbor counts: keeps `P` and every active vertex
`v ∈ S` whose sampled-neighbor count in `S` meets `l * k(v) / deg(v)`. -/
noncomputable def sampledPeelStep {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (S ∩ P) ∪ (S.filter fun v ↦
    v ∈ activeVerts A l P ∧ keepThreshold A l P p v (sampledInCount (samples v) S))

/-- Membership characterization for `sampledPeelStep`. -/
theorem mem_sampledPeelStep_iff {n : ℕ} {A : IncidenceListGraph n} {l : ℝ} {P : Finset (Fin n)}
    {p : ℝ} {samples : IterSamples A l P p} {S : Finset (Fin n)} {v : Fin n} :
    v ∈ sampledPeelStep A l P p samples S ↔
      v ∈ S ∧ (v ∈ P ∨
        (v ∈ activeVerts A l P ∧ keepThreshold A l P p v (sampledInCount (samples v) S))) := by
  classical
  simp only [sampledPeelStep, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
  tauto

/-- `sampledPeelStep` shrinks `S`. -/
theorem sampledPeelStep_subset {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) (S : Finset (Fin n)) :
    sampledPeelStep A l P p samples S ⊆ S :=
  fun _ hv ↦ (mem_sampledPeelStep_iff.mp hv).1

/-- `sampledPeelStep` is monotone in `S`. -/
theorem sampledPeelStep_mono {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    sampledPeelStep A l P p samples S ⊆ sampledPeelStep A l P p samples T := by
  intro v hv
  rcases mem_sampledPeelStep_iff.mp hv with ⟨hvS, hvP | ⟨hvA, hthr⟩⟩
  · exact mem_sampledPeelStep_iff.mpr ⟨hST hvS, Or.inl hvP⟩
  · refine mem_sampledPeelStep_iff.mpr ⟨hST hvS, Or.inr ⟨hvA, ?_⟩⟩
    exact hthr.trans (Nat.cast_le.mpr (sampledInCount_mono (samples v) hST))

/-- Fixed-point characterization of `sampledPeelStep` on subsets of `initHigh`. -/
theorem sampledPeelStep_eq_self_iff {n : ℕ} {A : IncidenceListGraph n} {l : ℝ}
    {P : Finset (Fin n)} {p : ℝ} {samples : IterSamples A l P p} {S : Finset (Fin n)}
    (hS : S ⊆ initHigh A l P) :
    sampledPeelStep A l P p samples S = S ↔
      ∀ v ∈ S, v ∉ P → keepThreshold A l P p v (sampledInCount (samples v) S) := by
  constructor
  · intro h v hvS hvP
    rw [← h] at hvS
    rcases (mem_sampledPeelStep_iff.mp hvS).2 with hmem | ⟨_, hthr⟩
    · exact absurd hmem hvP
    · exact hthr
  · intro h
    ext v
    rw [mem_sampledPeelStep_iff]
    constructor
    · exact fun hv ↦ hv.1
    · intro hvS
      refine ⟨hvS, ?_⟩
      by_cases hvP : v ∈ P
      · exact Or.inl hvP
      · have hvA : v ∈ activeVerts A l P := by
          have hvI := hS hvS
          rw [initHigh_eq_union_activeVerts, Finset.mem_union] at hvI
          exact hvI.resolve_left hvP
        exact Or.inr ⟨hvA, h v hvS hvP⟩

/-- The `t`-th iterate of synchronized sampled peeling starting from `initHigh A l P`. -/
noncomputable def sampledPeelSeq {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) (t : ℕ) : Finset (Fin n) :=
  (sampledPeelStep A l P p samples)^[t] (initHigh A l P)

/-- Final surviving vertex set after `n` synchronized peeling steps (greatest fixed point). -/
noncomputable def sampledPeelFinal {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) : Finset (Fin n) :=
  sampledPeelSeq A l P p samples n

/-- Characterization of `sampledPeelFinal` as the `n`-th step of `sampledPeelSeq`. -/
theorem sampledPeelFinal_eq_seq_card {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (samples : IterSamples A l P p) :
    sampledPeelFinal A l P p samples = sampledPeelSeq A l P p samples n := by
  rfl

/-- `sampledPeelSeq` is antitone in `t`. -/
theorem sampledPeelSeq_succ_subset {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) (t : ℕ) :
    sampledPeelSeq A l P p samples (t + 1) ⊆ sampledPeelSeq A l P p samples t := by
  rw [sampledPeelSeq, Function.iterate_succ_apply']
  exact sampledPeelStep_subset A l P p samples _

/-- `sampledPeelSeq` is antitone for arbitrary `t₁ ≤ t₂`. -/
theorem sampledPeelSeq_anti {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    sampledPeelSeq A l P p samples t₂ ⊆ sampledPeelSeq A l P p samples t₁ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact (sampledPeelSeq_succ_subset A l P p samples _).trans ih

/-- `sampledPeelSeq t` is always contained in `initHigh A l P`. -/
theorem sampledPeelSeq_subset_initHigh {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (samples : IterSamples A l P p) (t : ℕ) :
    sampledPeelSeq A l P p samples t ⊆ initHigh A l P :=
  sampledPeelSeq_anti A l P p samples (Nat.zero_le t)

/-- `sampledPeelFinal` is always contained in `initHigh A l P`. -/
theorem sampledPeelFinal_subset_initHigh {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (samples : IterSamples A l P p) :
    sampledPeelFinal A l P p samples ⊆ initHigh A l P :=
  sampledPeelSeq_subset_initHigh A l P p samples n

/-- `P` is always contained in `sampledPeelSeq t`. -/
theorem subset_sampledPeelSeq {n : ℕ} (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n))
    (p : ℝ) (samples : IterSamples A l P p) (t : ℕ) :
    P ⊆ sampledPeelSeq A l P p samples t := by
  induction t with
  | zero =>
    rw [sampledPeelSeq, Function.iterate_zero_apply, initHigh_eq_union_activeVerts]
    exact Finset.subset_union_left
  | succ t ih =>
    intro v hv
    rw [sampledPeelSeq, Function.iterate_succ_apply', mem_sampledPeelStep_iff]
    exact ⟨ih hv, Or.inl hv⟩

/-- `sampledPeelSeq` reaches a fixed point by step `n`. -/
theorem sampledPeelStep_sampledPeelFinal {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (samples : IterSamples A l P p) :
    sampledPeelStep A l P p samples (sampledPeelFinal A l P p samples) =
      sampledPeelFinal A l P p samples := by
  by_contra hne
  have hlt_of_ne : ∀ S, sampledPeelStep A l P p samples S ≠ S →
      #(sampledPeelStep A l P p samples S) < #S := fun S hS ↦
    Finset.card_lt_card ⟨sampledPeelStep_subset A l P p samples S, fun hsub ↦
      hS (Finset.Subset.antisymm (sampledPeelStep_subset A l P p samples S) hsub)⟩
  have hfix_prop : ∀ t₀ d,
      sampledPeelStep A l P p samples (sampledPeelSeq A l P p samples t₀) =
        sampledPeelSeq A l P p samples t₀ →
      sampledPeelSeq A l P p samples (t₀ + d) = sampledPeelSeq A l P p samples t₀ := by
    intro t₀ d hfix
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, sampledPeelSeq, Function.iterate_succ_apply']
      exact ih ▸ hfix
  have hchain : ∀ t ≤ n, #(sampledPeelSeq A l P p samples t) + t ≤ n := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      exact (Finset.card_le_univ _).trans (by simp)
    | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      have hne_t : sampledPeelStep A l P p samples (sampledPeelSeq A l P p samples t) ≠
          sampledPeelSeq A l P p samples t := fun hfix ↦ by
        have heq := hfix_prop t (n - t) hfix
        rw [Nat.add_sub_of_le (Nat.le_of_succ_le ht)] at heq
        exact hne (by rw [sampledPeelFinal, heq, hfix])
      have hlt := hlt_of_ne _ hne_t
      have hsucc : sampledPeelSeq A l P p samples (t + 1) =
          sampledPeelStep A l P p samples (sampledPeelSeq A l P p samples t) :=
        Function.iterate_succ_apply' _ _ _
      rw [hsucc]
      omega
  have hlast := hchain n le_rfl
  have hlt := hlt_of_ne _ hne
  rw [sampledPeelFinal] at hlt
  omega

/-- Maximality of `sampledPeelFinal`: any subset `S ⊆ initHigh A l P` whose unpinned vertices all
meet `keepThreshold` inside `S` is contained in `sampledPeelFinal`. -/
theorem subset_sampledPeelFinal {n : ℕ} {A : IncidenceListGraph n} {l : ℝ} {P : Finset (Fin n)}
    {p : ℝ} {samples : IterSamples A l P p} {S : Finset (Fin n)}
    (hS : S ⊆ initHigh A l P)
    (hkeep : ∀ v ∈ S, v ∉ P → keepThreshold A l P p v (sampledInCount (samples v) S)) :
    S ⊆ sampledPeelFinal A l P p samples := by
  have hit : ∀ t, S ⊆ sampledPeelSeq A l P p samples t := fun t ↦ by
    induction t with
    | zero => exact hS
    | succ t ih =>
      rw [sampledPeelSeq, Function.iterate_succ_apply',
        ← (sampledPeelStep_eq_self_iff hS).mpr hkeep]
      exact sampledPeelStep_mono A l P p samples ih
  exact hit n

end ParallelSampledPeeling

section ConditionsAndLemma4

/-- **Conditions (1) and (2) (Section 5.1, `main.tex:231-236`)** on a monotone peeling trajectory
`seq : ℕ → Finset (Fin n)` with pinned set `P` and degree thresholds `d₁`, `d₂`:
- Condition (1): every unpinned `v ∈ seq t` with `d_{seq t}(v) < d₂` is moved out at step `t + 1`.
- Condition (2): no unpinned `v ∈ seq t` with `d_{seq t}(v) ≥ d₁` is moved out at step `t + 1`. -/
structure SatisfiesPeelingConditions {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finset (Fin n)) (d₁ d₂ : ℝ) (seq : ℕ → Finset (Fin n)) : Prop where
  /-- Every pinned vertex remains in `seq t` for all `t`. -/
  hP_sub : ∀ t, P ⊆ seq t
  /-- The surviving set shrinks monotonically. -/
  hanti : ∀ t, seq (t + 1) ⊆ seq t
  /-- Every initially excluded vertex has degree strictly less than `d₁`. -/
  hinit_low : ∀ v, v ∉ seq 0 → (G.degree v : ℝ) < d₁
  /-- Condition (1): every unpinned vertex with `d_H(v) < d₂` is moved to `L`. -/
  hcond1 : ∀ t, ∀ v ∈ seq t, v ∉ P → (inducedDeg G (seq t) v : ℝ) < d₂ → v ∉ seq (t + 1)
  /-- Condition (2): no unpinned vertex with `d_H(v) ≥ d₁` is moved to `L`. -/
  hcond2 : ∀ t, ∀ v ∈ seq t, v ∉ P → d₁ ≤ (inducedDeg G (seq t) v : ℝ) → v ∈ seq (t + 1)
  /-- Stationarity by step `n`. -/
  hfixed : seq (n + 1) = seq n

/-- **Lemma `lem:hconditions`, part 1 (`main.tex:272-280`)**: under Conditions (1) and (2)
(with all pinned vertices already having core number `≥ d₂`), every vertex remaining in `H` at
Line 26 has core number at least `d₂`. -/
theorem hconditions_final_H {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {P : Finset (Fin n)} {d₁ d₂ : ℝ} {seq : ℕ → Finset (Fin n)}
    (hcond : SatisfiesPeelingConditions G P d₁ d₂ seq)
    (hP : ∀ u ∈ P, d₂ ≤ (coreNumber G u : ℝ)) :
    ∀ v ∈ seq n, d₂ ≤ (coreNumber G v : ℝ) := by
  let k : ℕ := Nat.ceil d₂
  have hk_ge : d₂ ≤ (k : ℝ) := Nat.le_ceil d₂
  let M : Finset (Fin n) := kCoreVerts G k ∪ seq n
  have hM : M ⊆ kCoreVerts G k := by
    refine subset_kCoreVerts_of_minDegree fun v hv ↦ ?_
    rcases Finset.mem_union.mp hv with hvK | hvH
    · exact (le_inducedDeg_kCoreVerts G k hvK).trans
        (inducedDeg_mono Finset.subset_union_left v)
    · by_cases hvP : v ∈ P
      · have hvk : v ∈ kCoreVerts G k := (le_coreNumber_iff G).mp (Nat.ceil_le.mpr (hP v hvP))
        exact (le_inducedDeg_kCoreVerts G k hvk).trans
          (inducedDeg_mono Finset.subset_union_left v)
      · have hdeg_ge : d₂ ≤ (inducedDeg G (seq n) v : ℝ) := by
          by_contra hlt
          push Not at hlt
          have hnot : v ∉ seq (n + 1) := hcond.hcond1 n v hvH hvP hlt
          rw [hcond.hfixed] at hnot
          exact hnot hvH
        have hk_le : k ≤ inducedDeg G (seq n) v := Nat.ceil_le.mpr hdeg_ge
        exact hk_le.trans (inducedDeg_mono Finset.subset_union_right v)
  intro v hvH
  have hvk : v ∈ kCoreVerts G k := hM (Finset.mem_union_right _ hvH)
  exact hk_ge.trans (Nat.cast_le.mpr ((le_coreNumber_iff G).mpr hvk))

/-- **Lemma `lem:hconditions`, part 2 (`main.tex:272-280`)**: under Conditions (1) and (2), every
vertex in `L` at Line 26 has core number strictly less than `d₁`. -/
theorem hconditions_final_L {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {P : Finset (Fin n)} {d₁ d₂ : ℝ} {seq : ℕ → Finset (Fin n)}
    (hcond : SatisfiesPeelingConditions G P d₁ d₂ seq) :
    ∀ v : Fin n, v ∉ seq n → (coreNumber G v : ℝ) < d₁ := by
  let k : ℕ := Nat.ceil d₁
  have hK_sub : ∀ t, kCoreVerts G k ⊆ seq t := by
    intro t
    induction t with
    | zero =>
      intro v hvK
      by_contra hnot
      have hdeg_lt : (G.degree v : ℝ) < d₁ := hcond.hinit_low v hnot
      have hdeg_ge : d₁ ≤ (G.degree v : ℝ) :=
        (Nat.le_ceil d₁).trans (Nat.cast_le.mpr (le_degree_of_mem_kCoreVerts hvK))
      linarith
    | succ t ih =>
      intro v hvK
      by_cases hvP : v ∈ P
      · exact hcond.hP_sub (t + 1) hvP
      · refine hcond.hcond2 t v (ih hvK) hvP ?_
        have hk_le : k ≤ inducedDeg G (seq t) v :=
          (le_inducedDeg_kCoreVerts G k hvK).trans (inducedDeg_mono ih v)
        exact (Nat.le_ceil d₁).trans (Nat.cast_le.mpr hk_le)
  intro v hvL
  by_contra hge
  push Not at hge
  have hvk : v ∈ kCoreVerts G k := (le_coreNumber_iff G).mp (Nat.ceil_le.mpr hge)
  exact hvL (hK_sub n hvk)

end ConditionsAndLemma4

section PinningCoupling

/-- One step of `w`-pinned sampled peeling: keeps `P ∪ {w}` unconditionally (never inspecting
`samples w`), and applies `keepThreshold` to every other active vertex. -/
noncomputable def pinnedSampledStep {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (w : Fin n) (samples : IterSamples A l P p)
    (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (S ∩ insert w P) ∪ (S.filter fun v ↦
    v ∈ activeVerts A l P ∧ v ≠ w ∧ keepThreshold A l P p v (sampledInCount (samples v) S))

/-- The `t`-th iterate of `w`-pinned sampled peeling starting from `initHigh A l P`. -/
noncomputable def pinnedSampledSeq {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (w : Fin n) (samples : IterSamples A l P p) (t : ℕ) :
    Finset (Fin n) :=
  (pinnedSampledStep A l P p w samples)^[t] (initHigh A l P)

/-- `pinnedSampledStep` shrinks `S`. -/
private theorem pinnedSampledStep_subset {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (w : Fin n) (samples : IterSamples A l P p)
    (S : Finset (Fin n)) : pinnedSampledStep A l P p w samples S ⊆ S := by
  classical
  intro v hv
  simp only [pinnedSampledStep, Finset.mem_union, Finset.mem_inter, Finset.mem_filter] at hv
  tauto

/-- `pinnedSampledSeq w` is antitone in `t`. -/
private theorem pinnedSampledSeq_anti {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (w : Fin n) (samples : IterSamples A l P p)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    pinnedSampledSeq A l P p w samples t₂ ⊆ pinnedSampledSeq A l P p w samples t₁ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    rw [pinnedSampledSeq, Function.iterate_succ_apply']
    exact (pinnedSampledStep_subset A l P p w samples _).trans ih

/-- **Independence of the `w`-pinned trajectory from `samples w`**: modifying coordinate `w` of
`samples` leaves `pinnedSampledSeq w` identically unchanged. -/
theorem pinnedSampledSeq_update_eq {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (w : Fin n) (samples : IterSamples A l P p)
    (sw : Fin (sampleCount A l P p w) → Fin n) (t : ℕ) :
    pinnedSampledSeq A l P p w (Function.update samples w sw) t =
      pinnedSampledSeq A l P p w samples t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : pinnedSampledSeq A l P p w (Function.update samples w sw) (t + 1) =
        pinnedSampledStep A l P p w (Function.update samples w sw)
          (pinnedSampledSeq A l P p w (Function.update samples w sw) t) :=
      Function.iterate_succ_apply' _ _ _
    have h2 : pinnedSampledSeq A l P p w samples (t + 1) =
        pinnedSampledStep A l P p w samples (pinnedSampledSeq A l P p w samples t) :=
      Function.iterate_succ_apply' _ _ _
    rw [h1, h2, ih]
    classical
    ext v
    simp only [pinnedSampledStep, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro (h | ⟨hvS, hvA, hvw, hthr⟩)
      · exact Or.inl h
      · rw [Function.update_of_ne hvw] at hthr
        exact Or.inr ⟨hvS, hvA, hvw, hthr⟩
    · rintro (h | ⟨hvS, hvA, hvw, hthr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hvS, hvA, hvw, by rwa [Function.update_of_ne hvw]⟩

/-- **Coupling identity**: as long as vertex `w` remains in `sampledPeelSeq t`, the true trajectory
`sampledPeelSeq t` coincides identically with the `w`-pinned trajectory `pinnedSampledSeq w t`. -/
theorem sampledPeelSeq_eq_pinned_of_mem {n : ℕ} (A : IncidenceListGraph n) (l : ℝ)
    (P : Finset (Fin n)) (p : ℝ) (samples : IterSamples A l P p) {w : Fin n} :
    ∀ t : ℕ, w ∈ sampledPeelSeq A l P p samples t →
      sampledPeelSeq A l P p samples t = pinnedSampledSeq A l P p w samples t
  | 0, _ => rfl
  | t + 1, hw => by
    have hw_prev : w ∈ sampledPeelSeq A l P p samples t :=
      sampledPeelSeq_succ_subset A l P p samples t hw
    have ih := sampledPeelSeq_eq_pinned_of_mem A l P p samples t hw_prev
    have h1 : sampledPeelSeq A l P p samples (t + 1) =
        sampledPeelStep A l P p samples (sampledPeelSeq A l P p samples t) :=
      Function.iterate_succ_apply' _ _ _
    have h2 : pinnedSampledSeq A l P p w samples (t + 1) =
        pinnedSampledStep A l P p w samples (pinnedSampledSeq A l P p w samples t) :=
      Function.iterate_succ_apply' _ _ _
    rw [h1, h2, ← ih]
    classical
    ext v
    simp only [mem_sampledPeelStep_iff, pinnedSampledStep, Finset.mem_union, Finset.mem_inter,
      Finset.mem_insert, Finset.mem_filter]
    by_cases hvw : v = w
    · subst hvw
      have hw_step : v ∈ sampledPeelStep A l P p samples (sampledPeelSeq A l P p samples t) :=
        h1 ▸ hw
      rw [mem_sampledPeelStep_iff] at hw_step
      simp [hw_prev, hw_step.2]
    · simp only [hvw, false_or, ne_eq, not_false_eq_true, true_and]
      tauto

/-- **Critical high-degree subset `A₁(w)`**: the *last* set `U_t` (`t ≤ n`) in the `w`-pinned
trajectory where `d_{U_t}(w) ≥ d₁` (or `∅` if no such `t` exists). Independent of `samples w`. -/
noncomputable def critHighSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n)) (p d₁ : ℝ) (w : Fin n)
    (samples : IterSamples A l P p) : Finset (Fin n) := by
  classical
  let ts := (Finset.range (n + 1)).filter fun t ↦
    d₁ ≤ (inducedDeg G (pinnedSampledSeq A l P p w samples t) w : ℝ)
  exact if hne : ts.Nonempty then pinnedSampledSeq A l P p w samples (ts.max' hne) else ∅

/-- **Critical low-degree subset `A₂(w)`**: the *first* set `U_t` (`t ≤ n`) in the `w`-pinned
trajectory where `d_{U_t}(w) < d₂` (or `Finset.univ` if no such `t` exists). Independent of
`samples w`. -/
noncomputable def critLowSet {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n)) (p d₂ : ℝ) (w : Fin n)
    (samples : IterSamples A l P p) : Finset (Fin n) := by
  classical
  let ts := (Finset.range (n + 1)).filter fun t ↦
    (inducedDeg G (pinnedSampledSeq A l P p w samples t) w : ℝ) < d₂
  exact if hne : ts.Nonempty then pinnedSampledSeq A l P p w samples (ts.min' hne) else Finset.univ

private theorem critHighSet_update_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n)) (p d₁ : ℝ) (w : Fin n)
    (samples : IterSamples A l P p) (sw : Fin (sampleCount A l P p w) → Fin n) :
    critHighSet G A l P p d₁ w (Function.update samples w sw) =
      critHighSet G A l P p d₁ w samples := by
  classical
  simp only [critHighSet, pinnedSampledSeq_update_eq]

private theorem critLowSet_update_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n)) (p d₂ : ℝ) (w : Fin n)
    (samples : IterSamples A l P p) (sw : Fin (sampleCount A l P p w) → Fin n) :
    critLowSet G A l P p d₂ w (Function.update samples w sw) =
      critLowSet G A l P p d₂ w samples := by
  classical
  simp only [critLowSet, pinnedSampledSeq_update_eq]

/-- High-degree failure event for vertex `w`: `w` has `d_{U_t}(w) ≥ d₁` at some `t ≤ n`, yet
`samples w` under-samples `critHighSet w`. -/
def badHighEvent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n)) (p d₁ : ℝ) (w : Fin n)
    (samples : IterSamples A l P p) : Prop :=
  (∃ t ≤ n, d₁ ≤ (inducedDeg G (pinnedSampledSeq A l P p w samples t) w : ℝ)) ∧
    ¬ keepThreshold A l P p w (sampledInCount (samples w) (critHighSet G A l P p d₁ w samples))

/-- Low-degree failure event for vertex `w`: `w` has `d_{U_t}(w) < d₂` at some `t ≤ n`, yet
`samples w` over-samples `critLowSet w`. -/
def badLowEvent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : IncidenceListGraph n) (l : ℝ) (P : Finset (Fin n)) (p d₂ : ℝ) (w : Fin n)
    (samples : IterSamples A l P p) : Prop :=
  (∃ t ≤ n, (inducedDeg G (pinnedSampledSeq A l P p w samples t) w : ℝ) < d₂) ∧
    keepThreshold A l P p w (sampledInCount (samples w) (critLowSet G A l P p d₂ w samples))

/-- **Deterministic monotonicity bridge**: if no active vertex `w` triggers `badHighEvent` or
`badLowEvent`, then the true peeling trajectory `sampledPeelSeq` satisfies
`SatisfiesPeelingConditions G P d₁ d₂` (when `l < d₁`). -/
theorem satisfiesPeelingConditions_of_not_bad {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : IncidenceListGraph n} (hA : A.Represents G)
    {l : ℝ} {P : Finset (Fin n)} {p d₁ d₂ : ℝ} (hld₁ : l ≤ d₁)
    {samples : IterSamples A l P p}
    (hgoodH : ∀ w ∈ activeVerts A l P, ¬ badHighEvent G A l P p d₁ w samples)
    (hgoodL : ∀ w ∈ activeVerts A l P, ¬ badLowEvent G A l P p d₂ w samples) :
    SatisfiesPeelingConditions G P d₁ d₂ (sampledPeelSeq A l P p samples) := by
  have hfixed : sampledPeelSeq A l P p samples (n + 1) = sampledPeelSeq A l P p samples n := by
    rw [sampledPeelSeq, Function.iterate_succ_apply']
    exact sampledPeelStep_sampledPeelFinal A l P p samples
  have hst_add : ∀ d,
      sampledPeelSeq A l P p samples (n + d) = sampledPeelSeq A l P p samples n := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hsucc : sampledPeelSeq A l P p samples (n + (d + 1)) =
          sampledPeelStep A l P p samples (sampledPeelSeq A l P p samples (n + d)) := by
        rw [← Nat.add_assoc]; exact Function.iterate_succ_apply' _ _ _
      rw [hsucc, ih]
      exact sampledPeelStep_sampledPeelFinal A l P p samples
  have hst_ge : ∀ t ≥ n, sampledPeelSeq A l P p samples t = sampledPeelSeq A l P p samples n := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hst_add d
  refine
    { hP_sub := subset_sampledPeelSeq A l P p samples
      hanti := sampledPeelSeq_succ_subset A l P p samples
      hinit_low := fun v hv ↦ by
        rw [sampledPeelSeq, Function.iterate_zero_apply, mem_initHigh_iff, not_or] at hv
        have hlt : (A.degQuery v : ℝ) < l := lt_of_not_ge hv.2
        rw [hA.degQuery_eq_degree v] at hlt
        linarith
      hcond1 := fun t v hv hvP hdeg ↦ by
        have hvA : v ∈ activeVerts A l P := by
          have hvI := sampledPeelSeq_subset_initHigh A l P p samples t hv
          rw [initHigh_eq_union_activeVerts, Finset.mem_union] at hvI
          exact hvI.resolve_left hvP
        -- Reduce `t` to `t' = min t n ≤ n` since `sampledPeelSeq` stabilizes at `n`.
        set t' := min t n
        have ht'_le : t' ≤ n := min_le_right t n
        have hseq_eq : sampledPeelSeq A l P p samples t' = sampledPeelSeq A l P p samples t := by
          dsimp only [t']
          rcases le_total t n with hle | hge
          · rw [min_eq_left hle]
          · rw [min_eq_right hge, hst_ge t hge]
        have hv' : v ∈ sampledPeelSeq A l P p samples t' := hseq_eq.symm ▸ hv
        have hpin := sampledPeelSeq_eq_pinned_of_mem A l P p samples t' hv'
        have hdeg' : (inducedDeg G (pinnedSampledSeq A l P p v samples t') v : ℝ) < d₂ := by
          rwa [← hpin, hseq_eq]
        have hnot_keep : ¬ keepThreshold A l P p v
            (sampledInCount (samples v) (critLowSet G A l P p d₂ v samples)) := fun hk ↦
          hgoodL v hvA ⟨⟨t', ht'_le, hdeg'⟩, hk⟩
        -- Since `t' ∈ ts`, `t₂ = ts.min' ≤ t'`, so `U_{t'} ⊆ U_{t₂} = critLowSet v`.
        have hsub_crit : sampledPeelSeq A l P p samples t ⊆ critLowSet G A l P p d₂ v samples := by
          unfold critLowSet
          dsimp only
          split_ifs with hne
          · have ht'_mem : t' ∈ (Finset.range (n + 1)).filter (fun s ↦
                (inducedDeg G (pinnedSampledSeq A l P p v samples s) v : ℝ) < d₂) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdeg'⟩
            have hmin_le := Finset.min'_le _ t' ht'_mem
            rw [← hseq_eq, hpin]
            exact pinnedSampledSeq_anti A l P p v samples hmin_le
          · exfalso
            exact hne ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdeg'⟩⟩
        intro hv_next
        rw [sampledPeelSeq, Function.iterate_succ_apply', mem_sampledPeelStep_iff] at hv_next
        rcases hv_next.2 with hvP' | ⟨_, hthr⟩
        · exact hvP hvP'
        · exact hnot_keep (hthr.trans (Nat.cast_le.mpr (sampledInCount_mono (samples v) hsub_crit)))
      hcond2 := fun t v hv hvP hdeg ↦ by
        have hvA : v ∈ activeVerts A l P := by
          have hvI := sampledPeelSeq_subset_initHigh A l P p samples t hv
          rw [initHigh_eq_union_activeVerts, Finset.mem_union] at hvI
          exact hvI.resolve_left hvP
        set t' := min t n
        have ht'_le : t' ≤ n := min_le_right t n
        have hseq_eq : sampledPeelSeq A l P p samples t' = sampledPeelSeq A l P p samples t := by
          dsimp only [t']
          rcases le_total t n with hle | hge
          · rw [min_eq_left hle]
          · rw [min_eq_right hge, hst_ge t hge]
        have hv' : v ∈ sampledPeelSeq A l P p samples t' := hseq_eq.symm ▸ hv
        have hpin := sampledPeelSeq_eq_pinned_of_mem A l P p samples t' hv'
        have hdeg' : d₁ ≤ (inducedDeg G (pinnedSampledSeq A l P p v samples t') v : ℝ) := by
          rwa [← hpin, hseq_eq]
        have hkeep_crit : keepThreshold A l P p v
            (sampledInCount (samples v) (critHighSet G A l P p d₁ v samples)) := by
          by_contra hnot
          exact hgoodH v hvA ⟨⟨t', ht'_le, hdeg'⟩, hnot⟩
        have hcrit_sub : critHighSet G A l P p d₁ v samples ⊆ sampledPeelSeq A l P p samples t := by
          unfold critHighSet
          dsimp only
          split_ifs with hne
          · have ht'_mem : t' ∈ (Finset.range (n + 1)).filter (fun s ↦
                d₁ ≤ (inducedDeg G (pinnedSampledSeq A l P p v samples s) v : ℝ)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdeg'⟩
            have hle_max := Finset.le_max' _ t' ht'_mem
            rw [← hseq_eq, hpin]
            exact pinnedSampledSeq_anti A l P p v samples hle_max
          · exfalso
            exact hne ⟨t', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdeg'⟩⟩
        rw [sampledPeelSeq, Function.iterate_succ_apply', mem_sampledPeelStep_iff]
        exact ⟨hv, Or.inr ⟨hvA,
          hkeep_crit.trans (Nat.cast_le.mpr (sampledInCount_mono (samples v) hcrit_sub))⟩⟩
      hfixed := hfixed }

/-- Splitting a product `PMF.pi p` into all coordinates other than `w` followed by an independent
draw at coordinate `w`. -/
private theorem pi_eq_bind_update_other {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (w : ι) (dummy : α w) :
    Cslib.Probability.PMF.pi p =
      (Cslib.Probability.PMF.pi (Function.update p w (_root_.PMF.pure dummy))).bind fun other ↦
        (p w).map fun sw ↦ Function.update other w sw := by
  classical
  have h1 := (Cslib.Probability.PMF.pi_bind_update p w).symm
  rw [h1]
  have hcomm := _root_.PMF.bind_comm (p w)
    (Cslib.Probability.PMF.pi (Function.update p w (_root_.PMF.pure dummy)))
    (fun sw other ↦ _root_.PMF.pure (Function.update other w sw))
  have hrewrite :
      (p w).bind (fun sw ↦ Cslib.Probability.PMF.pi (Function.update p w (_root_.PMF.pure sw))) =
      (p w).bind (fun sw ↦
        (Cslib.Probability.PMF.pi (Function.update p w (_root_.PMF.pure dummy))).bind fun other ↦
          _root_.PMF.pure (Function.update other w sw)) := by
    congr 1; funext sw
    ext x
    let _ : Fintype (∀ i, α i) := Fintype.ofFinite _
    simp only [_root_.PMF.bind_apply, Cslib.Probability.PMF.pi_apply, _root_.PMF.pure_apply,
      tsum_fintype]
    by_cases hxw : x w = sw
    · rw [Finset.sum_eq_single (Function.update x w dummy)]
      · have hx_eq : x = Function.update (Function.update x w dummy) w sw := by
          funext i
          by_cases hiw : i = w
          · subst hiw; rw [Function.update_self, hxw]
          · rw [Function.update_of_ne hiw, Function.update_of_ne hiw]
        rw [← hx_eq]
        simp only [↓reduceIte, mul_one]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hiw : i = w
        · subst hiw; simp [Function.update_self, hxw]
        · simp [Function.update_of_ne hiw]
      · intro other _ hne
        by_cases heq : x = Function.update other w sw
        · by_cases hdw : other w = dummy
          · exfalso; apply hne
            funext i
            by_cases hiw : i = w
            · subst hiw; rw [Function.update_self, hdw]
            · rw [Function.update_of_ne hiw, heq, Function.update_of_ne hiw]
          · rw [Finset.prod_eq_zero (Finset.mem_univ w)]
            · simp
            · rw [Function.update_self, _root_.PMF.pure_apply]; simp [hdw]
        · simp [heq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.prod_eq_zero (Finset.mem_univ w)
        (by rw [Function.update_self, _root_.PMF.pure_apply]; simp [hxw])]
      symm
      refine Finset.sum_eq_zero fun other _ ↦ ?_
      have hne : x ≠ Function.update other w sw := fun h ↦ hxw (by rw [h, Function.update_self])
      simp [hne]
  rw [hrewrite, hcomm]
  rfl

/-- Per-vertex failure probability bound for `badHighEvent` via `w`-pinning and Chernoff lower
tail. -/
private theorem prob_badHighEvent_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} (hA : A.Represents G)
    {l : ℝ} {P : Finset (Fin n)} {p δ₁ : ℝ} (hl : 0 < l) (hδ₁ : 0 < δ₁)
    {w : Fin n} (hw : w ∈ activeVerts A l P) :
    ((iterSamplePMF A l P p hl).toOuterMeasure
        {s | badHighEvent G A l P p (l * (1 + δ₁)) w s}).toReal ≤
      Real.exp (-(δ₁ ^ 2 * l * p / (2 * (1 + δ₁)))) := by
  have hdeg : 0 < A.degQuery w := degQuery_pos_of_mem_activeVerts hl hw
  have hne : Nonempty (Fin n) := ⟨w⟩
  let dummy : Fin (sampleCount A l P p w) → Fin n := fun _ ↦ w
  rw [iterSamplePMF, pi_eq_bind_update_other (vertexIterPMF A l P p hl) w dummy]
  have hle_enn :
      ((Cslib.Probability.PMF.pi (Function.update (vertexIterPMF A l P p hl) w
          (_root_.PMF.pure dummy))).bind fun other ↦
        (vertexIterPMF A l P p hl w).map fun sw ↦ Function.update other w sw).toOuterMeasure
        {s | badHighEvent G A l P p (l * (1 + δ₁)) w s} ≤
      ENNReal.ofReal (Real.exp (-(δ₁ ^ 2 * l * p / (2 * (1 + δ₁))))) := by
    refine toOuterMeasure_bind_le _ _ _ fun other ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (Real.exp_pos _).le).mpr ?_
    by_cases hex : ∃ t ≤ n,
        l * (1 + δ₁) ≤ (inducedDeg G (pinnedSampledSeq A l P p w other t) w : ℝ)
    · -- `critHighSet w other` has `d_{critHighSet}(w) ≥ l * (1 + δ₁)`.
      set Hc := critHighSet G A l P p (l * (1 + δ₁)) w other
      have hd_Hc : l * (1 + δ₁) ≤ (inducedDeg G Hc w : ℝ) := by
        obtain ⟨t₀, ht₀, hdeg₀⟩ := hex
        dsimp only [Hc]
        unfold critHighSet
        dsimp only
        split_ifs with hne_ts
        · exact (Finset.mem_filter.mp (Finset.max'_mem _ hne_ts)).2
        · exfalso
          exact hne_ts ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdeg₀⟩⟩
      have hsub :
          (fun sw ↦ Function.update other w sw) ⁻¹'
            {s | badHighEvent G A l P p (l * (1 + δ₁)) w s} ⊆
          {sw : Fin (sampleCount A l P p w) → Fin n |
            (sampledInCount sw Hc : ℝ) <
              l * (sampleCount A l P p w : ℝ) / (G.degree w : ℝ)} := by
        intro sw hsw
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, badHighEvent, critHighSet_update_eq,
          Function.update_self, keepThreshold, not_le] at hsw ⊢
        rw [← hA.degQuery_eq_degree w]
        exact hsw.2
      have hv_pmf : vertexIterPMF A l P p hl w =
          vertexSamplePMF A w (sampleCount A l P p w) hdeg := by
        unfold vertexIterPMF
        split_ifs
        rfl
      rw [hv_pmf]
      refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)).trans ?_
      have hk : p * (G.degree w : ℝ) ≤ (sampleCount A l P p w : ℝ) := by
        rw [← hA.degQuery_eq_degree w]
        exact mul_degQuery_le_sampleCount hw
      exact chernoff_lower_tail hA hdeg hl hδ₁ hk hd_Hc
    · -- Empty event: probability is 0 ≤ exp(...).
      have hempty : (fun sw ↦ Function.update other w sw) ⁻¹'
          {s | badHighEvent G A l P p (l * (1 + δ₁)) w s} = ∅ := by
        ext sw
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, badHighEvent, pinnedSampledSeq_update_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h hex
      rw [hempty]
      simp [(Real.exp_pos _).le]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal

/-- Per-vertex failure probability bound for `badLowEvent` via `w`-pinning and Chernoff upper
tail. -/
private theorem prob_badLowEvent_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {A : IncidenceListGraph n} (hA : A.Represents G)
    {l : ℝ} {P : Finset (Fin n)} {p δ₂ : ℝ} (hl : 0 < l) (hδ₂ : 0 < δ₂)
    {w : Fin n} (hw : w ∈ activeVerts A l P) :
    ((iterSamplePMF A l P p hl).toOuterMeasure
        {s | badLowEvent G A l P p (l / (1 + δ₂)) w s}).toReal ≤
      Real.exp (-(δ₂ ^ 2 * l * p / ((1 + δ₂) * (2 + δ₂)))) := by
  have hdeg : 0 < A.degQuery w := degQuery_pos_of_mem_activeVerts hl hw
  let dummy : Fin (sampleCount A l P p w) → Fin n := fun _ ↦ w
  rw [iterSamplePMF, pi_eq_bind_update_other (vertexIterPMF A l P p hl) w dummy]
  have hle_enn :
      ((Cslib.Probability.PMF.pi (Function.update (vertexIterPMF A l P p hl) w
          (_root_.PMF.pure dummy))).bind fun other ↦
        (vertexIterPMF A l P p hl w).map fun sw ↦ Function.update other w sw).toOuterMeasure
        {s | badLowEvent G A l P p (l / (1 + δ₂)) w s} ≤
      ENNReal.ofReal (Real.exp (-(δ₂ ^ 2 * l * p / ((1 + δ₂) * (2 + δ₂))))) := by
    refine toOuterMeasure_bind_le _ _ _ fun other ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (Real.exp_pos _).le).mpr ?_
    by_cases hex : ∃ t ≤ n,
        (inducedDeg G (pinnedSampledSeq A l P p w other t) w : ℝ) < l / (1 + δ₂)
    · set Hc := critLowSet G A l P p (l / (1 + δ₂)) w other
      have hd_Hc : (inducedDeg G Hc w : ℝ) < l / (1 + δ₂) := by
        obtain ⟨t₀, ht₀, hdeg₀⟩ := hex
        dsimp only [Hc]
        unfold critLowSet
        dsimp only
        split_ifs with hne_ts
        · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne_ts)).2
        · exfalso
          exact hne_ts ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdeg₀⟩⟩
      have hsub :
          (fun sw ↦ Function.update other w sw) ⁻¹'
            {s | badLowEvent G A l P p (l / (1 + δ₂)) w s} ⊆
          {sw : Fin (sampleCount A l P p w) → Fin n |
            l * (sampleCount A l P p w : ℝ) / (G.degree w : ℝ) ≤
              (sampledInCount sw Hc : ℝ)} := by
        intro sw hsw
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, badLowEvent, critLowSet_update_eq,
          Function.update_self, keepThreshold] at hsw ⊢
        rw [← hA.degQuery_eq_degree w]
        exact hsw.2
      have hv_pmf : vertexIterPMF A l P p hl w =
          vertexSamplePMF A w (sampleCount A l P p w) hdeg := by
        unfold vertexIterPMF
        split_ifs
        rfl
      rw [hv_pmf]
      refine (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)).trans ?_
      have hk : p * (G.degree w : ℝ) ≤ (sampleCount A l P p w : ℝ) := by
        rw [← hA.degQuery_eq_degree w]
        exact mul_degQuery_le_sampleCount hw
      exact chernoff_upper_tail hA hdeg hl hδ₂ hk hd_Hc
    · have hempty : (fun sw ↦ Function.update other w sw) ⁻¹'
          {s | badLowEvent G A l P p (l / (1 + δ₂)) w s} = ∅ := by
        ext sw
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, badLowEvent, pinnedSampledSeq_update_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h hex
      rw [hempty]
      simp [(Real.exp_pos _).le]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal

/-- **Single-iteration probability bound (core of Lemmas `lem:probbounds` and
`lem:preconditionsproof`, `main.tex:284-329`)**: for `0 < ε₁ ≤ 1`, `0 < l`, and `0 ≤ p`,
`sampledPeelSeq` fails to satisfy `SatisfiesPeelingConditions G P (l*(1+ε₁)) (l/(1+(3/2)*ε₁))`
with probability at most `2 * n * exp(-(ε₁^2 * l * p) / (2 * (1 + ε₁)))`. -/
theorem prob_not_satisfiesPeelingConditions_le {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : IncidenceListGraph n} (hA : A.Represents G)
    {l : ℝ} {P : Finset (Fin n)} {p ε₁ : ℝ} (hl : 0 < l) (hp : 0 ≤ p)
    (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) :
    ((iterSamplePMF A l P p hl).toOuterMeasure
        {s | ¬ SatisfiesPeelingConditions G P (l * (1 + ε₁)) (l / (1 + (3 / 2 : ℝ) * ε₁))
          (sampledPeelSeq A l P p s)}).toReal ≤
      2 * (n : ℝ) * Real.exp (-(ε₁ ^ 2 * (l * p) / (2 * (1 + ε₁)))) := by
  set μ := iterSamplePMF A l P p hl
  set d₁ := l * (1 + ε₁)
  set d₂ := l / (1 + (3 / 2 : ℝ) * ε₁)
  have hld₁ : l ≤ d₁ := by dsimp only [d₁]; nlinarith
  have hsub :
      {s | ¬ SatisfiesPeelingConditions G P d₁ d₂ (sampledPeelSeq A l P p s)} ⊆
      ⋃ w ∈ activeVerts A l P,
        ({s | badHighEvent G A l P p d₁ w s} ∪ {s | badLowEvent G A l P p d₂ w s}) := by
    intro s hs
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hnot
    exact hs (satisfiesPeelingConditions_of_not_bad hA hld₁
      (fun w hw ↦ (hnot w hw).1) (fun w hw ↦ (hnot w hw).2))
  have hunion_enn :
      μ.toOuterMeasure {s | ¬ SatisfiesPeelingConditions G P d₁ d₂ (sampledPeelSeq A l P p s)} ≤
        ∑ w ∈ activeVerts A l P,
          (μ.toOuterMeasure {s | badHighEvent G A l P p d₁ w s} +
            μ.toOuterMeasure {s | badLowEvent G A l P p d₂ w s}) := by
    refine (MeasureTheory.measure_mono hsub).trans ?_
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
    exact Finset.sum_le_sum fun w _ ↦ MeasureTheory.measure_union_le _ _
  have hfin : ∑ w ∈ activeVerts A l P,
      (μ.toOuterMeasure {s | badHighEvent G A l P p d₁ w s} +
        μ.toOuterMeasure {s | badLowEvent G A l P p d₂ w s}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩
  have hreal := ENNReal.toReal_mono hfin hunion_enn
  rw [ENNReal.toReal_sum fun _ _ ↦
    ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩] at hreal
  refine hreal.trans ?_
  calc ∑ w ∈ activeVerts A l P,
          (μ.toOuterMeasure {s | badHighEvent G A l P p d₁ w s} +
            μ.toOuterMeasure {s | badLowEvent G A l P p d₂ w s}).toReal
      ≤ ∑ _w ∈ activeVerts A l P,
          (2 * Real.exp (-(ε₁ ^ 2 * (l * p) / (2 * (1 + ε₁))))) := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)]
        have hδ₂ : (0 : ℝ) < (3 / 2 : ℝ) * ε₁ := by linarith
        have h1 := prob_badHighEvent_le (p := p) hA hl hε₁0 hw
        have h2 := prob_badLowEvent_le (p := p) hA hl hδ₂ hw
        have hcmp := exp_upper_tail_le_lower_tail hε₁0 hε₁1 (mul_nonneg hl.le hp)
        have h1' : (μ.toOuterMeasure {s | badHighEvent G A l P p d₁ w s}).toReal ≤
            Real.exp (-(ε₁ ^ 2 * (l * p) / (2 * (1 + ε₁)))) := by
          simpa only [mul_assoc] using h1
        have h2' : (μ.toOuterMeasure {s | badLowEvent G A l P p d₂ w s}).toReal ≤
            Real.exp (-(ε₁ ^ 2 * (l * p) / (2 * (1 + ε₁)))) := by
          have h2a : (μ.toOuterMeasure {s | badLowEvent G A l P p d₂ w s}).toReal ≤
              Real.exp (-(((3 / 2 : ℝ) * ε₁) ^ 2 * (l * p) /
                ((1 + (3 / 2 : ℝ) * ε₁) * (2 + (3 / 2 : ℝ) * ε₁)))) := by
            simpa only [mul_assoc] using h2
          exact h2a.trans hcmp
        linarith
    _ = (#(activeVerts A l P) : ℝ) * (2 * Real.exp (-(ε₁ ^ 2 * (l * p) / (2 * (1 + ε₁))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (2 * Real.exp (-(ε₁ ^ 2 * (l * p) / (2 * (1 + ε₁))))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : #(activeVerts A l P) ≤ n := (Finset.card_le_univ _).trans (by simp)
        exact_mod_cast hcard
    _ = 2 * (n : ℝ) * Real.exp (-(ε₁ ^ 2 * (l * p) / (2 * (1 + ε₁)))) := by ring

end PinningCoupling

end Papers.arxiv_2211_04627

