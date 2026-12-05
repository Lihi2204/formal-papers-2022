module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lion, Farhad Arbab, Carolyn
   Talcott, "A Formal Framework for Distributed Cyber-Physical Systems", arXiv:2207.01048,
   https://arxiv.org/abs/2207.01048. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.SetNotation
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Timed-Event Streams (TES)

Formalization of Timed-Event Streams (TESs), containment, silent-observation insertion, and
interleaving union from Section 2 (`main.tex:98-102, 207-210, 284, 451`) of Benjamin Lion,
Farhad Arbab, and Carolyn Talcott, *A Formal Framework for Distributed Cyber-Physical Systems*
(`arXiv:2207.01048`).

## Main definitions

- `PosReal`: positive real timestamps `ℝ₊ = { t : ℝ // 0 < t }`.
- `TES`: timed-event streams over an ambient event universe `𝔼`, built on `Cslib.ωSequence`,
  with strictly increasing non-Zeno timestamps.
- `TES.deriv`, `TES.dom`, `TES.atTime`, `TES.over`: stream derivative `σ'`, observable timestamp
  domain `dom(σ)`, timestamp lookup `σ(t)`, and the set `TES(E)` of streams over an interface `E`.
- `TES.Contained`: pointwise TES containment `σ ≤ τ` (`main.tex:207-210`, Definition 3).
- `TES.union`: interleaving union `σ ∪ τ` (`main.tex:284`, Example 4).
- `TES.insertSilentAfter`, `TES.insertSilentHead`: insertion of a single silent observation
  `(∅, t)` at a fresh timestamp.

## Main results

- `TES.ext_dom_atTime`: a TES is uniquely determined by its timestamp domain and time-indexed
  observables.
- `TES.containmentPartialOrder`: TES containment forms a partial order.
- `TES.dom_union`, `TES.atTime_union`, `TES.union_comm`, `TES.union_assoc`, `TES.union_self`:
  exact specification and semilattice laws for `TES.union`.
-/

public section

namespace Papers.arxiv_2207_01048

universe u

/-- Positive real numbers `ℝ₊ = { t : ℝ // 0 < t }`, used as timestamps in Timed-Event Streams
(`main.tex:29, 98`). -/
abbrev PosReal : Type := Set.Ioi (0 : ℝ)

/-- Construct a positive real timestamp from a real number and a positivity proof. -/
@[expose]
def PosReal.mk' (x : ℝ) (hx : 0 < x) : PosReal := ⟨x, hx⟩

/-- A Timed-Event Stream (TES) over an ambient universe of events `𝔼` (`main.tex:98-102`).
Its `i`-th observation is `(obs i, time i)`, where timestamps are strictly increasing and
non-Zeno. -/
@[ext]
structure TES (𝔼 : Type u) where
  /-- The infinite sequence of observables (`pr₁(σ) ∈ 𝒫(𝔼)^ω`). -/
  obs : Cslib.ωSequence (Set 𝔼)
  /-- The infinite sequence of positive real timestamps (`pr₂(σ) ∈ ℝ₊^ω`). -/
  time : Cslib.ωSequence PosReal
  /-- Consecutive timestamps are strictly increasing (`t_i < t_{i+1}`). -/
  strictMono_time : StrictMono time
  /-- Non-Zeno property: for every `t ∈ ℝ₊`, there exists `i ∈ ℕ` with `t < t_i`. -/
  nonZeno : ∀ t : PosReal, ∃ i : ℕ, t < time i

namespace TES

variable {𝔼 : Type u}

/-- The `i`-th observation `(O_i, t_i)` of a TES (`main.tex:98`). -/
def get (σ : TES 𝔼) (i : ℕ) : Set 𝔼 × PosReal :=
  (σ.obs i, σ.time i)

/-- First projection `pr₁(σ) ∈ 𝒫(𝔼)^ω` (`main.tex:101`). -/
abbrev pr₁ (σ : TES 𝔼) : Cslib.ωSequence (Set 𝔼) := σ.obs

/-- Second projection `pr₂(σ) ∈ ℝ₊^ω` (`main.tex:101`). -/
abbrev pr₂ (σ : TES 𝔼) : Cslib.ωSequence PosReal := σ.time

/-- Stream derivative `σ'` satisfying `σ'(i) = σ(i + 1)` (`main.tex:100`). -/
def deriv (σ : TES 𝔼) : TES 𝔼 where
  obs := σ.obs.tail
  time := σ.time.tail
  strictMono_time := fun _ _ h => σ.strictMono_time (Nat.succ_lt_succ h)
  nonZeno t := by
    obtain ⟨i, hi⟩ := σ.nonZeno t
    refine ⟨i, lt_trans hi ?_⟩
    exact σ.strictMono_time (Nat.lt_succ_self i)

@[simp]
theorem deriv_obs (σ : TES 𝔼) (i : ℕ) : σ.deriv.obs i = σ.obs (i + 1) := by rfl

@[simp]
theorem deriv_time (σ : TES 𝔼) (i : ℕ) : σ.deriv.time i = σ.time (i + 1) := by rfl

/-- Observable timestamp domain `dom(σ) = { t ∈ ℝ₊ | ∃ i, pr₂(σ)(i) = t }` (`main.tex:102`). -/
def dom (σ : TES 𝔼) : Set PosReal :=
  Set.range σ.time

/-- Membership in `dom(σ)` means `t` occurs as `σ.time i` for some `i`. -/
theorem mem_dom_iff {σ : TES 𝔼} {t : PosReal} : t ∈ σ.dom ↔ ∃ i : ℕ, σ.time i = t := by
  rfl

@[simp]
theorem time_mem_dom (σ : TES 𝔼) (i : ℕ) : σ.time i ∈ σ.dom :=
  ⟨i, rfl⟩

/-- Time-indexed observable `σ(t)`: equals `O` if `σ(i) = (O, t)` for some `i`, and `∅` otherwise
(`main.tex:102`). -/
noncomputable def atTime (σ : TES 𝔼) (t : PosReal) : Set 𝔼 :=
  let _ := Classical.dec (∃ i : ℕ, σ.time i = t)
  if h : ∃ i : ℕ, σ.time i = t then σ.obs h.choose else ∅

@[simp]
theorem atTime_time (σ : TES 𝔼) (i : ℕ) : σ.atTime (σ.time i) = σ.obs i := by
  classical
  have h : ∃ j : ℕ, σ.time j = σ.time i := ⟨i, rfl⟩
  simp only [atTime, h, ↓reduceDIte]
  congr 1
  exact σ.strictMono_time.injective h.choose_spec

theorem atTime_of_not_mem_dom {σ : TES 𝔼} {t : PosReal} (ht : t ∉ σ.dom) :
    σ.atTime t = ∅ := by
  classical
  have h : ¬ ∃ i : ℕ, σ.time i = t := ht
  simp only [atTime, h, ↓reduceDIte]

/-- The set `TES(E)` of all TESs whose observables are subsets of `E` (`main.tex:98, 106`). -/
def over (E : Set 𝔼) : Set (TES 𝔼) :=
  { σ | ∀ i : ℕ, σ.obs i ⊆ E }

theorem mem_over_iff {E : Set 𝔼} {σ : TES 𝔼} : σ ∈ over E ↔ ∀ i : ℕ, σ.obs i ⊆ E := by
  rfl

theorem mem_over_iff_atTime {E : Set 𝔼} {σ : TES 𝔼} :
    σ ∈ over E ↔ ∀ t : PosReal, σ.atTime t ⊆ E := by
  constructor
  · intro h t
    by_cases ht : t ∈ σ.dom
    · obtain ⟨i, rfl⟩ := ht
      rw [atTime_time]
      exact h i
    · rw [atTime_of_not_mem_dom ht]
      exact Set.empty_subset E
  · intro h i
    simpa only [atTime_time] using h (σ.time i)

theorem over_mono {E₁ E₂ : Set 𝔼} (h : E₁ ⊆ E₂) : over E₁ ⊆ over E₂ :=
  fun _ hσ i => (hσ i).trans h

theorem atTime_subset_of_mem_over {E : Set 𝔼} {σ : TES 𝔼} (hσ : σ ∈ over E) (t : PosReal) :
    σ.atTime t ⊆ E :=
  mem_over_iff_atTime.mp hσ t

/-- Two strictly increasing functions `ℕ → α` with the same range are equal. -/
private theorem eq_of_strictMono_range_eq {α : Type*} [LinearOrder α] {f g : ℕ → α}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hfg : f n ∈ Set.range g := hr ▸ ⟨n, rfl⟩
    have hgf : g n ∈ Set.range f := hr.symm ▸ ⟨n, rfl⟩
    obtain ⟨j, hj⟩ := hfg
    obtain ⟨k, hk⟩ := hgf
    have hnj : n ≤ j := by
      by_contra hlt
      have hlt' : j < n := Nat.lt_of_not_ge hlt
      have hEq : f j = g j := ih j hlt'
      have : f j = f n := hEq.trans hj
      exact (Nat.ne_of_lt hlt') (hf.injective this)
    have hnk : n ≤ k := by
      by_contra hlt
      have hlt' : k < n := Nat.lt_of_not_ge hlt
      have hEq : f k = g k := ih k hlt'
      have : g k = g n := hEq.symm.trans hk
      exact (Nat.ne_of_lt hlt') (hg.injective this)
    have h1 : g n ≤ f n := hj ▸ hg.monotone hnj
    have h2 : f n ≤ g n := hk ▸ hf.monotone hnk
    exact le_antisymm h2 h1

/-- Two TESs with the same timestamp domain have identical timestamp streams. -/
theorem time_eq_of_dom_eq {σ τ : TES 𝔼} (hdom : σ.dom = τ.dom) : σ.time = τ.time := by
  apply Cslib.ωSequence.ext
  intro n
  have h := eq_of_strictMono_range_eq σ.strictMono_time τ.strictMono_time hdom
  exact congrFun h n

/-- Two TESs with identical timestamp streams have the same timestamp domain. -/
theorem dom_eq_of_time_eq {σ τ : TES 𝔼} (htime : σ.time = τ.time) : σ.dom = τ.dom := by
  simp only [dom, htime]

/-- Extensionality for TESs via timestamp domain `dom(σ)` and time-indexed observables `σ(t)`. -/
theorem ext_dom_atTime {σ τ : TES 𝔼} (hdom : σ.dom = τ.dom)
    (hat : ∀ t : PosReal, σ.atTime t = τ.atTime t) : σ = τ := by
  have htime : σ.time = τ.time := time_eq_of_dom_eq hdom
  apply TES.ext
  · apply Cslib.ωSequence.ext
    intro n
    rw [← atTime_time σ n, ← atTime_time τ n, hat, htime]
  · exact htime

/-- Pointwise containment of TESs (`main.tex:207-210`, Definition 3): `σ ≤ τ` iff
`∀ i, pr₁(σ)(i) ⊆ pr₁(τ)(i)` and `pr₂(σ) = pr₂(τ)`. -/
def Contained (σ τ : TES 𝔼) : Prop :=
  (∀ i : ℕ, σ.obs i ⊆ τ.obs i) ∧ σ.time = τ.time

theorem contained_iff {σ τ : TES 𝔼} :
    σ.Contained τ ↔ (∀ i : ℕ, σ.obs i ⊆ τ.obs i) ∧ σ.time = τ.time := by
  rfl

theorem contained_refl (σ : TES 𝔼) : σ.Contained σ :=
  ⟨fun _ => Set.Subset.rfl, rfl⟩

theorem contained_trans {σ τ δ : TES 𝔼} (h₁ : σ.Contained τ) (h₂ : τ.Contained δ) :
    σ.Contained δ :=
  ⟨fun i => (h₁.1 i).trans (h₂.1 i), h₁.2.trans h₂.2⟩

theorem contained_antisymm {σ τ : TES 𝔼} (h₁ : σ.Contained τ) (h₂ : τ.Contained σ) :
    σ = τ := by
  apply TES.ext
  · apply Cslib.ωSequence.ext
    intro n
    exact Set.Subset.antisymm (h₁.1 n) (h₂.1 n)
  · exact h₁.2

/-- Containment defines a partial order on `TES 𝔼`. -/
@[instance_reducible]
def containmentPartialOrder (𝔼 : Type u) : PartialOrder (TES 𝔼) where
  le := Contained
  le_refl := contained_refl
  le_trans _ _ _ := contained_trans
  le_antisymm _ _ := contained_antisymm

/-! ### Construction of the interleaving union `σ ∪ τ` (`main.tex:284`, Example 4) -/

/-- State advancement for merging two strictly increasing timestamp streams. -/
private noncomputable def mergeStep (σ τ : TES 𝔼) (p : ℕ × ℕ) : ℕ × ℕ :=
  if σ.time p.1 < τ.time p.2 then (p.1 + 1, p.2)
  else if τ.time p.2 < σ.time p.1 then (p.1, p.2 + 1)
  else (p.1 + 1, p.2 + 1)

/-- Index pair `(i_n, j_n)` at step `n` when merging `σ` and `τ`. -/
private noncomputable def mergeIdx (σ τ : TES 𝔼) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => mergeStep σ τ (mergeIdx σ τ n)

/-- Timestamp produced at step `n` of the merge of `σ` and `τ`. -/
private noncomputable def mergeTime (σ τ : TES 𝔼) (n : ℕ) : PosReal :=
  min (σ.time (mergeIdx σ τ n).1) (τ.time (mergeIdx σ τ n).2)

/-- Observable produced at step `n` of the merge of `σ` and `τ`. -/
private noncomputable def mergeObs (σ τ : TES 𝔼) (n : ℕ) : Set 𝔼 :=
  let p := mergeIdx σ τ n
  if σ.time p.1 < τ.time p.2 then σ.obs p.1
  else if τ.time p.2 < σ.time p.1 then τ.obs p.2
  else σ.obs p.1 ∪ τ.obs p.2

private theorem mergeTime_lt_succ (σ τ : TES 𝔼) (n : ℕ) :
    mergeTime σ τ n < mergeTime σ τ (n + 1) := by
  simp only [mergeTime, mergeIdx, mergeStep]
  set p := mergeIdx σ τ n
  by_cases h1 : σ.time p.1 < τ.time p.2
  · simp only [h1, ↓reduceIte, min_eq_left (le_of_lt h1)]
    exact lt_min (σ.strictMono_time (Nat.lt_succ_self p.1)) h1
  · by_cases h2 : τ.time p.2 < σ.time p.1
    · simp only [h1, h2, ↓reduceIte, min_eq_right (le_of_lt h2)]
      exact lt_min h2 (τ.strictMono_time (Nat.lt_succ_self p.2))
    · have heq : σ.time p.1 = τ.time p.2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      simp only [h1, h2, ↓reduceIte]
      rw [heq, min_self]
      refine lt_min ?_ (τ.strictMono_time (Nat.lt_succ_self p.2))
      rw [← heq]
      exact σ.strictMono_time (Nat.lt_succ_self p.1)

private theorem mergeTime_strictMono (σ τ : TES 𝔼) : StrictMono (mergeTime σ τ) :=
  strictMono_nat_of_lt_succ (mergeTime_lt_succ σ τ)

private theorem mergeIdx_sum_ge (σ τ : TES 𝔼) (n : ℕ) :
    n ≤ (mergeIdx σ τ n).1 + (mergeIdx σ τ n).2 := by
  induction n with
  | zero => simp [mergeIdx]
  | succ n ih =>
    simp only [mergeIdx, mergeStep]
    split_ifs <;> omega

private theorem mergeIdx_le_of_mergeTime_le (σ τ : TES 𝔼) {I J : ℕ} {t : PosReal}
    (hI : t < σ.time I) (hJ : t < τ.time J) :
    ∀ n : ℕ, mergeTime σ τ n ≤ t →
      (mergeIdx σ τ n).1 ≤ I ∧ (mergeIdx σ τ n).2 ≤ J := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [mergeIdx]
  | succ n ih =>
    intro hle
    have hprev : mergeTime σ τ n ≤ t :=
      le_trans (le_of_lt (mergeTime_lt_succ σ τ n)) hle
    obtain ⟨hi, hj⟩ := ih hprev
    simp only [mergeIdx, mergeStep]
    set p := mergeIdx σ τ n with hp_def
    have hprev' : min (σ.time p.1) (τ.time p.2) ≤ t := by
      simpa only [mergeTime, ← hp_def] using hprev
    by_cases h1 : σ.time p.1 < τ.time p.2
    · simp only [h1, ↓reduceIte]
      have hp1 : σ.time p.1 ≤ t := by
        rwa [min_eq_left (le_of_lt h1)] at hprev'
      have hltI : p.1 < I := by
        by_contra hge
        exact not_lt_of_ge hp1 (lt_of_lt_of_le hI (σ.strictMono_time.monotone (not_lt.mp hge)))
      exact ⟨hltI, hj⟩
    · by_cases h2 : τ.time p.2 < σ.time p.1
      · simp only [h1, h2, ↓reduceIte]
        have hp2 : τ.time p.2 ≤ t := by
          rwa [min_eq_right (le_of_lt h2)] at hprev'
        have hltJ : p.2 < J := by
          by_contra hge
          exact not_lt_of_ge hp2 (lt_of_lt_of_le hJ (τ.strictMono_time.monotone (not_lt.mp hge)))
        exact ⟨hi, hltJ⟩
      · simp only [h1, h2, ↓reduceIte]
        have heq : σ.time p.1 = τ.time p.2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        have hp1 : σ.time p.1 ≤ t := by
          rwa [heq, min_self, ← heq] at hprev'
        have hp2 : τ.time p.2 ≤ t := heq ▸ hp1
        have hltI : p.1 < I := by
          by_contra hge
          exact not_lt_of_ge hp1 (lt_of_lt_of_le hI (σ.strictMono_time.monotone (not_lt.mp hge)))
        have hltJ : p.2 < J := by
          by_contra hge
          exact not_lt_of_ge hp2 (lt_of_lt_of_le hJ (τ.strictMono_time.monotone (not_lt.mp hge)))
        exact ⟨hltI, hltJ⟩

private theorem mergeTime_nonZeno (σ τ : TES 𝔼) (t : PosReal) :
    ∃ n : ℕ, t < mergeTime σ τ n := by
  obtain ⟨I, hI⟩ := σ.nonZeno t
  obtain ⟨J, hJ⟩ := τ.nonZeno t
  refine ⟨I + J, ?_⟩
  by_contra hle
  have hle' : mergeTime σ τ (I + J) ≤ t := not_lt.mp hle
  obtain ⟨hi, hj⟩ := mergeIdx_le_of_mergeTime_le σ τ hI hJ (I + J) hle'
  have hsum := mergeIdx_sum_ge σ τ (I + J)
  have hEqI : (mergeIdx σ τ (I + J)).1 = I := by omega
  have hEqJ : (mergeIdx σ τ (I + J)).2 = J := by omega
  have hgt : t < mergeTime σ τ (I + J) := by
    simp only [mergeTime, hEqI, hEqJ]
    exact lt_min hI hJ
  exact not_lt_of_ge hle' hgt

private theorem mergeIdx_fst_step (σ τ : TES 𝔼) (n : ℕ) :
    (mergeIdx σ τ (n + 1)).1 = (mergeIdx σ τ n).1 ∨
      (mergeIdx σ τ (n + 1)).1 = (mergeIdx σ τ n).1 + 1 := by
  simp only [mergeIdx, mergeStep]
  split_ifs <;> simp

private theorem mergeIdx_snd_step (σ τ : TES 𝔼) (n : ℕ) :
    (mergeIdx σ τ (n + 1)).2 = (mergeIdx σ τ n).2 ∨
      (mergeIdx σ τ (n + 1)).2 = (mergeIdx σ τ n).2 + 1 := by
  simp only [mergeIdx, mergeStep]
  split_ifs <;> simp

private theorem mergeIdx_fst_unbounded (σ τ : TES 𝔼) (i : ℕ) :
    ∃ n : ℕ, i < (mergeIdx σ τ n).1 := by
  obtain ⟨n, hn⟩ := mergeTime_nonZeno σ τ (σ.time i)
  refine ⟨n, ?_⟩
  have hlt : σ.time i < σ.time (mergeIdx σ τ n).1 :=
    lt_of_lt_of_le hn (min_le_left _ _)
  by_contra hge
  exact not_lt_of_ge (σ.strictMono_time.monotone (not_lt.mp hge)) hlt

private theorem mergeIdx_snd_unbounded (σ τ : TES 𝔼) (j : ℕ) :
    ∃ n : ℕ, j < (mergeIdx σ τ n).2 := by
  obtain ⟨n, hn⟩ := mergeTime_nonZeno σ τ (τ.time j)
  refine ⟨n, ?_⟩
  have hlt : τ.time j < τ.time (mergeIdx σ τ n).2 :=
    lt_of_lt_of_le hn (min_le_right _ _)
  by_contra hge
  exact not_lt_of_ge (τ.strictMono_time.monotone (not_lt.mp hge)) hlt

/-- Any sequence `f : ℕ → ℕ` starting at `0`, advancing by `0` or `1`, and eventually exceeding `i`,
hits `i` at a last step where `f n = i` and `f (n + 1) = i + 1`. -/
private theorem exists_step_jump {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hstep : ∀ n, f (n + 1) = f n ∨ f (n + 1) = f n + 1)
    {i : ℕ} (hub : ∃ n, i < f n) :
    ∃ n, f n = i ∧ f (n + 1) = i + 1 := by
  classical
  set m := Nat.find hub
  have hm_gt : i < f m := Nat.find_spec hub
  have hm_pos : 0 < m := by
    by_contra hm0
    have hEq : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hEq, h0] at hm_gt
    exact Nat.not_lt_zero i hm_gt
  have hm_pred_le : f (m - 1) ≤ i :=
    not_lt.mp (Nat.find_min hub (Nat.sub_lt hm_pos Nat.one_pos))
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  rcases hstep (m - 1) with hstay | hinc
  · rw [hm_eq] at hstay
    omega
  · rw [hm_eq] at hinc
    refine ⟨m - 1, ?_, ?_⟩
    · omega
    · rw [hm_eq]; omega

private theorem mergeIdx_fst_hits (σ τ : TES 𝔼) (i : ℕ) :
    ∃ n : ℕ, (mergeIdx σ τ n).1 = i ∧ mergeTime σ τ n = σ.time i := by
  obtain ⟨n, hn1, hn2⟩ := exists_step_jump (f := fun k => (mergeIdx σ τ k).1)
    rfl (mergeIdx_fst_step σ τ) (mergeIdx_fst_unbounded σ τ i)
  refine ⟨n, hn1, ?_⟩
  simp only [mergeIdx, mergeStep] at hn2
  have hle : σ.time (mergeIdx σ τ n).1 ≤ τ.time (mergeIdx σ τ n).2 := by
    by_contra hlt
    have hgt : τ.time (mergeIdx σ τ n).2 < σ.time (mergeIdx σ τ n).1 := not_le.mp hlt
    have hnot : ¬ σ.time (mergeIdx σ τ n).1 < τ.time (mergeIdx σ τ n).2 := not_lt_of_gt hgt
    simp only [hnot, hgt, ↓reduceIte] at hn2
    omega
  rw [mergeTime, min_eq_left hle, hn1]

private theorem mergeIdx_snd_hits (σ τ : TES 𝔼) (j : ℕ) :
    ∃ n : ℕ, (mergeIdx σ τ n).2 = j ∧ mergeTime σ τ n = τ.time j := by
  obtain ⟨n, hn1, hn2⟩ := exists_step_jump (f := fun k => (mergeIdx σ τ k).2)
    rfl (mergeIdx_snd_step σ τ) (mergeIdx_snd_unbounded σ τ j)
  refine ⟨n, hn1, ?_⟩
  simp only [mergeIdx, mergeStep] at hn2
  have hle : τ.time (mergeIdx σ τ n).2 ≤ σ.time (mergeIdx σ τ n).1 := by
    by_contra hlt
    have hgt : σ.time (mergeIdx σ τ n).1 < τ.time (mergeIdx σ τ n).2 := not_le.mp hlt
    simp only [hgt, ↓reduceIte] at hn2
    omega
  rw [mergeTime, min_eq_right hle, hn1]

/-- Interleaving union `σ ∪ τ` of two TESs (`main.tex:284`, Example 4):
`dom(σ ∪ τ) = dom(σ) ∪ dom(τ)` and `(σ ∪ τ)(t) = σ(t) ∪ τ(t)`. -/
noncomputable def union (σ τ : TES 𝔼) : TES 𝔼 where
  obs := ⟨mergeObs σ τ⟩
  time := ⟨mergeTime σ τ⟩
  strictMono_time := mergeTime_strictMono σ τ
  nonZeno := mergeTime_nonZeno σ τ

@[simp]
theorem dom_union (σ τ : TES 𝔼) : (σ.union τ).dom = σ.dom ∪ τ.dom := by
  ext t
  constructor
  · rintro ⟨n, rfl⟩
    change mergeTime σ τ n ∈ σ.dom ∪ τ.dom
    simp only [mergeTime]
    rcases le_total (σ.time (mergeIdx σ τ n).1) (τ.time (mergeIdx σ τ n).2) with h | h
    · left; rw [min_eq_left h]; exact ⟨(mergeIdx σ τ n).1, rfl⟩
    · right; rw [min_eq_right h]; exact ⟨(mergeIdx σ τ n).2, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨n, _, hn⟩ := mergeIdx_fst_hits σ τ i
      exact ⟨n, hn⟩
    · obtain ⟨n, _, hn⟩ := mergeIdx_snd_hits σ τ j
      exact ⟨n, hn⟩

private theorem mergeTime_not_mem_other {σ τ : TES 𝔼} {n : ℕ}
    (h : σ.time (mergeIdx σ τ n).1 < τ.time (mergeIdx σ τ n).2) :
    σ.time (mergeIdx σ τ n).1 ∉ τ.dom := by
  rintro ⟨j, hj⟩
  have hltj : j < (mergeIdx σ τ n).2 := by
    by_contra hge
    exact not_lt_of_ge (τ.strictMono_time.monotone (not_lt.mp hge)) (hj.symm ▸ h)
  obtain ⟨m, hm2, hmt⟩ := mergeIdx_snd_hits σ τ j
  have hEq : mergeTime σ τ m = mergeTime σ τ n := by
    rw [hmt, hj, mergeTime, min_eq_left (le_of_lt h)]
  have hmn : m = n := (mergeTime_strictMono σ τ).injective hEq
  rw [hmn] at hm2
  omega

private theorem mergeTime_not_mem_fst {σ τ : TES 𝔼} {n : ℕ}
    (h : τ.time (mergeIdx σ τ n).2 < σ.time (mergeIdx σ τ n).1) :
    τ.time (mergeIdx σ τ n).2 ∉ σ.dom := by
  rintro ⟨i, hi⟩
  have hlti : i < (mergeIdx σ τ n).1 := by
    by_contra hge
    exact not_lt_of_ge (σ.strictMono_time.monotone (not_lt.mp hge)) (hi.symm ▸ h)
  obtain ⟨m, hm1, hmt⟩ := mergeIdx_fst_hits σ τ i
  have hEq : mergeTime σ τ m = mergeTime σ τ n := by
    rw [hmt, hi, mergeTime, min_eq_right (le_of_lt h)]
  have hmn : m = n := (mergeTime_strictMono σ τ).injective hEq
  rw [hmn] at hm1
  omega

@[simp]
theorem atTime_union (σ τ : TES 𝔼) (t : PosReal) :
    (σ.union τ).atTime t = σ.atTime t ∪ τ.atTime t := by
  by_cases ht : t ∈ (σ.union τ).dom
  · obtain ⟨n, rfl⟩ := ht
    rw [atTime_time]
    change mergeObs σ τ n = σ.atTime (mergeTime σ τ n) ∪ τ.atTime (mergeTime σ τ n)
    simp only [mergeObs, mergeTime]
    set p := mergeIdx σ τ n
    by_cases h1 : σ.time p.1 < τ.time p.2
    · have hnot : σ.time p.1 ∉ τ.dom := mergeTime_not_mem_other h1
      simp only [h1, ↓reduceIte, min_eq_left (le_of_lt h1), atTime_time]
      rw [atTime_of_not_mem_dom hnot, Set.union_empty]
    · by_cases h2 : τ.time p.2 < σ.time p.1
      · have hnot : τ.time p.2 ∉ σ.dom := mergeTime_not_mem_fst h2
        simp only [h1, h2, ↓reduceIte, min_eq_right (le_of_lt h2), atTime_time]
        rw [atTime_of_not_mem_dom hnot, Set.empty_union]
      · have heq : σ.time p.1 = τ.time p.2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        simp only [h1, h2, ↓reduceIte]
        rw [min_eq_left (le_of_eq heq), atTime_time, heq, atTime_time]
  · rw [atTime_of_not_mem_dom ht]
    rw [dom_union] at ht
    have h1 : t ∉ σ.dom := fun h => ht (Or.inl h)
    have h2 : t ∉ τ.dom := fun h => ht (Or.inr h)
    rw [atTime_of_not_mem_dom h1, atTime_of_not_mem_dom h2, Set.empty_union]

theorem union_comm (σ τ : TES 𝔼) : σ.union τ = τ.union σ := by
  apply ext_dom_atTime
  · simp [Set.union_comm]
  · intro t; simp [Set.union_comm]

theorem union_assoc (σ τ δ : TES 𝔼) : (σ.union τ).union δ = σ.union (τ.union δ) := by
  apply ext_dom_atTime
  · simp [Set.union_assoc]
  · intro t; simp [Set.union_assoc]

@[simp]
theorem union_self (σ : TES 𝔼) : σ.union σ = σ := by
  apply ext_dom_atTime
  · simp
  · intro t; simp

theorem union_mem_over {E₁ E₂ : Set 𝔼} {σ τ : TES 𝔼}
    (hσ : σ ∈ over E₁) (hτ : τ ∈ over E₂) : σ.union τ ∈ over (E₁ ∪ E₂) := by
  rw [mem_over_iff_atTime]
  intro t
  rw [atTime_union]
  exact Set.union_subset_union (atTime_subset_of_mem_over hσ t) (atTime_subset_of_mem_over hτ t)

/-! ### Periodic and silent-observation TES constructions -/

/-- A positive real timestamp obtained as a positive natural multiple `(k + 1) * T`. -/
def natMulPos (k : ℕ) (T : PosReal) : PosReal :=
  ⟨((k + 1 : ℕ) : ℝ) * T.1, mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) T.2⟩

@[simp]
theorem natMulPos_val (k : ℕ) (T : PosReal) :
    ((natMulPos k T : PosReal) : ℝ) = ((k + 1 : ℕ) : ℝ) * T.1 := by rfl

theorem natMulPos_lt_iff {i j : ℕ} {T : PosReal} :
    natMulPos i T < natMulPos j T ↔ i < j := by
  change ((i + 1 : ℕ) : ℝ) * T.1 < ((j + 1 : ℕ) : ℝ) * T.1 ↔ i < j
  rw [mul_lt_mul_iff_left₀ T.2]
  exact_mod_cast Nat.add_lt_add_iff_right (k := 1)

theorem natMulPos_injective (T : PosReal) : Function.Injective (fun k => natMulPos k T) := by
  intro i j h
  have hv : ((i + 1 : ℕ) : ℝ) * T.1 = ((j + 1 : ℕ) : ℝ) * T.1 := congrArg Subtype.val h
  have hcast : ((i + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) := mul_right_cancel₀ (ne_of_gt T.2) hv
  have hnat : i + 1 = j + 1 := Nat.cast_injective hcast
  omega

/-- Build a TES with observables `f : ℕ → Set 𝔼` at timestamps `(i + 1) * T`. -/
def periodic (f : ℕ → Set 𝔼) (T : PosReal) : TES 𝔼 where
  obs := ⟨f⟩
  time := ⟨fun i => natMulPos i T⟩
  strictMono_time := fun i j hij => by
    change ((i + 1 : ℕ) : ℝ) * T.1 < ((j + 1 : ℕ) : ℝ) * T.1
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ hij)) T.2
  nonZeno t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t.1 / T.1)
    refine ⟨n, ?_⟩
    change t.1 < ((n + 1 : ℕ) : ℝ) * T.1
    have hlt : t.1 < (n : ℝ) * T.1 := (div_lt_iff₀ T.2).mp hn
    have hstep : (n : ℝ) * T.1 < ((n + 1 : ℕ) : ℝ) * T.1 :=
      mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self n) T.2
    exact lt_trans hlt hstep

@[simp]
theorem periodic_obs (f : ℕ → Set 𝔼) (T : PosReal) (i : ℕ) :
    (periodic f T).obs i = f i := by rfl

@[simp]
theorem periodic_time (f : ℕ → Set 𝔼) (T : PosReal) (i : ℕ) :
    (periodic f T).time i = natMulPos i T := by rfl

/-- Constant-observable TES with observable `O` at integer timestamps `1, 2, 3, ...`. -/
def constNat (O : Set 𝔼) : TES 𝔼 :=
  periodic (fun _ => O) ⟨1, zero_lt_one⟩

@[simp]
theorem constNat_obs (O : Set 𝔼) (i : ℕ) : (constNat O).obs i = O := by rfl

@[simp]
theorem constNat_time_val (O : Set 𝔼) (i : ℕ) : ((constNat O).time i : ℝ) = (i + 1 : ℕ) := by
  simp [constNat, periodic, natMulPos]

theorem constNat_time_eq (O₁ O₂ : Set 𝔼) : (constNat O₁).time = (constNat O₂).time := by
  rfl

theorem constNat_dom_eq (O₁ O₂ : Set 𝔼) : (constNat O₁).dom = (constNat O₂).dom := by
  rfl

theorem constNat_mem_over {O E : Set 𝔼} (h : O ⊆ E) : constNat O ∈ over E :=
  fun _ => h

theorem deriv_mem_over {E : Set 𝔼} {σ : TES 𝔼} (hσ : σ ∈ over E) : σ.deriv ∈ over E :=
  fun i => hσ (i + 1)

theorem constNat_atTime_of_mem_dom {O : Set 𝔼} {t : PosReal} (ht : t ∈ (constNat O).dom) :
    (constNat O).atTime t = O := by
  obtain ⟨i, rfl⟩ := ht
  rw [atTime_time, constNat_obs]

theorem constNat_deriv_atTime_of_mem_dom {O : Set 𝔼} {t : PosReal}
    (ht : t ∈ (constNat O).deriv.dom) :
    (constNat O).deriv.atTime t = O := by
  obtain ⟨i, rfl⟩ := ht
  rw [atTime_time, deriv_obs, constNat_obs]

theorem constNat_deriv_dom_eq (O₁ O₂ : Set 𝔼) :
    (constNat O₁).deriv.dom = (constNat O₂).deriv.dom := by
  rfl

theorem constNat_union_constNat (O₁ O₂ : Set 𝔼) :
    (constNat O₁).union (constNat O₂) = constNat (O₁ ∪ O₂) := by
  apply ext_dom_atTime
  · simp [constNat_dom_eq O₁ O₂, constNat_dom_eq O₂ (O₁ ∪ O₂)]
  · intro t
    rw [atTime_union]
    by_cases ht : t ∈ (constNat (O₁ ∪ O₂)).dom
    · have h1 : t ∈ (constNat O₁).dom := (constNat_dom_eq O₁ (O₁ ∪ O₂)).symm ▸ ht
      have h2 : t ∈ (constNat O₂).dom := (constNat_dom_eq O₂ (O₁ ∪ O₂)).symm ▸ ht
      rw [constNat_atTime_of_mem_dom h1, constNat_atTime_of_mem_dom h2,
        constNat_atTime_of_mem_dom ht]
    · have h1 : t ∉ (constNat O₁).dom := fun h => ht ((constNat_dom_eq O₁ (O₁ ∪ O₂)) ▸ h)
      have h2 : t ∉ (constNat O₂).dom := fun h => ht ((constNat_dom_eq O₂ (O₁ ∪ O₂)) ▸ h)
      rw [atTime_of_not_mem_dom h1, atTime_of_not_mem_dom h2, atTime_of_not_mem_dom ht,
        Set.empty_union]

theorem constNat_deriv_union_constNat_deriv (O₁ O₂ : Set 𝔼) :
    (constNat O₁).deriv.union (constNat O₂).deriv = (constNat (O₁ ∪ O₂)).deriv := by
  apply ext_dom_atTime
  · simp [constNat_deriv_dom_eq O₁ O₂, constNat_deriv_dom_eq O₂ (O₁ ∪ O₂)]
  · intro t
    rw [atTime_union]
    by_cases ht : t ∈ (constNat (O₁ ∪ O₂)).deriv.dom
    · have h1 : t ∈ (constNat O₁).deriv.dom := (constNat_deriv_dom_eq O₁ (O₁ ∪ O₂)).symm ▸ ht
      have h2 : t ∈ (constNat O₂).deriv.dom := (constNat_deriv_dom_eq O₂ (O₁ ∪ O₂)).symm ▸ ht
      rw [constNat_deriv_atTime_of_mem_dom h1, constNat_deriv_atTime_of_mem_dom h2,
        constNat_deriv_atTime_of_mem_dom ht]
    · have h1 : t ∉ (constNat O₁).deriv.dom :=
        fun h => ht ((constNat_deriv_dom_eq O₁ (O₁ ∪ O₂)) ▸ h)
      have h2 : t ∉ (constNat O₂).deriv.dom :=
        fun h => ht ((constNat_deriv_dom_eq O₂ (O₁ ∪ O₂)) ▸ h)
      rw [atTime_of_not_mem_dom h1, atTime_of_not_mem_dom h2, atTime_of_not_mem_dom ht,
        Set.empty_union]

/-- A TES consisting of silent observations `(∅, t_i)` with the same timestamps as `σ`. -/
def silentCopy (σ : TES 𝔼) : TES 𝔼 where
  obs := Cslib.ωSequence.const ∅
  time := σ.time
  strictMono_time := σ.strictMono_time
  nonZeno := σ.nonZeno

@[simp]
theorem silentCopy_obs (σ : TES 𝔼) (i : ℕ) : σ.silentCopy.obs i = ∅ := by rfl

@[simp]
theorem silentCopy_time (σ : TES 𝔼) : σ.silentCopy.time = σ.time := by rfl

@[simp]
theorem silentCopy_dom (σ : TES 𝔼) : σ.silentCopy.dom = σ.dom := by rfl

@[simp]
theorem silentCopy_atTime (σ : TES 𝔼) (t : PosReal) : σ.silentCopy.atTime t = ∅ := by
  by_cases ht : t ∈ σ.dom
  · obtain ⟨i, rfl⟩ := ht
    have h : σ.silentCopy.time i = σ.time i := by rfl
    rw [← h, atTime_time, silentCopy_obs]
  · exact atTime_of_not_mem_dom ht

theorem silentCopy_mem_over_empty (σ : TES 𝔼) : σ.silentCopy ∈ over ∅ :=
  fun _ => Set.Subset.rfl

@[simp]
theorem union_silentCopy (σ : TES 𝔼) : σ.union σ.silentCopy = σ := by
  apply ext_dom_atTime
  · simp
  · intro t; simp

/-- Insert a single silent observation `(∅, t)` into `σ` at index `i + 1` where
`σ.time i < t < σ.time (i + 1)` (`main.tex:451`). -/
def insertSilentAfter (σ : TES 𝔼) (i : ℕ) (t : PosReal)
    (h₁ : σ.time i < t) (h₂ : t < σ.time (i + 1)) : TES 𝔼 where
  obs := ⟨fun k => if k ≤ i then σ.obs k else if k = i + 1 then ∅ else σ.obs (k - 1)⟩
  time := ⟨fun k => if k ≤ i then σ.time k else if k = i + 1 then t else σ.time (k - 1)⟩
  strictMono_time := strictMono_nat_of_lt_succ fun k => by
    change (if k ≤ i then σ.time k else if k = i + 1 then t else σ.time (k - 1)) <
      (if k + 1 ≤ i then σ.time (k + 1) else if k + 1 = i + 1 then t else σ.time (k + 1 - 1))
    by_cases hki : k + 1 ≤ i
    · have hk : k ≤ i := Nat.le_of_succ_le hki
      simp only [hk, hki, ↓reduceIte]
      exact σ.strictMono_time (Nat.lt_succ_self k)
    · by_cases hkeq : k = i
      · subst hkeq
        simp only [le_refl, hki, ↓reduceIte]
        exact h₁
      · by_cases hk1 : k = i + 1
        · subst hk1
          have h1 : ¬ (i + 1 ≤ i) := by omega
          have h2 : ¬ (i + 1 + 1 ≤ i) := by omega
          have h3 : ¬ (i + 1 + 1 = i + 1) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          simpa using h₂
        · have h1 : ¬ (k ≤ i) := by omega
          have h2 : ¬ (k + 1 = i + 1) := by omega
          simp only [h1, hk1, hki, h2, ↓reduceIte]
          have hlt : k - 1 < k := by omega
          simpa using σ.strictMono_time hlt
  nonZeno s := by
    obtain ⟨k, hk⟩ := σ.nonZeno s
    refine ⟨k + 1, ?_⟩
    change s < (if k + 1 ≤ i then σ.time (k + 1)
      else if k + 1 = i + 1 then t else σ.time (k + 1 - 1))
    by_cases h1 : k + 1 ≤ i
    · simp only [h1, ↓reduceIte]
      exact lt_trans hk (σ.strictMono_time (Nat.lt_succ_self k))
    · by_cases h2 : k + 1 = i + 1
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        have : k = i := by omega
        subst this
        exact lt_trans hk h₁
      · simp only [h1, h2, ↓reduceIte]
        simpa using hk

/-- Insert a single silent observation `(∅, t)` before `σ.time 0` (`t < σ.time 0`). -/
def insertSilentHead (σ : TES 𝔼) (t : PosReal) (ht : t < σ.time 0) : TES 𝔼 where
  obs := Cslib.ωSequence.cons ∅ σ.obs
  time := Cslib.ωSequence.cons t σ.time
  strictMono_time := strictMono_nat_of_lt_succ fun k => by
    cases k with
    | zero => exact ht
    | succ k => exact σ.strictMono_time (Nat.lt_succ_self k)
  nonZeno s := by
    obtain ⟨k, hk⟩ := σ.nonZeno s
    exact ⟨k + 1, hk⟩

theorem dom_insertSilentAfter (σ : TES 𝔼) (i : ℕ) (t : PosReal)
    (h₁ : σ.time i < t) (h₂ : t < σ.time (i + 1)) :
    (σ.insertSilentAfter i t h₁ h₂).dom = insert t σ.dom := by
  ext s
  constructor
  · rintro ⟨k, rfl⟩
    change (if k ≤ i then σ.time k else if k = i + 1 then t else σ.time (k - 1)) ∈ insert t σ.dom
    split_ifs
    · exact Or.inr ⟨k, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k - 1, rfl⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · refine ⟨i + 1, ?_⟩
      change (if i + 1 ≤ i then _ else if i + 1 = i + 1 then s else _) = s
      simp
    · by_cases hk : k ≤ i
      · refine ⟨k, ?_⟩
        change (if k ≤ i then σ.time k else _) = σ.time k
        simp only [hk, ↓reduceIte]
      · refine ⟨k + 1, ?_⟩
        change (if k + 1 ≤ i then _ else if k + 1 = i + 1 then t else σ.time (k + 1 - 1)) =
          σ.time k
        have hnot1 : ¬ k + 1 ≤ i := by omega
        have hnot2 : ¬ k + 1 = i + 1 := by omega
        simp only [hnot1, hnot2, ↓reduceIte, Nat.add_sub_cancel]

theorem atTime_insertSilentAfter (σ : TES 𝔼) (i : ℕ) (t : PosReal)
    (h₁ : σ.time i < t) (h₂ : t < σ.time (i + 1)) (s : PosReal) :
    (σ.insertSilentAfter i t h₁ h₂).atTime s = σ.atTime s := by
  by_cases hs : s ∈ (σ.insertSilentAfter i t h₁ h₂).dom
  · obtain ⟨k, rfl⟩ := hs
    rw [atTime_time]
    change (if k ≤ i then σ.obs k else if k = i + 1 then ∅ else σ.obs (k - 1)) =
      σ.atTime (if k ≤ i then σ.time k else if k = i + 1 then t else σ.time (k - 1))
    by_cases hk : k ≤ i
    · simp only [hk, ↓reduceIte, atTime_time]
    · by_cases hk1 : k = i + 1
      · simp only [hk, ↓reduceIte]
        simp only [hk1, ↓reduceIte]
        have htnot : t ∉ σ.dom := by
          rintro ⟨j, hj⟩
          by_cases hji : j ≤ i
          · exact not_lt_of_ge (σ.strictMono_time.monotone hji) (hj ▸ h₁)
          · have hij : i + 1 ≤ j := by omega
            exact not_lt_of_ge (σ.strictMono_time.monotone hij) (hj ▸ h₂)
        rw [atTime_of_not_mem_dom htnot]
      · simp only [hk, hk1, ↓reduceIte, atTime_time]
  · rw [atTime_of_not_mem_dom hs]
    rw [dom_insertSilentAfter] at hs
    exact (atTime_of_not_mem_dom (fun h => hs (Or.inr h))).symm

theorem dom_insertSilentHead (σ : TES 𝔼) (t : PosReal) (ht : t < σ.time 0) :
    (σ.insertSilentHead t ht).dom = insert t σ.dom := by
  ext s
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl (by rfl)
    | succ k => exact Or.inr ⟨k, by rfl⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨0, by rfl⟩
    · exact ⟨k + 1, by rfl⟩

theorem atTime_insertSilentHead (σ : TES 𝔼) (t : PosReal) (ht : t < σ.time 0) (s : PosReal) :
    (σ.insertSilentHead t ht).atTime s = σ.atTime s := by
  by_cases hs : s ∈ (σ.insertSilentHead t ht).dom
  · obtain ⟨k, rfl⟩ := hs
    rw [atTime_time]
    cases k with
    | zero =>
      have htnot : t ∉ σ.dom := by
        rintro ⟨j, hj⟩
        exact not_lt_of_ge (σ.strictMono_time.monotone (Nat.zero_le j)) (hj ▸ ht)
      change ∅ = σ.atTime t
      exact (atTime_of_not_mem_dom htnot).symm
    | succ k =>
      change σ.obs k = σ.atTime (σ.time k)
      exact (atTime_time σ k).symm
  · rw [atTime_of_not_mem_dom hs]
    rw [dom_insertSilentHead] at hs
    exact (atTime_of_not_mem_dom (fun h => hs (Or.inr h))).symm

theorem insertSilentAfter_mem_over {E : Set 𝔼} {σ : TES 𝔼} (hσ : σ ∈ over E)
    (i : ℕ) (t : PosReal) (h₁ : σ.time i < t) (h₂ : t < σ.time (i + 1)) :
    σ.insertSilentAfter i t h₁ h₂ ∈ over E := by
  rw [mem_over_iff_atTime]
  intro s
  rw [atTime_insertSilentAfter]
  exact atTime_subset_of_mem_over hσ s

theorem insertSilentHead_mem_over {E : Set 𝔼} {σ : TES 𝔼} (hσ : σ ∈ over E)
    (t : PosReal) (ht : t < σ.time 0) :
    σ.insertSilentHead t ht ∈ over E := by
  rw [mem_over_iff_atTime]
  intro s
  rw [atTime_insertSilentHead]
  exact atTime_subset_of_mem_over hσ s

end TES

end Papers.arxiv_2207_01048
