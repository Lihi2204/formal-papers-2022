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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MarkovChain.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for Synchronizing Markov Decision Processes

Core definitions and same-file semantic API for the formalization of *Bounds for Synchronizing
Markov Decision Processes* (`arXiv:2204.12814`, Section 2, `main.tex`
L502–1059).

## Main definitions

- `Papers.arxiv_2204_12814.MDP`: finite-state Markov decision process `⟨Q, A, δ⟩`.
- `Papers.arxiv_2204_12814.History`, `Papers.arxiv_2204_12814.Strategy`: finite histories and
  randomized history-dependent strategies.
- `Papers.arxiv_2204_12814.MDP.apre`, `Papers.arxiv_2204_12814.MDP.pre`: almost-sure and sure
  predecessor operators `APre(Y, X)` and `Pre(Y)`.
- `Papers.arxiv_2204_12814.MDP.historyDist`, `Papers.arxiv_2204_12814.MDP.dist`: step-`i`
  history and state probability distributions `M_i^σ`.
- `Papers.arxiv_2204_12814.alwaysEvent`, `Papers.arxiv_2204_12814.reachEvent`,
  `Papers.arxiv_2204_12814.atStepEvent`: path events `□ T`, `◇ T`, and `◇^k T`.
- `Papers.arxiv_2204_12814.SyncMode`, `Papers.arxiv_2204_12814.WinMode`,
  `Papers.arxiv_2204_12814.MDP.winRegion`, `Papers.arxiv_2204_12814.MDP.winSet`:
  synchronizing and winning modes (sure, almost-sure, limit-sure, positive, bounded).
- `Papers.arxiv_2204_12814.MDP.IsClosed`, `Papers.arxiv_2204_12814.MDP.IsEndComponent`,
  `Papers.arxiv_2204_12814.MDP.endComponentUnion`,
  `Papers.arxiv_2204_12814.MDP.maxEndComponent`: end-components `ℰ` and `ℰ(q)`.
- `Papers.arxiv_2204_12814.MDP.trackCounter`, `Papers.arxiv_2204_12814.distTrack`:
  counter-tracking product MDP `M × [r]` and initial distribution `d × {t}`.
-/

public section

namespace Papers.arxiv_2204_12814

open scoped ENNReal BigOperators

/-- A Markov decision process `M = ⟨Q, A, δ⟩` with state space `Q`, action space `A`, and
probabilistic transition function `δ : Q → A → PMF Q`. -/
@[ext]
structure MDP (Q : Type*) (A : Type*) where
  /-- Transition probability distribution `δ(q, a)` over next states. -/
  delta : Q → A → PMF Q

/-- A finite history `q₀ a₀ q₁ a₁ ... q_k ∈ (Q A)* Q` ending in a state. -/
inductive History (Q : Type*) (A : Type*)
  /-- Initial single-state history `q₀`. -/
  | start (q : Q) : History Q A
  /-- History extended by action `a` and next state `q`. -/
  | step (ρ : History Q A) (a : A) (q : Q) : History Q A
  deriving DecidableEq

namespace History

variable {Q A : Type*}

/-- The last state of a finite history `ρ`. -/
@[expose] def last : History Q A → Q
  | start q => q
  | step _ _ q => q

/-- The first (initial) state of a finite history `ρ`. -/
@[expose] def first : History Q A → Q
  | start q => q
  | step ρ _ _ => ρ.first

/-- The number of transitions (length) in a finite history `ρ`. -/
@[expose] def len : History Q A → ℕ
  | start _ => 0
  | step ρ _ _ => ρ.len + 1

/-- Concatenate a suffix history `ρ₂` onto a prefix history `ρ₁` (ignoring `ρ₂.first`, intended
when `ρ₂.first = ρ₁.last`). -/
@[expose] def append (ρ₁ : History Q A) : History Q A → History Q A
  | start _ => ρ₁
  | step ρ₂ a q => step (append ρ₁ ρ₂) a q

@[simp] theorem last_start (q : Q) : (start q : History Q A).last = q := rfl

@[simp] theorem last_step (ρ : History Q A) (a : A) (q : Q) :
    (step ρ a q).last = q := rfl

@[simp] theorem first_start (q : Q) : (start q : History Q A).first = q := rfl

@[simp] theorem first_step (ρ : History Q A) (a : A) (q : Q) :
    (step ρ a q).first = ρ.first := rfl

@[simp] theorem len_start (q : Q) : (start q : History Q A).len = 0 := rfl

@[simp] theorem len_step (ρ : History Q A) (a : A) (q : Q) :
    (step ρ a q).len = ρ.len + 1 := rfl

@[simp] theorem append_start (ρ₁ : History Q A) (q : Q) :
    ρ₁.append (start q) = ρ₁ := rfl

@[simp] theorem append_step (ρ₁ ρ₂ : History Q A) (a : A) (q : Q) :
    ρ₁.append (step ρ₂ a q) = step (ρ₁.append ρ₂) a q := rfl

@[simp] theorem len_append (ρ₁ ρ₂ : History Q A) :
    (ρ₁.append ρ₂).len = ρ₁.len + ρ₂.len := by
  induction ρ₂ with
  | start _ => simp
  | step ρ₂ _ _ ih => simp [ih, Nat.add_assoc]

/-- Prefix of an infinite path `π : ℕ → Q × A` up to step `k` (ending in state `(π k).1`). -/
@[expose] def ofPath (π : ℕ → Q × A) : ℕ → History Q A
  | 0 => start (π 0).1
  | k + 1 => step (ofPath π k) (π k).2 (π (k + 1)).1

/-- Base case of `History.ofPath`. -/
theorem ofPath_zero (π : ℕ → Q × A) : ofPath π 0 = start (π 0).1 := rfl

/-- Step equation of `History.ofPath`. -/
theorem ofPath_succ (π : ℕ → Q × A) (k : ℕ) :
    ofPath π (k + 1) = step (ofPath π k) (π k).2 (π (k + 1)).1 := rfl

@[simp] theorem len_ofPath (π : ℕ → Q × A) (k : ℕ) : (ofPath π k).len = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ofPath, ih]

@[simp] theorem last_ofPath (π : ℕ → Q × A) (k : ℕ) : (ofPath π k).last = (π k).1 := by
  cases k <;> rfl

end History

/-- A randomized history-dependent strategy `σ : (Q A)* Q → D(A)`. -/
abbrev Strategy (Q : Type*) (A : Type*) := History Q A → PMF A

namespace Strategy

variable {Q A : Type*}

/-- Support inclusion `σ₁ ⊆ σ₂` between strategies (`Supp(σ₁(ρ)) ⊆ Supp(σ₂(ρ))` for all `ρ`). -/
def SupportLe (σ₁ σ₂ : Strategy Q A) : Prop :=
  ∀ ρ : History Q A, (σ₁ ρ).support ⊆ (σ₂ ρ).support

/-- Characterization of `SupportLe`. -/
theorem supportLe_iff {σ₁ σ₂ : Strategy Q A} :
    σ₁.SupportLe σ₂ ↔ ∀ ρ : History Q A, (σ₁ ρ).support ⊆ (σ₂ ρ).support :=
  Iff.rfl

/-- A strategy is pure if at every history it selects a single action with probability `1`. -/
def IsPure (σ : Strategy Q A) : Prop :=
  ∀ ρ : History Q A, ∃ a : A, σ ρ = PMF.pure a

/-- Characterization of `IsPure`. -/
theorem isPure_iff {σ : Strategy Q A} :
    σ.IsPure ↔ ∀ ρ : History Q A, ∃ a : A, σ ρ = PMF.pure a :=
  Iff.rfl

/-- Construct a pure strategy from a deterministic action-selection function. -/
noncomputable def ofPure (f : History Q A → A) : Strategy Q A :=
  fun ρ => PMF.pure (f ρ)

@[simp] theorem ofPure_apply (f : History Q A → A) (ρ : History Q A) :
    ofPure f ρ = PMF.pure (f ρ) := by rfl

/-- Construct a memoryless (positional) strategy from `Q → PMF A`. -/
def ofMemoryless (f : Q → PMF A) : Strategy Q A :=
  fun ρ => f ρ.last

@[simp] theorem ofMemoryless_apply (f : Q → PMF A) (ρ : History Q A) :
    ofMemoryless f ρ = f ρ.last := by rfl

/-- Construct a Markov (time- and state-dependent) strategy from `ℕ → Q → PMF A`. -/
def ofMarkov (f : ℕ → Q → PMF A) : Strategy Q A :=
  fun ρ => f ρ.len ρ.last

@[simp] theorem ofMarkov_apply (f : ℕ → Q → PMF A) (ρ : History Q A) :
    ofMarkov f ρ = f ρ.len ρ.last := by rfl

/-- A memoryless strategy is a time-independent Markov strategy. -/
theorem ofMemoryless_eq_ofMarkov (f : Q → PMF A) :
    ofMemoryless f = ofMarkov (fun _ => f) := by rfl

/-- Shift a strategy `σ` after a fixed prefix history `ρ₀`. -/
def shift (σ : Strategy Q A) (ρ₀ : History Q A) : Strategy Q A :=
  fun ρ => σ (ρ₀.append ρ)

@[simp] theorem shift_apply (σ : Strategy Q A) (ρ₀ ρ : History Q A) :
    σ.shift ρ₀ ρ = σ (ρ₀.append ρ) := by rfl

/-- The uniform memoryless strategy `σ_u` that plays every action uniformly at random. -/
noncomputable def uniform [Fintype A] [Nonempty A] : Strategy Q A :=
  ofMemoryless fun _ => Cslib.Probability.PMF.uniformOfFintype A

@[simp] theorem uniform_apply [Fintype A] [Nonempty A] (ρ : History Q A) :
    (uniform : Strategy Q A) ρ = Cslib.Probability.PMF.uniformOfFintype A := by rfl

/-- `uniform` equals `ofMemoryless` of the uniform distribution on `A`. -/
theorem uniform_eq_ofMemoryless [Fintype A] [Nonempty A] :
    (uniform : Strategy Q A) = ofMemoryless fun _ => Cslib.Probability.PMF.uniformOfFintype A := by
  rfl

end Strategy

/-! ### `probMass` and `minPosDistProb` -/

/-- Probability mass `d(T) = ∑_{q ∈ T} d(q)` in `ℝ` of a set `T ⊆ Q` under `d : PMF Q`. -/
noncomputable def probMass {Q : Type*} (d : PMF Q) (T : Set Q) : ℝ :=
  (d.toOuterMeasure T).toReal

/-- Expresses `probMass` via `PMF.toOuterMeasure`. -/
theorem probMass_eq_toOuterMeasure {Q : Type*} (d : PMF Q) (T : Set Q) :
    probMass d T = (d.toOuterMeasure T).toReal := by rfl

section ProbMass

variable {Q : Type*}

/-- Every PMF value is finite (`≠ ⊤`). -/
theorem pmf_apply_ne_top (d : PMF Q) (q : Q) : d q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (d.coe_le_one q)

/-- Every `toOuterMeasure` value of a PMF is at most `1`. -/
theorem pmf_toOuterMeasure_le_one (d : PMF Q) (T : Set Q) : d.toOuterMeasure T ≤ 1 := by
  calc d.toOuterMeasure T ≤ d.toOuterMeasure Set.univ := d.toOuterMeasure.mono (Set.subset_univ T)
    _ = 1 := by simp [PMF.toOuterMeasure_apply, d.tsum_coe]

/-- Every `toOuterMeasure` value of a PMF is finite (`≠ ⊤`). -/
theorem pmf_toOuterMeasure_ne_top (d : PMF Q) (T : Set Q) : d.toOuterMeasure T ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one d T)

/-- Probability mass is nonnegative. -/
theorem probMass_nonneg (d : PMF Q) (T : Set Q) : 0 ≤ probMass d T :=
  ENNReal.toReal_nonneg

/-- Probability mass is at most `1`. -/
theorem probMass_le_one (d : PMF Q) (T : Set Q) : probMass d T ≤ 1 := by
  unfold probMass
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using pmf_toOuterMeasure_le_one d T)

/-- Probability mass of the empty set is `0`. -/
@[simp] theorem probMass_empty (d : PMF Q) : probMass d ∅ = 0 := by
  simp [probMass]

/-- Probability mass of the whole space is `1`. -/
@[simp] theorem probMass_univ (d : PMF Q) : probMass d Set.univ = 1 := by
  simp [probMass, PMF.toOuterMeasure_apply, d.tsum_coe]

/-- Probability mass is monotone in the target set. -/
@[gcongr] theorem probMass_mono (d : PMF Q) {S T : Set Q} (h : S ⊆ T) :
    probMass d S ≤ probMass d T := by
  unfold probMass
  exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top d T) (d.toOuterMeasure.mono h)

/-- Probability mass of a singleton is `(d q).toReal`. -/
@[simp] theorem probMass_singleton (d : PMF Q) (q : Q) : probMass d {q} = (d q).toReal := by
  simp [probMass, PMF.toOuterMeasure_apply_singleton]

/-- Probability mass of a pure distribution when `q ∈ T`. -/
theorem probMass_pure_of_mem {q : Q} {T : Set Q} (hq : q ∈ T) :
    probMass (PMF.pure q) T = 1 := by
  unfold probMass
  rw [PMF.toOuterMeasure_apply]
  have hts : ∑' x, T.indicator (PMF.pure q) x = 1 := by
    rw [tsum_eq_single q]
    · simp [Set.indicator_of_mem hq]
    · intro x hx
      by_cases hxT : x ∈ T
      · simp [Set.indicator_of_mem hxT, PMF.pure_apply_of_ne q x hx]
      · simp [Set.indicator_of_notMem hxT]
  simp [hts]

/-- Probability mass of a pure distribution when `q ∉ T`. -/
theorem probMass_pure_of_notMem {q : Q} {T : Set Q} (hq : q ∉ T) :
    probMass (PMF.pure q) T = 0 := by
  unfold probMass
  rw [PMF.toOuterMeasure_apply]
  have h0 : ∀ x, T.indicator (PMF.pure q) x = 0 := by
    intro x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, PMF.pure_apply_of_ne]
      intro hxq; exact hq (hxq ▸ hx)
    · rw [Set.indicator_of_notMem hx]
  simp [h0]

/-- Probability mass on a finite type as a finite indicator sum. -/
theorem probMass_eq_sum [Fintype Q] (d : PMF Q) (T : Set Q) [DecidablePred (· ∈ T)] :
    probMass d T = ∑ q : Q, if q ∈ T then (d q).toReal else 0 := by
  unfold probMass
  rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q ∈ T <;> simp [hq]
  · intro q _
    by_cases hq : q ∈ T
    · simpa [hq] using pmf_apply_ne_top d q
    · simp [hq]

/-- Probability mass of a union of disjoint sets is the sum of their masses. -/
theorem probMass_union_disjoint (d : PMF Q) {S T : Set Q} (h : Disjoint S T) :
    probMass d (S ∪ T) = probMass d S + probMass d T := by
  let _ : MeasurableSpace Q := ⊤
  have heq : ∀ U : Set Q, probMass d U = (d.toMeasure U).toReal := fun U => by
    unfold probMass
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply (s := U) d trivial]
  have hne : ∀ U : Set Q, d.toMeasure U ≠ ⊤ := fun U => by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply (s := U) d trivial]
    exact pmf_toOuterMeasure_ne_top d U
  rw [heq, heq, heq, MeasureTheory.measure_union h trivial,
    ENNReal.toReal_add (hne S) (hne T)]

/-- Complement identity `d(T) + d(Tᶜ) = 1`. -/
theorem probMass_add_compl (d : PMF Q) (T : Set Q) :
    probMass d T + probMass d Tᶜ = 1 := by
  rw [← probMass_union_disjoint d disjoint_compl_right, Set.union_compl_self, probMass_univ]

/-- Complement formula `d(Tᶜ) = 1 - d(T)`. -/
theorem probMass_compl (d : PMF Q) (T : Set Q) :
    probMass d Tᶜ = 1 - probMass d T := by
  linarith [probMass_add_compl d T]

/-- `d(T) > 0` iff `Supp(d) ∩ T` is nonempty. -/
theorem probMass_pos_iff (d : PMF Q) (T : Set Q) :
    0 < probMass d T ↔ (d.support ∩ T).Nonempty := by
  unfold probMass
  rw [ENNReal.toReal_pos_iff]
  have hlt : d.toOuterMeasure T < ⊤ := lt_top_iff_ne_top.mpr (pmf_toOuterMeasure_ne_top d T)
  constructor
  · rintro ⟨hpos, _⟩
    have hne : d.toOuterMeasure T ≠ 0 := ne_of_gt hpos
    rw [PMF.toOuterMeasure_apply, ne_eq, tsum_eq_zero_iff] at hne
    push Not at hne
    rcases hne with ⟨q, hq⟩
    by_cases hqT : q ∈ T
    · rw [Set.indicator_of_mem hqT] at hq
      exact ⟨q, (PMF.mem_support_iff d q).mpr hq, hqT⟩
    · exact absurd (Set.indicator_of_notMem hqT _) hq
  · rintro ⟨q, hqs, hqT⟩
    refine ⟨?_, hlt⟩
    rw [pos_iff_ne_zero, PMF.toOuterMeasure_apply, ne_eq, tsum_eq_zero_iff]
    push Not
    exact ⟨q, by rw [Set.indicator_of_mem hqT]; exact (PMF.mem_support_iff d q).mp hqs⟩

/-- `d(T) = 0` iff `Supp(d) ∩ T = ∅`. -/
theorem probMass_eq_zero_iff (d : PMF Q) (T : Set Q) :
    probMass d T = 0 ↔ d.support ∩ T = ∅ := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ← Set.nonempty_iff_ne_empty, ← probMass_pos_iff]
  exact ⟨fun hne => lt_of_le_of_ne (probMass_nonneg d T) (Ne.symm hne), ne_of_gt⟩

/-- `d(T) = 1` iff `Supp(d) ⊆ T`. -/
theorem probMass_eq_one_iff (d : PMF Q) (T : Set Q) :
    probMass d T = 1 ↔ d.support ⊆ T := by
  have h1 : probMass d T = 1 ↔ probMass d Tᶜ = 0 := by
    rw [probMass_compl]; constructor <;> intro h <;> linarith
  rw [h1, probMass_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h q hq
    by_contra hnot
    exact h q ⟨hq, hnot⟩
  · intro h q ⟨hqs, hqnc⟩
    exact hqnc (h hqs)

/-- Probability mass of a `PMF.map` equals the probability mass of the preimage. -/
theorem probMass_map {Q' : Type*} (d : PMF Q) (f : Q → Q') (T : Set Q') :
    probMass (d.map f) T = probMass d (f ⁻¹' T) := by
  unfold probMass
  rw [PMF.toOuterMeasure_map_apply]

/-- Probability mass of a `PMF.bind` expands as a weighted sum over a finite domain. -/
theorem probMass_bind {Q' : Type*} [Fintype Q] (d : PMF Q) (f : Q → PMF Q') (T : Set Q') :
    probMass (d.bind f) T = ∑ q : Q, (d q).toReal * probMass (f q) T := by
  unfold probMass
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun q _ => ENNReal.toReal_mul
  · intro q _
    exact ENNReal.mul_ne_top (pmf_apply_ne_top d q) (pmf_toOuterMeasure_ne_top (f q) T)

/-- Probability mass of a `PMF.bind` when the outer distribution has finite support. -/
theorem probMass_bind_of_finite_support {α Q' : Type*} (d : PMF α) (hd : d.support.Finite)
    (f : α → PMF Q') (T : Set Q') :
    probMass (d.bind f) T = ∑ a ∈ hd.toFinset, (d a).toReal * probMass (f a) T := by
  unfold probMass
  rw [PMF.toOuterMeasure_bind_apply]
  have hts : ∑' a, d a * (f a).toOuterMeasure T =
      ∑ a ∈ hd.toFinset, d a * (f a).toOuterMeasure T := by
    rw [tsum_eq_sum]
    intro a ha
    rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at ha
    simp [ha]
  rw [hts, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
  · intro a _
    exact ENNReal.mul_ne_top (pmf_apply_ne_top d a) (pmf_toOuterMeasure_ne_top (f a) T)

/-- Pointwise lower bound `probMass d T ≥ (d q).toReal` for `q ∈ T`. -/
theorem toReal_le_probMass (d : PMF Q) {q : Q} {T : Set Q} (hq : q ∈ T) :
    (d q).toReal ≤ probMass d T := by
  calc (d q).toReal = probMass d {q} := (probMass_singleton d q).symm
    _ ≤ probMass d T := probMass_mono d (Set.singleton_subset_iff.mpr hq)

/-- Sum of `(d q).toReal` over a finite type is `1`. -/
theorem sum_pmf_toReal [Fintype Q] (d : PMF Q) : ∑ q : Q, (d q).toReal = 1 := by
  have h := probMass_univ d
  classical
  rw [probMass_eq_sum] at h
  simpa using h

/-- For a uniform distribution over a finite nonempty type `Q`, every element has positive mass. -/
theorem uniformOfFintype_support [Fintype Q] [Nonempty Q] :
    (Cslib.Probability.PMF.uniformOfFintype Q).support = Set.univ := by
  ext q
  simp [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]

end ProbMass

/-- Smallest positive probability `α₀ = min {d(q) | q ∈ Supp(d)}` in a distribution `d : PMF Q`. -/
noncomputable def minPosDistProb {Q : Type*} [Fintype Q] (d : PMF Q) : ℝ := by
  classical
  have hne : (Finset.univ.filter fun q : Q => q ∈ d.support).Nonempty := by
    obtain ⟨q, hq⟩ := d.support_nonempty
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
  exact ((Finset.univ.filter fun q : Q => q ∈ d.support).image
    (fun q => (d q).toReal)).min' (hne.image _)

/-- `minPosDistProb d > 0`. -/
theorem minPosDistProb_pos {Q : Type*} [Fintype Q] (d : PMF Q) : 0 < minPosDistProb d := by
  classical
  unfold minPosDistProb
  rw [Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
  rw [Finset.mem_filter] at hq
  exact ENNReal.toReal_pos ((PMF.mem_support_iff d q).mp hq.2) (pmf_apply_ne_top d q)

/-- `minPosDistProb d ≤ (d q).toReal` for every `q ∈ Supp(d)`. -/
theorem minPosDistProb_le_of_mem_support {Q : Type*} [Fintype Q] (d : PMF Q) {q : Q}
    (hq : q ∈ d.support) : minPosDistProb d ≤ (d q).toReal := by
  classical
  unfold minPosDistProb
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩, rfl⟩)

/-- `minPosDistProb d ≤ 1`. -/
theorem minPosDistProb_le_one {Q : Type*} [Fintype Q] (d : PMF Q) : minPosDistProb d ≤ 1 := by
  obtain ⟨q, hq⟩ := d.support_nonempty
  calc minPosDistProb d ≤ (d q).toReal := minPosDistProb_le_of_mem_support d hq
    _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using d.coe_le_one q)

/-- Lower bound criterion for `minPosDistProb`. -/
theorem le_minPosDistProb {Q : Type*} [Fintype Q] (d : PMF Q) {c : ℝ}
    (hc : ∀ q ∈ d.support, c ≤ (d q).toReal) : c ≤ minPosDistProb d := by
  classical
  unfold minPosDistProb
  refine Finset.le_min' _ _ _ fun y hy => ?_
  rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
  exact hc q (Finset.mem_filter.mp hq).2

/-- The product measurable space on infinite paths `ℕ → Q × A` induced by the discrete `σ`-algebras
on `Q` and `A`. -/
@[expose, instance_reducible] def pathMeasurableSpace (Q A : Type*) :
    MeasurableSpace (ℕ → Q × A) :=
  @MeasurableSpace.pi ℕ (fun _ => Q × A) (fun _ => @Prod.instMeasurableSpace Q A ⊤ ⊤)

/-- The safety event `□ T = {q₀ a₀ q₁ ... | ∀ i, q_i ∈ T}`. -/
def alwaysEvent {Q A : Type*} (T : Set Q) : Set (ℕ → Q × A) :=
  {π | ∀ i : ℕ, (π i).1 ∈ T}

/-- Membership characterization for `alwaysEvent`. -/
theorem mem_alwaysEvent_iff {Q A : Type*} {T : Set Q} {π : ℕ → Q × A} :
    π ∈ alwaysEvent T ↔ ∀ i : ℕ, (π i).1 ∈ T :=
  Iff.rfl

/-- The reachability event `◇ T = {q₀ a₀ q₁ ... | ∃ i, q_i ∈ T}`. -/
def reachEvent {Q A : Type*} (T : Set Q) : Set (ℕ → Q × A) :=
  {π | ∃ i : ℕ, (π i).1 ∈ T}

/-- Membership characterization for `reachEvent`. -/
theorem mem_reachEvent_iff {Q A : Type*} {T : Set Q} {π : ℕ → Q × A} :
    π ∈ reachEvent T ↔ ∃ i : ℕ, (π i).1 ∈ T :=
  Iff.rfl

/-- The exact-step reachability event `◇^k T = {q₀ a₀ q₁ ... | q_k ∈ T}`. -/
def atStepEvent {Q A : Type*} (k : ℕ) (T : Set Q) : Set (ℕ → Q × A) :=
  {π | (π k).1 ∈ T}

/-- Membership characterization for `atStepEvent`. -/
theorem mem_atStepEvent_iff {Q A : Type*} {k : ℕ} {T : Set Q} {π : ℕ → Q × A} :
    π ∈ atStepEvent k T ↔ (π k).1 ∈ T :=
  Iff.rfl

/-- Synchronizing modes `λ ∈ {always, event, weakly, strongly}`. -/
inductive SyncMode
  /-- At all positions `i ≥ 0`. -/
  | always
  /-- At some position `i ≥ 0`. -/
  | event
  /-- At infinitely many positions `i`. -/
  | weakly
  /-- At all but finitely many positions `i`. -/
  | strongly
  deriving DecidableEq

/-- Winning modes `μ ∈ {sure, almost, limit, positive, bounded}`. -/
inductive WinMode
  /-- Sure winning (`p = 1`). -/
  | sure
  /-- Almost-sure winning (`∃ σ ∀ ε > 0`). -/
  | almost
  /-- Limit-sure winning (`∀ ε > 0 ∃ σ`). -/
  | limit
  /-- Positive winning (`d_i(T) > 0`). -/
  | positive
  /-- Bounded winning (`∃ ε > 0`, `d_i(T) > ε`). -/
  | bounded
  deriving DecidableEq

/-- A distribution `d` is `p`-synchronized in `T` if `d(T) ≥ p`. -/
def IsPSynchronized {Q : Type*} (p : ℝ) (T : Set Q) (d : PMF Q) : Prop :=
  p ≤ probMass d T

/-- Characterization of `IsPSynchronized`. -/
theorem isPSynchronized_iff {Q : Type*} {p : ℝ} {T : Set Q} {d : PMF Q} :
    IsPSynchronized p T d ↔ p ≤ probMass d T :=
  Iff.rfl

/-- A distribution `d` is strictly `p`-synchronized in `T` if `d(T) > p`. -/
def IsStrictlyPSynchronized {Q : Type*} (p : ℝ) (T : Set Q) (d : PMF Q) : Prop :=
  p < probMass d T

/-- Characterization of `IsStrictlyPSynchronized`. -/
theorem isStrictlyPSynchronized_iff {Q : Type*} {p : ℝ} {T : Set Q} {d : PMF Q} :
    IsStrictlyPSynchronized p T d ↔ p < probMass d T :=
  Iff.rfl

/-- A distribution sequence `(d_i)` is `mode`-synchronizing for predicate `P : PMF Q → Prop`. -/
def IsSyncSeq {Q : Type*} (mode : SyncMode) (P : PMF Q → Prop) (seq : ℕ → PMF Q) : Prop :=
  match mode with
  | .always => ∀ i : ℕ, P (seq i)
  | .event => ∃ i : ℕ, P (seq i)
  | .weakly => ∀ N : ℕ, ∃ i ≥ N, P (seq i)
  | .strongly => ∃ N : ℕ, ∀ i ≥ N, P (seq i)

/-- Characterization of `IsSyncSeq .always`. -/
theorem isSyncSeq_always_iff {Q : Type*} {P : PMF Q → Prop} {seq : ℕ → PMF Q} :
    IsSyncSeq .always P seq ↔ ∀ i : ℕ, P (seq i) := Iff.rfl

/-- Characterization of `IsSyncSeq .event`. -/
theorem isSyncSeq_event_iff {Q : Type*} {P : PMF Q → Prop} {seq : ℕ → PMF Q} :
    IsSyncSeq .event P seq ↔ ∃ i : ℕ, P (seq i) := Iff.rfl

/-- Characterization of `IsSyncSeq .weakly`. -/
theorem isSyncSeq_weakly_iff {Q : Type*} {P : PMF Q → Prop} {seq : ℕ → PMF Q} :
    IsSyncSeq .weakly P seq ↔ ∀ N : ℕ, ∃ i ≥ N, P (seq i) := Iff.rfl

/-- Characterization of `IsSyncSeq .strongly`. -/
theorem isSyncSeq_strongly_iff {Q : Type*} {P : PMF Q → Prop} {seq : ℕ → PMF Q} :
    IsSyncSeq .strongly P seq ↔ ∃ N : ℕ, ∀ i ≥ N, P (seq i) := Iff.rfl

/-- Monotonicity of `IsSyncSeq` in the predicate and sequence. -/
theorem IsSyncSeq.mono {Q : Type*} {mode : SyncMode} {P₁ P₂ : PMF Q → Prop}
    {s₁ s₂ : ℕ → PMF Q} (himp : ∀ k, P₁ (s₁ k) → P₂ (s₂ k)) (hs : IsSyncSeq mode P₁ s₁) :
    IsSyncSeq mode P₂ s₂ := by
  cases mode with
  | always => exact fun i => himp i (hs i)
  | event => rcases hs with ⟨i, hi⟩; exact ⟨i, himp i hi⟩
  | weakly => intro N; rcases hs N with ⟨i, hiN, hi⟩; exact ⟨i, hiN, himp i hi⟩
  | strongly => rcases hs with ⟨N, hN⟩; exact ⟨N, fun i hi => himp i (hN i hi)⟩

/-- The initial distribution `d × {t}` on `Q × Fin r` placing all mass at counter value `t`. -/
noncomputable def distTrack {Q : Type*} {r : ℕ} (d : PMF Q) (t : Fin r) : PMF (Q × Fin r) :=
  d.map fun q => (q, t)

/-- Formula for `distTrack d t`. -/
theorem distTrack_eq_map {Q : Type*} {r : ℕ} (d : PMF Q) (t : Fin r) :
    distTrack d t = d.map fun q => (q, t) := by rfl

/-- `distTrack d t` has the same minimum positive probability as `d`. -/
theorem minPosDistProb_distTrack {Q : Type*} [Fintype Q] {r : ℕ}
    (d : PMF Q) (t : Fin r) :
    minPosDistProb (distTrack d t) = minPosDistProb d := by
  classical
  have hval : ∀ q₀ : Q, distTrack d t (q₀, t) = d q₀ := by
    intro q₀
    rw [distTrack_eq_map, PMF.map_apply, tsum_eq_single q₀]
    · simp
    · intro b hb; simp [hb.symm]
  apply le_antisymm
  · unfold minPosDistProb
    refine Finset.le_min' _ _ _ fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨q₀, hq₀, rfl⟩
    rw [Finset.mem_filter] at hq₀
    have hmem : (q₀, t) ∈ (distTrack d t).support := by
      rw [PMF.mem_support_iff, hval]
      exact (PMF.mem_support_iff d q₀).mp hq₀.2
    have hle := minPosDistProb_le_of_mem_support (distTrack d t) hmem
    rwa [hval] at hle
  · unfold minPosDistProb
    refine Finset.le_min' _ _ _ fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨⟨q, j⟩, hqj, rfl⟩
    rw [Finset.mem_filter] at hqj
    have hsupp := hqj.2
    rw [distTrack_eq_map, PMF.mem_support_map_iff] at hsupp
    rcases hsupp with ⟨q₀, hq₀, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    change minPosDistProb d ≤ ((distTrack d t) (q₀, t)).toReal
    rw [hval]
    exact minPosDistProb_le_of_mem_support d hq₀

namespace MDP

variable {Q A : Type*}

/-- Almost-sure predecessor `APre(Y, X)`: states having an action with all successors in `Y` and at
least one successor in `X`. -/
def apre (M : MDP Q A) (Y X : Set Q) : Set Q :=
  {q | ∃ a : A, (M.delta q a).support ⊆ Y ∧ ((M.delta q a).support ∩ X).Nonempty}

/-- Characterization of `M.apre Y X`. -/
theorem mem_apre_iff (M : MDP Q A) {Y X : Set Q} {q : Q} :
    q ∈ M.apre Y X ↔
      ∃ a : A, (M.delta q a).support ⊆ Y ∧ ((M.delta q a).support ∩ X).Nonempty :=
  Iff.rfl

/-- Sure predecessor `Pre(Y) = APre(Y, Q)`: states having an action with all successors in `Y`. -/
def pre (M : MDP Q A) (Y : Set Q) : Set Q :=
  M.apre Y Set.univ

/-- Characterization of `M.pre Y`. -/
theorem mem_pre_iff (M : MDP Q A) {Y : Set Q} {q : Q} :
    q ∈ M.pre Y ↔ ∃ a : A, (M.delta q a).support ⊆ Y := by
  simp only [MDP.pre, MDP.mem_apre_iff, Set.inter_univ]
  exact ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha, (M.delta q a).support_nonempty⟩⟩

/-- Smallest positive transition probability `α` in a finite MDP `M`. -/
noncomputable def minPosProb [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) : ℝ := by
  classical
  let triples : Finset (Q × A × Q) :=
    Finset.univ.filter fun t => t.2.2 ∈ (M.delta t.1 t.2.1).support
  have hne : triples.Nonempty := by
    obtain ⟨q⟩ := ‹Nonempty Q›
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨q', hq'⟩ := (M.delta q a).support_nonempty
    exact ⟨(q, a, q'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩⟩
  exact (triples.image fun t => (M.delta t.1 t.2.1 t.2.2).toReal).min' (hne.image _)

/-- `M.minPosProb > 0`. -/
theorem minPosProb_pos [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A] (M : MDP Q A) :
    0 < M.minPosProb := by
  classical
  unfold MDP.minPosProb
  rw [Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨⟨q, a, q'⟩, ht, rfl⟩
  rw [Finset.mem_filter] at ht
  exact ENNReal.toReal_pos ((PMF.mem_support_iff (M.delta q a) q').mp ht.2) (pmf_apply_ne_top _ _)

/-- `M.minPosProb ≤ (M.delta q a q').toReal` whenever `q' ∈ Supp(δ(q, a))`. -/
theorem minPosProb_le_of_mem_support [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) {q q' : Q} {a : A} (h : q' ∈ (M.delta q a).support) :
    M.minPosProb ≤ (M.delta q a q').toReal := by
  classical
  unfold MDP.minPosProb
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨(q, a, q'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)

/-- `M.minPosProb ≤ 1`. -/
theorem minPosProb_le_one [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A] (M : MDP Q A) :
    M.minPosProb ≤ 1 := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨q', hq'⟩ := (M.delta q a).support_nonempty
  calc M.minPosProb ≤ (M.delta q a q').toReal := M.minPosProb_le_of_mem_support hq'
    _ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (M.delta q a).coe_le_one q')

/-- Lower bound criterion for `M.minPosProb`. -/
theorem le_minPosProb [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A] (M : MDP Q A) {c : ℝ}
    (hc : ∀ q a q', q' ∈ (M.delta q a).support → c ≤ (M.delta q a q').toReal) :
    c ≤ M.minPosProb := by
  classical
  unfold MDP.minPosProb
  refine Finset.le_min' _ _ _ fun y hy => ?_
  rcases Finset.mem_image.mp hy with ⟨⟨q, a, q'⟩, ht, rfl⟩
  exact hc q a q' (Finset.mem_filter.mp ht).2

/-- Distribution over histories of length `k` generated by `M`, initial distribution `d₀`, and
strategy `σ`. -/
noncomputable def historyDist (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    ℕ → PMF (History Q A)
  | 0 => d₀.map History.start
  | k + 1 =>
    (historyDist M d₀ σ k).bind fun ρ =>
      (σ ρ).bind fun a =>
        (M.delta ρ.last a).map (History.step ρ a)

@[simp] theorem historyDist_zero (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    M.historyDist d₀ σ 0 = d₀.map History.start := by rfl

@[simp] theorem historyDist_succ (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) :
    M.historyDist d₀ σ (k + 1) =
      (M.historyDist d₀ σ k).bind fun ρ =>
        (σ ρ).bind fun a =>
          (M.delta ρ.last a).map (History.step ρ a) := by rfl

/-- State distribution `M_k^σ` after `k` steps from initial distribution `d₀` under strategy `σ`. -/
noncomputable def dist (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) : PMF Q :=
  (M.historyDist d₀ σ k).map History.last

/-- `M.dist` is the pushforward of `M.historyDist` along `History.last`. -/
theorem dist_eq_map_last (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (k : ℕ) :
    M.dist d₀ σ k = (M.historyDist d₀ σ k).map History.last := by rfl

/-- Probability `Pr_{d₀}^σ(ρ)` of a finite history `ρ`. -/
noncomputable def historyProb (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) :
    History Q A → ℝ
  | .start q => (d₀ q).toReal
  | .step ρ a q => M.historyProb d₀ σ ρ * (σ ρ a).toReal * (M.delta ρ.last a q).toReal

@[simp] theorem historyProb_start (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (q : Q) :
    M.historyProb d₀ σ (.start q) = (d₀ q).toReal := by rfl

@[simp] theorem historyProb_step (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (ρ : History Q A) (a : A) (q : Q) :
    M.historyProb d₀ σ (.step ρ a q) =
      M.historyProb d₀ σ ρ * (σ ρ a).toReal * (M.delta ρ.last a q).toReal := by rfl

/-- A finite history `ρ` is compatible with `σ` and `d₀` if `Pr_{d₀}^σ(ρ) > 0`. -/
def IsCompatibleHistory (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (ρ : History Q A) : Prop :=
  0 < M.historyProb d₀ σ ρ

/-- Characterization of `IsCompatibleHistory`. -/
theorem isCompatibleHistory_iff (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (ρ : History Q A) : M.IsCompatibleHistory d₀ σ ρ ↔ 0 < M.historyProb d₀ σ ρ := Iff.rfl

/-- An infinite path `π` is compatible with `σ` and `d₀` if every finite prefix `ofPath π k` is
compatible. -/
def IsCompatiblePath (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (π : ℕ → Q × A) : Prop :=
  ∀ k : ℕ, M.IsCompatibleHistory d₀ σ (History.ofPath π k)

/-- Characterization of `IsCompatiblePath`. -/
theorem isCompatiblePath_iff (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (π : ℕ → Q × A) :
    M.IsCompatiblePath d₀ σ π ↔ ∀ k : ℕ, M.IsCompatibleHistory d₀ σ (History.ofPath π k) :=
  Iff.rfl

/-- Step-0 distribution on `Q × A` sampling `q₀ ~ d₀` and `a₀ ~ σ (start q₀)`. -/
noncomputable def initPairPMF (d₀ : PMF Q) (σ : Strategy Q A) : PMF (Q × A) :=
  d₀.bind fun q => (σ (.start q)).map fun a => (q, a)

/-- Formula for `initPairPMF`. -/
theorem initPairPMF_eq (d₀ : PMF Q) (σ : Strategy Q A) :
    initPairPMF d₀ σ = d₀.bind fun q => (σ (.start q)).map fun a => (q, a) := by rfl

/-- `d₀` is sure winning for a path event `Ω` if some strategy makes every compatible infinite path
belong to `Ω`. -/
def IsSureWinningEvent (M : MDP Q A) (d₀ : PMF Q) (Ω : Set (ℕ → Q × A)) : Prop :=
  ∃ σ : Strategy Q A, ∀ π : ℕ → Q × A, M.IsCompatiblePath d₀ σ π → π ∈ Ω

/-- Characterization of `IsSureWinningEvent`. -/
theorem isSureWinningEvent_iff (M : MDP Q A) (d₀ : PMF Q) (Ω : Set (ℕ → Q × A)) :
    M.IsSureWinningEvent d₀ Ω ↔
      ∃ σ : Strategy Q A, ∀ π : ℕ → Q × A, M.IsCompatiblePath d₀ σ π → π ∈ Ω := Iff.rfl

/-- Winning region `⟨⟨1⟩⟩_μ^λ(T)` of initial distributions `d₀ ∈ D(Q)` for synchronizing mode
`mode` and winning mode `win` with target set `T`. -/
def winRegion (M : MDP Q A) (mode : SyncMode) (win : WinMode) (T : Set Q) : Set (PMF Q) :=
  match win with
  | .sure =>
    {d₀ | ∃ σ : Strategy Q A, IsSyncSeq mode (IsPSynchronized 1 T) (M.dist d₀ σ)}
  | .almost =>
    {d₀ | ∃ σ : Strategy Q A, ∀ ε : ℝ, 0 < ε →
      IsSyncSeq mode (IsPSynchronized (1 - ε) T) (M.dist d₀ σ)}
  | .limit =>
    {d₀ | ∀ ε : ℝ, 0 < ε → ∃ σ : Strategy Q A,
      IsSyncSeq mode (IsPSynchronized (1 - ε) T) (M.dist d₀ σ)}
  | .positive =>
    {d₀ | ∃ σ : Strategy Q A, IsSyncSeq mode (IsStrictlyPSynchronized 0 T) (M.dist d₀ σ)}
  | .bounded =>
    {d₀ | ∃ σ : Strategy Q A, ∃ ε : ℝ, 0 < ε ∧
      IsSyncSeq mode (IsStrictlyPSynchronized ε T) (M.dist d₀ σ)}

/-- Membership in `M.winRegion mode .sure T`. -/
theorem mem_winRegion_sure_iff (M : MDP Q A) (mode : SyncMode) (T : Set Q) (d₀ : PMF Q) :
    d₀ ∈ M.winRegion mode .sure T ↔
      ∃ σ : Strategy Q A, IsSyncSeq mode (IsPSynchronized 1 T) (M.dist d₀ σ) := Iff.rfl

/-- Membership in `M.winRegion mode .almost T`. -/
theorem mem_winRegion_almost_iff (M : MDP Q A) (mode : SyncMode) (T : Set Q) (d₀ : PMF Q) :
    d₀ ∈ M.winRegion mode .almost T ↔
      ∃ σ : Strategy Q A, ∀ ε : ℝ, 0 < ε →
        IsSyncSeq mode (IsPSynchronized (1 - ε) T) (M.dist d₀ σ) := Iff.rfl

/-- Membership in `M.winRegion mode .limit T`. -/
theorem mem_winRegion_limit_iff (M : MDP Q A) (mode : SyncMode) (T : Set Q) (d₀ : PMF Q) :
    d₀ ∈ M.winRegion mode .limit T ↔
      ∀ ε : ℝ, 0 < ε → ∃ σ : Strategy Q A,
        IsSyncSeq mode (IsPSynchronized (1 - ε) T) (M.dist d₀ σ) := Iff.rfl

/-- Membership in `M.winRegion mode .positive T`. -/
theorem mem_winRegion_positive_iff (M : MDP Q A) (mode : SyncMode) (T : Set Q) (d₀ : PMF Q) :
    d₀ ∈ M.winRegion mode .positive T ↔
      ∃ σ : Strategy Q A, IsSyncSeq mode (IsStrictlyPSynchronized 0 T) (M.dist d₀ σ) := Iff.rfl

/-- Membership in `M.winRegion mode .bounded T`. -/
theorem mem_winRegion_bounded_iff (M : MDP Q A) (mode : SyncMode) (T : Set Q) (d₀ : PMF Q) :
    d₀ ∈ M.winRegion mode .bounded T ↔
      ∃ σ : Strategy Q A, ∃ ε : ℝ, 0 < ε ∧
        IsSyncSeq mode (IsStrictlyPSynchronized ε T) (M.dist d₀ σ) := Iff.rfl

/-- Support-level winning predicate `S ∈ ⟨⟨1⟩⟩_μ^λ(T)`: there exists a distribution with support
`S` in the winning region (for nonempty `S`, equivalent to every distribution with support `S`
being winning by support invariance). -/
def winSet (M : MDP Q A) (mode : SyncMode) (win : WinMode) (T S : Set Q) : Prop :=
  ∃ d₀ : PMF Q, d₀.support = S ∧ d₀ ∈ M.winRegion mode win T

/-- Characterization of `M.winSet`. -/
theorem winSet_iff (M : MDP Q A) (mode : SyncMode) (win : WinMode) (T S : Set Q) :
    M.winSet mode win T S ↔ ∃ d₀ : PMF Q, d₀.support = S ∧ d₀ ∈ M.winRegion mode win T :=
  Iff.rfl

/-- Actions `A_S(q)` available at state `q` whose successor support stays inside `S`. -/
def stayActions (M : MDP Q A) (S : Set Q) (q : Q) : Set A :=
  {a | (M.delta q a).support ⊆ S}

/-- Characterization of `M.stayActions`. -/
theorem mem_stayActions_iff (M : MDP Q A) {S : Set Q} {q : Q} {a : A} :
    a ∈ M.stayActions S q ↔ (M.delta q a).support ⊆ S := Iff.rfl

/-- A set `S ⊆ Q` is closed in `M` if every `q ∈ S` has at least one action staying in `S`. -/
def IsClosed (M : MDP Q A) (S : Set Q) : Prop :=
  ∀ q ∈ S, (M.stayActions S q).Nonempty

/-- Characterization of `M.IsClosed`. -/
theorem isClosed_iff (M : MDP Q A) {S : Set Q} :
    M.IsClosed S ↔ ∀ q ∈ S, (M.stayActions S q).Nonempty := Iff.rfl

/-- The restricted transition edge relation `E_S` on `S` using only actions in `A_S(q)`. -/
def ecEdge (M : MDP Q A) (S : Set Q) (q q' : Q) : Prop :=
  q ∈ S ∧ q' ∈ S ∧ ∃ a ∈ M.stayActions S q, q' ∈ (M.delta q a).support

/-- Characterization of `M.ecEdge`. -/
theorem ecEdge_iff (M : MDP Q A) {S : Set Q} {q q' : Q} :
    M.ecEdge S q q' ↔ q ∈ S ∧ q' ∈ S ∧ ∃ a ∈ M.stayActions S q, q' ∈ (M.delta q a).support :=
  Iff.rfl

/-- A set `S ⊆ Q` is an end-component of `M` if it is nonempty, closed, and `(S, E_S)` is strongly
connected. -/
def IsEndComponent (M : MDP Q A) (S : Set Q) : Prop :=
  S.Nonempty ∧ M.IsClosed S ∧ ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (M.ecEdge S) u v

/-- Characterization of `M.IsEndComponent`. -/
theorem isEndComponent_iff (M : MDP Q A) {S : Set Q} :
    M.IsEndComponent S ↔
      S.Nonempty ∧ M.IsClosed S ∧ ∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (M.ecEdge S) u v :=
  Iff.rfl

/-- The union `ℰ` of all end-components of `M`. -/
def endComponentUnion (M : MDP Q A) : Set Q :=
  {q | ∃ S : Set Q, M.IsEndComponent S ∧ q ∈ S}

/-- Characterization of `M.endComponentUnion`. -/
theorem mem_endComponentUnion_iff (M : MDP Q A) {q : Q} :
    q ∈ M.endComponentUnion ↔ ∃ S : Set Q, M.IsEndComponent S ∧ q ∈ S := Iff.rfl

/-- The maximal end-component `ℰ(q)` containing `q` (union of all end-components containing `q`).
-/
def maxEndComponent (M : MDP Q A) (q : Q) : Set Q :=
  ⋃ (S : Set Q) (_ : M.IsEndComponent S ∧ q ∈ S), S

/-- Characterization of `M.maxEndComponent`. -/
theorem mem_maxEndComponent_iff (M : MDP Q A) {q u : Q} :
    u ∈ M.maxEndComponent q ↔ ∃ S : Set Q, (M.IsEndComponent S ∧ q ∈ S) ∧ u ∈ S := by
  simp only [maxEndComponent, Set.mem_iUnion, exists_prop]

/-- The Markov chain obtained from an MDP `M` by fixing a memoryless strategy `f : Q → PMF A`,
using `Cslib.Probability.MarkovChain`. -/
noncomputable def toMarkovChain (M : MDP Q A) (f : Q → PMF A) :
    Cslib.Probability.MarkovChain Q where
  step q := (f q).bind (M.delta q)

/-- Transition law of `M.toMarkovChain f`. -/
@[simp] theorem toMarkovChain_apply (M : MDP Q A) (f : Q → PMF A) (q : Q) :
    M.toMarkovChain f q = (f q).bind (M.delta q) := by rfl

/-- The counter-tracking product MDP `M × [r]` on state space `Q × Fin r`, decrementing the
counter modulo `r` at each transition. -/
noncomputable def trackCounter (M : MDP Q A) (r : ℕ) [NeZero r] : MDP (Q × Fin r) A where
  delta p a :=
    let nextIdx : Fin r := ⟨(p.2.val + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩
    (M.delta p.1 a).map fun q' => (q', nextIdx)

/-- Transition law of `M.trackCounter r`. -/
theorem trackCounter_delta (M : MDP Q A) (r : ℕ) [NeZero r] (p : Q × Fin r) (a : A) :
    (M.trackCounter r).delta p a =
      (M.delta p.1 a).map fun q' =>
        (q', ⟨(p.2.val + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩) := by rfl

/-- `M.trackCounter r` has the same minimum positive transition probability as `M`. -/
theorem minPosProb_trackCounter [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (r : ℕ) [NeZero r] :
    (M.trackCounter r).minPosProb = M.minPosProb := by
  classical
  have hval : ∀ (q : Q) (i : Fin r) (a : A) (q₀ : Q),
      (M.trackCounter r).delta (q, i) a
        (q₀, ⟨(i.val + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩) = M.delta q a q₀ := by
    intro q i a q₀
    rw [M.trackCounter_delta, PMF.map_apply, tsum_eq_single q₀]
    · simp
    · intro b hb; simp [hb.symm]
  apply le_antisymm
  · unfold MDP.minPosProb
    refine Finset.le_min' _ _ _ fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨⟨q, a, q₀⟩, ht, rfl⟩
    rw [Finset.mem_filter] at ht
    let i0 : Fin r := ⟨0, NeZero.pos r⟩
    let j0 : Fin r := ⟨(i0.val + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩
    have hmem : (q₀, j0) ∈ ((M.trackCounter r).delta (q, i0) a).support := by
      rw [PMF.mem_support_iff, hval]
      exact (PMF.mem_support_iff (M.delta q a) q₀).mp ht.2
    have hle := (M.trackCounter r).minPosProb_le_of_mem_support hmem
    rwa [hval] at hle
  · unfold MDP.minPosProb
    refine Finset.le_min' _ _ _ fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨⟨⟨q, i⟩, a, ⟨q', j⟩⟩, ht, rfl⟩
    rw [Finset.mem_filter] at ht
    have hsupp := ht.2
    simp only at hsupp
    rw [M.trackCounter_delta, PMF.mem_support_map_iff] at hsupp
    rcases hsupp with ⟨q₀, hq₀, hpair⟩
    rcases Prod.mk.inj hpair with ⟨hq0', hj'⟩
    change M.minPosProb ≤ ((M.trackCounter r).delta (q, i) a (q', j)).toReal
    rw [← hq0', ← hj', hval]
    exact M.minPosProb_le_of_mem_support hq₀

end MDP

end Papers.arxiv_2204_12814
