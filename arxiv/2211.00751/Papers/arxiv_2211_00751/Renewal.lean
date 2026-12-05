module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "Collective behavior
   under catastrophes", arXiv:2211.00751 (v1), https://arxiv.org/abs/2211.00751. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GeometricSum
public import Papers.arxiv_2211_00751.Model

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Catastrophe renewal process and scalar Markov chain expectation

This module formalizes the catastrophe renewal process (Section 2.2, Proposition 1) and the
renewal representation and finite-time expectation of the underlying scalar Markov chain
(Section 2.3, equation (3)) from Rinaldo B. Schinazi,
*Collective evolution under catastrophes* (`arXiv:2211.00751`).

## Main declarations

* `Papers.arxiv_2211_00751.catastropheCount` — the counting process
  $N(t) = \sum_{s=1}^t (1 - B_s)$, together with independent-increments and
  stationary-increments theorems (`indepFun_catastropheCount_sub_catastropheCount` and
  `identDistrib_catastropheCount_sub`).
* `Papers.arxiv_2211_00751.lastCatastropheTime` and
  `Papers.arxiv_2211_00751.catastropheArrival` — the most recent catastrophe time $T_{N(t)}$
  and the $i$-th catastrophe arrival times $T_i$, together with the equivalence
  $T_n \le t \iff n \le N(t)$ (`catastropheArrival_le_iff_le_catastropheCount`).
* `Papers.arxiv_2211_00751.identDistrib_ageSinceCatastrophe_min_geometric` and
  `Papers.arxiv_2211_00751.proposition_1` — Proposition 1: $t + 1 - T_{N(t)}$ has the same law
  as $\min(G, t + 1)$ for $G \sim \mathrm{Geom}_1(1 - p)$
  (`ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)`).
* `Papers.arxiv_2211_00751.thetaProcess_eq_pow`,
  `Papers.arxiv_2211_00751.thetaProcess_eq_pow_arrival`, and
  `Papers.arxiv_2211_00751.integral_thetaProcess_eq_phiTime` — equation (3),
  $\Theta_t(u) = u^{t + 1 - T_{N(t)}}$, and $\mathbb{E}[\Theta_t(u)] = \phi_t(u)$.

## Source correspondence

* Section 2.2 (`main.tex`, lines 232–286): renewal process $T_i$,
  counting process $N(t)$, and Proposition 1.
* Section 2.3 (`main.tex`, lines 289–322): renewal formula (3) for
  $\Theta_t(u)$ and expectation $\mathbb{E}[\Theta_t(u)] = \phi_t(u)$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2211_00751

/-! ### Catastrophe counting process $N(t)$ -/

/-- Number $N(t) = \sum_{s=1}^t (1 - B_s)$ of catastrophes occurring during the first $t$ steps
(corresponding to indices $0, \dots, t - 1$ of `B`). -/
def catastropheCount (B : ℕ → Bool) (t : ℕ) : ℕ :=
  ((Finset.range t).filter fun s => B s = false).card

/-- Unfolding lemma for `catastropheCount`. -/
theorem catastropheCount_def (B : ℕ → Bool) (t : ℕ) :
    catastropheCount B t = ((Finset.range t).filter fun s => B s = false).card := by
  rw [catastropheCount]

/-- At $t = 0$, $N(0) = 0$. -/
@[simp]
theorem catastropheCount_zero (B : ℕ → Bool) : catastropheCount B 0 = 0 := by
  simp [catastropheCount]

/-- One-step increment of `catastropheCount`. -/
@[simp]
theorem catastropheCount_succ (B : ℕ → Bool) (t : ℕ) :
    catastropheCount B (t + 1) = catastropheCount B t + if B t = false then 1 else 0 := by
  simp only [catastropheCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- Monotonicity of `catastropheCount`. -/
theorem catastropheCount_mono (B : ℕ → Bool) : Monotone (catastropheCount B) := by
  intro s t hst
  induction hst with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [catastropheCount_succ]
    exact ih.trans (Nat.le_add_right _ _)

/-- For $s \le t$, $N(t) - N(s)$ counts catastrophes in $\{s, \dots, t - 1\}$. -/
theorem catastropheCount_sub_eq (B : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    catastropheCount B t - catastropheCount B s =
      ((Finset.Ico s t).filter fun r => B r = false).card := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have hico : Finset.Ico s (t + 1) = insert t (Finset.Ico s t) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [catastropheCount_succ, hico, Finset.filter_insert]
    have hle : catastropheCount B s ≤ catastropheCount B t := catastropheCount_mono B hst
    split_ifs with hBt
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega

/-- $N(t) = 0$ if and only if no catastrophe occurs before step $t$. -/
theorem catastropheCount_eq_zero_iff (B : ℕ → Bool) (t : ℕ) :
    catastropheCount B t = 0 ↔ ∀ r < t, B r = true := by
  simp only [catastropheCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_range, Bool.not_eq_false]

private theorem measurable_block_card (I : Finset ℕ) :
    Measurable[TauCeti.Probability.blockSigma (fun r (B : ℕ → Bool) => B r) (I : Set ℕ)]
      (fun B : ℕ → Bool => (I.filter fun r => B r = false).card) := by
  have hcard : (fun B : ℕ → Bool => (I.filter fun r => B r = false).card) =
      fun B => ∑ r ∈ I, if B r = false then 1 else 0 := by
    ext B
    rw [Finset.card_filter]
  rw [hcard]
  refine Finset.measurable_sum I fun r hr => ?_
  have hmeas : Measurable[TauCeti.Probability.blockSigma (fun k (B : ℕ → Bool) => B k) (I : Set ℕ)]
      (fun B : ℕ → Bool => B r) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun k (B : ℕ → Bool) => B k)
      (Finset.mem_coe.mpr hr)
  exact Measurable.ite ((measurableSet_singleton false).preimage hmeas)
    measurable_const measurable_const

/-- Measurability of $B \mapsto N(t)$ on `ℕ → Bool`. -/
theorem measurable_catastropheCount (t : ℕ) :
    Measurable fun B : ℕ → Bool => catastropheCount B t := by
  have hle := TauCeti.Probability.blockSigma_le
    (Z := fun r (B : ℕ → Bool) => B r) ((Finset.range t : Finset ℕ) : Set ℕ)
    (fun r _ => measurable_pi_apply r)
  exact (measurable_block_card (Finset.range t)).mono hle le_rfl

/-- Independent increments: $N(t) - N(s)$ is independent of $N(s)$ under `bernoulliSeqMeasure p`
whenever $s \le t$. -/
theorem indepFun_catastropheCount_sub_catastropheCount (p : unitInterval) {s t : ℕ}
    (hst : s ≤ t) :
    IndepFun (fun B => catastropheCount B t - catastropheCount B s)
      (fun B => catastropheCount B s) (bernoulliSeqMeasure p) := by
  have hsub : (fun B : ℕ → Bool => catastropheCount B t - catastropheCount B s) =
      fun B => ((Finset.Ico s t).filter fun r => B r = false).card :=
    funext fun B => catastropheCount_sub_eq B hst
  rw [hsub]
  have hind : iIndepFun (fun r (B : ℕ → Bool) => B r) (bernoulliSeqMeasure p) := by
    rw [bernoulliSeqMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)
  have hdisj : Disjoint ((Finset.Ico s t : Finset ℕ) : Set ℕ)
      ((Finset.range s : Finset ℕ) : Set ℕ) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_Ico, Finset.mem_range] at hr1 hr2
    omega
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma
    (hind.precomp Subtype.val_injective)
    (fun r _ => measurable_pi_apply r)
    hdisj
    (measurable_block_card (Finset.Ico s t))
    (measurable_block_card (Finset.range s))

/-- Stationary increments: $N(t) - N(s)$ has the same distribution as $N(t - s)$ under
`bernoulliSeqMeasure p` whenever $s \le t$. -/
theorem identDistrib_catastropheCount_sub (p : unitInterval) {s t : ℕ} (hst : s ≤ t) :
    IdentDistrib (fun B => catastropheCount B t - catastropheCount B s)
      (fun B => catastropheCount B (t - s)) (bernoulliSeqMeasure p) (bernoulliSeqMeasure p) := by
  let shift : (ℕ → Bool) → (ℕ → Bool) := fun B i => B (s + i)
  have hshift_meas : Measurable shift := by fun_prop
  have hmap_shift : (bernoulliSeqMeasure p).map shift = bernoulliSeqMeasure p := by
    simpa only [bernoulliSeqMeasure_def] using
      Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : ℕ => catastropheBernoulli p) (add_right_injective s)
  have hcomp : (fun B : ℕ → Bool => catastropheCount B t - catastropheCount B s) =
      (fun B => catastropheCount B (t - s)) ∘ shift := by
    ext B
    rw [Function.comp_apply, catastropheCount_sub_eq B hst, catastropheCount]
    refine Finset.card_bij (fun r _ => r - s) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr
      simp only [Finset.mem_filter, Finset.mem_range, shift]
      refine ⟨by omega, ?_⟩
      have hrs : s + (r - s) = r := Nat.add_sub_of_le hr.1.1
      rw [hrs]
      exact hr.2
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, shift] at hi
      refine ⟨s + i, ?_, Nat.add_sub_cancel_left s i⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.le_add_right s i, by omega⟩, hi.2⟩
  refine ⟨(measurable_catastropheCount t |>.sub (measurable_catastropheCount s)).aemeasurable,
    (measurable_catastropheCount (t - s)).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map (measurable_catastropheCount (t - s)) hshift_meas, hmap_shift]

/-! ### Most recent catastrophe time $T_{N(t)}$ and arrival times $T_i$ -/

/-- The time $T_{N(t)} \in \{0, \dots, t\}$ of the most recent catastrophe up to time $t$
($0$ if no catastrophe occurred up to time $t$). -/
@[expose] def lastCatastropheTime (B : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if B t = false then t + 1 else lastCatastropheTime B t

/-- At $t = 0$, $T_{N(0)} = 0$. -/
@[simp]
theorem lastCatastropheTime_zero (B : ℕ → Bool) : lastCatastropheTime B 0 = 0 :=
  rfl

/-- One-step update of `lastCatastropheTime`. -/
@[simp]
theorem lastCatastropheTime_succ (B : ℕ → Bool) (t : ℕ) :
    lastCatastropheTime B (t + 1) = if B t = false then t + 1 else lastCatastropheTime B t :=
  rfl

/-- Always $T_{N(t)} \le t$. -/
theorem lastCatastropheTime_le (B : ℕ → Bool) (t : ℕ) : lastCatastropheTime B t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    simp only [lastCatastropheTime_succ]
    split_ifs
    · exact le_rfl
    · exact ih.trans (Nat.le_succ t)

/-- Measurability of `lastCatastropheTime B t` in `B : ℕ → Bool`. -/
theorem measurable_lastCatastropheTime (t : ℕ) :
    Measurable fun B : ℕ → Bool => lastCatastropheTime B t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [lastCatastropheTime_succ]
    exact Measurable.ite ((measurableSet_singleton false).preimage (measurable_pi_apply t))
      measurable_const ih

/-- Helper characterizing `lastCatastropheTime B t ≤ t + 1 - s`. -/
private theorem lastCatastropheTime_le_iff (B : ℕ → Bool) {t s : ℕ} (hs1 : 1 ≤ s)
    (hst : s ≤ t + 1) :
    lastCatastropheTime B t ≤ t + 1 - s ↔ ∀ r ∈ Finset.Ico (t + 1 - s) t, B r = true := by
  induction t generalizing s with
  | zero =>
    have hs_eq : s = 1 := by omega
    subst hs_eq
    simp
  | succ t ih =>
    have hle_t : lastCatastropheTime B t ≤ t := lastCatastropheTime_le B t
    by_cases hBt : B t = false
    · simp only [lastCatastropheTime_succ, hBt, ↓reduceIte]
      constructor
      · intro h r hr
        simp only [Finset.mem_Ico] at hr
        omega
      · intro hall
        have : s = 1 := by
          by_contra hne
          have hmem : t ∈ Finset.Ico (t + 1 + 1 - s) (t + 1) := by
            simp only [Finset.mem_Ico]; omega
          have := hall t hmem
          simp [hBt] at this
        omega
    · have hBt_true : B t = true := by cases h : B t <;> simp_all
      simp only [lastCatastropheTime_succ, hBt_true, Bool.true_eq_false, ↓reduceIte]
      by_cases hs_eq : s = 1
      · subst hs_eq
        simp only [Nat.add_sub_cancel, Finset.Ico_self, Finset.notMem_empty, IsEmpty.forall_iff]
        exact ⟨fun _ _ => trivial, fun _ => hle_t.trans (by omega)⟩
      · have hs1' : 1 ≤ s - 1 := by omega
        have hst' : s - 1 ≤ t + 1 := by omega
        have heq_sub : t + 1 + 1 - s = t + 1 - (s - 1) := by omega
        rw [heq_sub, ih hs1' hst']
        constructor
        · intro hall r hr
          simp only [Finset.mem_Ico] at hr
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr.2) with hlt | rfl
          · exact hall r (Finset.mem_Ico.mpr ⟨hr.1, hlt⟩)
          · exact hBt_true
        · intro hall r hr
          simp only [Finset.mem_Ico] at hr
          exact hall r (Finset.mem_Ico.mpr ⟨hr.1, hr.2.trans (Nat.lt_succ_self t)⟩)

/-- Key renewal equivalence: for $1 \le s \le t + 1$, $t + 1 - T_{N(t)} \ge s$ if and only if
no catastrophe occurred in $\{t + 1 - s, \dots, t - 1\}$. -/
theorem le_ageSinceCatastrophe_iff (B : ℕ → Bool) {t s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ t + 1) :
    s ≤ t + 1 - lastCatastropheTime B t ↔ ∀ r ∈ Finset.Ico (t + 1 - s) t, B r = true := by
  have hle : lastCatastropheTime B t ≤ t := lastCatastropheTime_le B t
  have hsub : s ≤ t + 1 - lastCatastropheTime B t ↔ lastCatastropheTime B t ≤ t + 1 - s := by
    omega
  rw [hsub, lastCatastropheTime_le_iff B hs1 hst]

/-- The $i$-th catastrophe arrival time $T_i \in \mathbb{N} \cup \{\infty\}$, defined recursively
by $T_0 = 0$ and $T_{i+1} = \inf\{s > T_i : B_{s-1} = \mathrm{false}\}$. -/
@[expose] noncomputable def catastropheArrival (B : ℕ → Bool) : ℕ → ℕ∞
  | 0 => 0
  | i + 1 => sInf {s : ℕ∞ | catastropheArrival B i < s ∧ ∃ n : ℕ, s = (n + 1 : ℕ) ∧ B n = false}

/-- The $0$-th catastrophe time is $T_0 = 0$. -/
@[simp]
theorem catastropheArrival_zero (B : ℕ → Bool) : catastropheArrival B 0 = 0 :=
  rfl

/-- Whenever a catastrophe occurs at step $n < t$, $n + 1 \le \text{lastCatastropheTime}(B, t)$. -/
private theorem le_lastCatastropheTime_of_eq_false (B : ℕ → Bool) {n t : ℕ} (hnt : n < t)
    (hBn : B n = false) : n + 1 ≤ lastCatastropheTime B t := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [lastCatastropheTime_succ]
    split_ifs with hBt
    · omega
    · have hne : n ≠ t := fun h => by subst h; simp [hBn] at hBt
      exact ih (by omega)

/-- Exact identity $T_{N(t)} = \text{lastCatastropheTime}(B, t)$ connecting the arrival-time
sequence $T_i$ and the counting process $N(t)$ to the most recent catastrophe time. -/
theorem catastropheArrival_catastropheCount (B : ℕ → Bool) (t : ℕ) :
    catastropheArrival B (catastropheCount B t) = (lastCatastropheTime B t : ℕ∞) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [catastropheCount_succ, lastCatastropheTime_succ]
    by_cases hBt : B t = false
    · simp only [hBt, ↓reduceIte, catastropheArrival, ih]
      refine le_antisymm ?_ ?_
      · refine sInf_le ⟨?_, t, rfl, hBt⟩
        exact Nat.cast_lt.mpr (Nat.lt_succ_of_le (lastCatastropheTime_le B t))
      · refine le_sInf fun s hs => ?_
        rcases hs with ⟨hgt, n, rfl, hBn⟩
        by_contra hlt
        have hnt : n < t := by
          have : ((n + 1 : ℕ) : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
          exact Nat.succ_lt_succ_iff.mp (Nat.cast_lt.mp this)
        have hle := le_lastCatastropheTime_of_eq_false B hnt hBn
        have hlt' : lastCatastropheTime B t < n + 1 := Nat.cast_lt.mp hgt
        omega
    · simp [hBt, ih]

private theorem catastropheArrival_succ_gt_or_top (B : ℕ → Bool) (i : ℕ) :
    catastropheArrival B i < catastropheArrival B (i + 1) ∨ catastropheArrival B i = ⊤ := by
  by_cases htop : catastropheArrival B i = ⊤
  · exact Or.inr htop
  · left
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
    rw [catastropheArrival, ← hm]
    have hle_sInf : ((m + 1 : ℕ) : ℕ∞) ≤
        sInf {s : ℕ∞ | ((m : ℕ) : ℕ∞) < s ∧ ∃ n : ℕ, s = (n + 1 : ℕ) ∧ B n = false} := by
      refine le_sInf fun s hs => ?_
      rcases hs with ⟨hgt, n, rfl, _⟩
      have hmn : m < n + 1 := Nat.cast_lt.mp hgt
      exact Nat.cast_le.mpr (by omega)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hle_sInf

private theorem catastropheArrival_mono (B : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    catastropheArrival B m ≤ catastropheArrival B n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rcases catastropheArrival_succ_gt_or_top B k with hlt | htop
    · exact ih.trans hlt.le
    · have htop' : catastropheArrival B (k + 1) = ⊤ := by
        rw [catastropheArrival, htop]
        have hemp : {s : ℕ∞ | (⊤ : ℕ∞) < s ∧ ∃ n : ℕ, s = (n + 1 : ℕ) ∧ B n = false} = ∅ := by
          ext s; simp [not_top_lt]
        rw [hemp, sInf_empty]
      rw [htop']
      exact le_top

private theorem lt_catastropheArrival_catastropheCount_succ (B : ℕ → Bool) (t : ℕ) :
    (t : ℕ∞) < catastropheArrival B (catastropheCount B t + 1) := by
  rw [catastropheArrival, catastropheArrival_catastropheCount]
  have hle_sInf : ((t + 1 : ℕ) : ℕ∞) ≤
      sInf {s : ℕ∞ | (lastCatastropheTime B t : ℕ∞) < s ∧
        ∃ n : ℕ, s = (n + 1 : ℕ) ∧ B n = false} := by
    refine le_sInf fun s hs => ?_
    rcases hs with ⟨hgt, n, rfl, hBn⟩
    by_contra hlt
    have hnt : n < t := by
      have : ((n + 1 : ℕ) : ℕ∞) < ((t + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
      exact Nat.succ_lt_succ_iff.mp (Nat.cast_lt.mp this)
    have hle := le_lastCatastropheTime_of_eq_false B hnt hBn
    have hlt' : lastCatastropheTime B t < n + 1 := Nat.cast_lt.mp hgt
    omega
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self t)) hle_sInf

/-- Equivalence $T_n \le t \iff n \le N(t)$ relating catastrophe arrival times and counts. -/
theorem catastropheArrival_le_iff_le_catastropheCount (B : ℕ → Bool) (n t : ℕ) :
    catastropheArrival B n ≤ (t : ℕ∞) ↔ n ≤ catastropheCount B t := by
  constructor
  · intro h
    by_contra hlt_n
    have hsucc : catastropheCount B t + 1 ≤ n := by omega
    have hcontra := lt_of_lt_of_le (lt_catastropheArrival_catastropheCount_succ B t)
      ((catastropheArrival_mono B hsucc).trans h)
    exact lt_irrefl _ hcontra
  · intro h
    refine (catastropheArrival_mono B h).trans ?_
    rw [catastropheArrival_catastropheCount]
    exact Nat.cast_le.mpr (lastCatastropheTime_le B t)

/-- Characterization $N(t) = n \iff T_n \le t < T_{n+1}$. -/
theorem catastropheCount_eq_iff_catastropheArrival (B : ℕ → Bool) (t n : ℕ) :
    catastropheCount B t = n ↔
      catastropheArrival B n ≤ (t : ℕ∞) ∧ (t : ℕ∞) < catastropheArrival B (n + 1) := by
  rw [catastropheArrival_le_iff_le_catastropheCount, ← not_le,
    catastropheArrival_le_iff_le_catastropheCount]
  omega

/-! ### Proposition 1 and Section 2.3 scalar Markov chain expectation -/

private theorem symm_ne_zero_of_ne_one {p : unitInterval} (hp : p ≠ 1) :
    unitInterval.symm p ≠ 0 := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (Subtype.coe_ne_coe.mpr hp)
  intro h
  have hval : (unitInterval.symm p : ℝ) = (0 : ℝ) := congrArg Subtype.val h
  rw [unitInterval.coe_symm_eq] at hval
  linarith

/-- Upper-tail probability $\mathbb{P}(G \ge s) = p^{s - 1}$ for $s \ge 1$ when $G$ has the
1-based geometric law `ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)` with
parameter $1 - p$ ($p \ne 1$). -/
theorem shiftedGeometricMeasure_symm_real_Ici {p : unitInterval} (hp : p ≠ 1) {s : ℕ}
    (hs : 1 ≤ s) :
    (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)).real (Set.Ici s) =
      (p : ℝ) ^ (s - 1) := by
  have hsymm := symm_ne_zero_of_ne_one hp
  have hset : Set.Ici s = {k : ℕ | (s - 1) + 1 ≤ k} := by
    ext k
    simp only [Set.mem_Ici, Set.mem_ofPred_eq]
    omega
  rw [hset, ProbabilityTheory.shiftedGeometricMeasure_real_Ici hsymm (s - 1)]
  simp [unitInterval.coe_symm_eq]

/-- Truncated upper-tail probability $\mathbb{P}(\min(G, t + 1) \ge s) = p^{s - 1}$ for
$1 \le s \le t + 1$ and $p \ne 1$. -/
theorem shiftedGeometricMeasure_symm_min_real_Ici {p : unitInterval} (hp : p ≠ 1) {t s : ℕ}
    (hs1 : 1 ≤ s) (hst : s ≤ t + 1) :
    (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)).real
      {k : ℕ | s ≤ min k (t + 1)} = (p : ℝ) ^ (s - 1) := by
  have hset : {k : ℕ | s ≤ min k (t + 1)} = Set.Ici s := by
    ext k
    simp only [Set.mem_ofPred_eq, le_min_iff, Set.mem_Ici]
    exact ⟨fun h => h.1, fun h => ⟨h, hst⟩⟩
  rw [hset, shiftedGeometricMeasure_symm_real_Ici hp hs1]

/-- Tail probability $\mathbb{P}(t + 1 - T_{N(t)} \ge s) = p^{s - 1}$ for $1 \le s \le t + 1$
under `bernoulliSeqMeasure p`. -/
theorem bernoulliSeqMeasure_age_real_Ici (p : unitInterval) {t s : ℕ}
    (hs1 : 1 ≤ s) (hst : s ≤ t + 1) :
    (bernoulliSeqMeasure p).real {B : ℕ → Bool | s ≤ t + 1 - lastCatastropheTime B t} =
      (p : ℝ) ^ (s - 1) := by
  have hset : {B : ℕ → Bool | s ≤ t + 1 - lastCatastropheTime B t} =
      Set.pi (Finset.Ico (t + 1 - s) t : Set ℕ) (fun _ => ({true} : Set Bool)) := by
    ext B
    simp only [Set.mem_ofPred_eq, le_ageSinceCatastrophe_iff B hs1 hst, Set.mem_pi,
      Finset.mem_coe, mem_singleton_iff]
  have hcard : t - (t + 1 - s) = s - 1 := by omega
  rw [hset, bernoulliSeqMeasure_def, measureReal_def, Measure.infinitePi_pi]
  · simp only [catastropheBernoulli_singleton_true, Finset.prod_const, Nat.card_Ico, hcard]
    rw [← ENNReal.ofReal_pow p.2.1 (s - 1), ENNReal.toReal_ofReal (pow_nonneg p.2.1 (s - 1))]
  · intro _ _; exact measurableSet_singleton true

/-- Point-mass probabilities for the age $t + 1 - T_{N(t)}$ since the last catastrophe:
$\mathbb{P}(t + 1 - T_{N(t)} = k) = (1 - p) p^{k - 1}$ for $1 \le k \le t$ and $p^t$ for
$k = t + 1$. -/
theorem bernoulliSeqMeasure_age_singleton (p : unitInterval) {t k : ℕ}
    (hk1 : 1 ≤ k) (hkt : k ≤ t + 1) :
    (bernoulliSeqMeasure p).real {B : ℕ → Bool | t + 1 - lastCatastropheTime B t = k} =
      if k ≤ t then (1 - (p : ℝ)) * (p : ℝ) ^ (k - 1) else (p : ℝ) ^ t := by
  have hage_meas : Measurable fun B : ℕ → Bool => t + 1 - lastCatastropheTime B t :=
    Measurable.of_discrete.comp (measurable_lastCatastropheTime t)
  by_cases hkt' : k ≤ t
  · rw [ite_eq_left hkt']
    have hset : {B : ℕ → Bool | t + 1 - lastCatastropheTime B t = k} =
        {B : ℕ → Bool | k ≤ t + 1 - lastCatastropheTime B t} \
          {B : ℕ → Bool | k + 1 ≤ t + 1 - lastCatastropheTime B t} := by
      ext B; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
    have hsub : {B : ℕ → Bool | k + 1 ≤ t + 1 - lastCatastropheTime B t} ⊆
        {B : ℕ → Bool | k ≤ t + 1 - lastCatastropheTime B t} := by
      intro B hB; simp only [Set.mem_ofPred_eq] at hB ⊢; omega
    have hm : MeasurableSet {B : ℕ → Bool | k + 1 ≤ t + 1 - lastCatastropheTime B t} :=
      hage_meas measurableSet_Ici
    rw [hset, measureReal_sdiff hsub hm (measure_ne_top _ _),
      bernoulliSeqMeasure_age_real_Ici p hk1 hkt,
      bernoulliSeqMeasure_age_real_Ici p (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
    have hpow : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ]
    rw [hpow]
    ring
  · have hkeq : k = t + 1 := by omega
    rw [ite_eq_right hkt', hkeq]
    have hset : {B : ℕ → Bool | t + 1 - lastCatastropheTime B t = t + 1} =
        {B : ℕ → Bool | t + 1 ≤ t + 1 - lastCatastropheTime B t} := by
      ext B
      have := lastCatastropheTime_le B t
      simp only [Set.mem_ofPred_eq]; omega
    rw [hset, bernoulliSeqMeasure_age_real_Ici p (by omega) le_rfl]
    simp

/-- Distributional identity between the age $t + 1 - T_{N(t)}$ since the last catastrophe and
$\min(G, t + 1)$ for $G \sim \mathrm{Geom}_1(1 - p)$ ($p \ne 1$). -/
theorem identDistrib_ageSinceCatastrophe_min_geometric {p : unitInterval} (hp : p ≠ 1) (t : ℕ) :
    IdentDistrib (fun B : ℕ → Bool => t + 1 - lastCatastropheTime B t)
      (fun k : ℕ => min k (t + 1)) (bernoulliSeqMeasure p)
      (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)) := by
  have hage_meas : Measurable fun B : ℕ → Bool => t + 1 - lastCatastropheTime B t :=
    Measurable.of_discrete.comp (measurable_lastCatastropheTime t)
  refine ⟨hage_meas.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  refine Measure.ext_of_Iic _ _ fun n => ?_
  rw [Measure.map_apply hage_meas measurableSet_Iic,
    Measure.map_apply Measurable.of_discrete measurableSet_Iic]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, ← measureReal_def]
  have h1 : ∀ B : ℕ → Bool, 1 ≤ t + 1 - lastCatastropheTime B t ∧
      t + 1 - lastCatastropheTime B t ≤ t + 1 := fun B => by
    have := lastCatastropheTime_le B t; omega
  by_cases hn0 : n = 0
  · subst hn0
    have he1 : (fun B : ℕ → Bool => t + 1 - lastCatastropheTime B t) ⁻¹' Set.Iic 0 = ∅ := by
      ext B
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      have := (h1 B).1; omega
    have he2 : (fun k : ℕ => min k (t + 1)) ⁻¹' Set.Iic 0 = {0} := by
      ext k; simp only [mem_preimage, mem_Iic, min_le_iff, mem_singleton_iff]; omega
    rw [he1, he2, measureReal_empty, measureReal_def, shiftedGeometricMeasure_singleton_zero,
      ENNReal.toReal_zero]
  · by_cases hnt : t + 1 ≤ n
    · have hu1 : (fun B : ℕ → Bool => t + 1 - lastCatastropheTime B t) ⁻¹' Set.Iic n =
          Set.univ := by
        ext B; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; exact (h1 B).2.trans hnt
      have hu2 : (fun k : ℕ => min k (t + 1)) ⁻¹' Set.Iic n = Set.univ := by
        ext k; simp only [mem_preimage, mem_Iic, min_le_iff, mem_univ, iff_true]; exact Or.inr hnt
      rw [hu1, hu2, probReal_univ, probReal_univ]
    · have hs1 : 1 ≤ n + 1 := by omega
      have hst : n + 1 ≤ t + 1 := by omega
      have hc1 : (fun B : ℕ → Bool => t + 1 - lastCatastropheTime B t) ⁻¹' Set.Iic n =
          ({B : ℕ → Bool | n + 1 ≤ t + 1 - lastCatastropheTime B t})ᶜ := by
        ext B; simp only [mem_preimage, mem_Iic, mem_compl_iff, Set.mem_ofPred_eq]; omega
      have hc2 : (fun k : ℕ => min k (t + 1)) ⁻¹' Set.Iic n =
          ({k : ℕ | n + 1 ≤ min k (t + 1)})ᶜ := by
        ext k; simp only [mem_preimage, mem_Iic, mem_compl_iff, Set.mem_ofPred_eq]; omega
      have hm1 : MeasurableSet {B : ℕ → Bool | n + 1 ≤ t + 1 - lastCatastropheTime B t} :=
        hage_meas measurableSet_Ici
      rw [hc1, hc2, probReal_compl_eq_one_sub hm1,
        probReal_compl_eq_one_sub MeasurableSet.of_discrete,
        bernoulliSeqMeasure_age_real_Ici p hs1 hst,
        shiftedGeometricMeasure_symm_min_real_Ici hp hs1 hst]

/-- Proposition 1 (`arXiv:2211.00751`, Section 2.2): for $t > 0$ ($1 \le t$) and $p \ne 1$,
$t + 1 - T_{N(t)}$ has the same distribution as $\min(G, t + 1)$ where $G$ is a 1-based
geometric random variable with parameter $1 - p$. -/
theorem proposition_1 {p : unitInterval} (hp : p ≠ 1) {t : ℕ} (_ht : 1 ≤ t) :
    IdentDistrib (fun B : ℕ → Bool => t + 1 - (catastropheArrival B (catastropheCount B t)).toNat)
      (fun k : ℕ => min k (t + 1)) (bernoulliSeqMeasure p)
      (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)) := by
  have hfun : (fun B : ℕ → Bool => t + 1 - (catastropheArrival B (catastropheCount B t)).toNat) =
      fun B : ℕ → Bool => t + 1 - lastCatastropheTime B t := by
    ext B
    simp [catastropheArrival_catastropheCount]
  rw [hfun]
  exact identDistrib_ageSinceCatastrophe_min_geometric hp t

/-- Renewal representation (equation (3) in `arXiv:2211.00751`, Section 2.3):
$\Theta_t(u) = u^{t + 1 - T_{N(t)}}$ for all $t \ge 0$ when $\Theta_0(u) = u$. -/
theorem thetaProcess_eq_pow (u : ℝ) (B : ℕ → Bool) (t : ℕ) :
    thetaProcess u u B t = u ^ (t + 1 - lastCatastropheTime B t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hle := lastCatastropheTime_le B t
    simp only [thetaProcess_succ, lastCatastropheTime_succ]
    cases hBt : B t
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false]
      rw [ih, ← pow_succ']
      congr 1
      omega

/-- Renewal representation (equation (3)) expressed directly via `catastropheArrival` and
`catastropheCount`. -/
theorem thetaProcess_eq_pow_arrival (u : ℝ) (B : ℕ → Bool) (t : ℕ) :
    thetaProcess u u B t =
      u ^ (t + 1 - (catastropheArrival B (catastropheCount B t)).toNat) := by
  simp [thetaProcess_eq_pow, catastropheArrival_catastropheCount]

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hboth : Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      obtain ⟨hint_s, heq_s⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hint_a := hf a (Finset.mem_insert_self a s)
      simp only [Finset.sum_insert ha]
      exact ⟨hint_a.add hint_s, (integral_add hint_a hint_s).trans (by rw [heq_s])⟩
  exact hboth.2

/-- Expected value $\mathbb{E}[\Theta_t(u)] = \phi_t(u)$ (Section 2.3 in `arXiv:2211.00751`)
whenever $u p \ne 1$. -/
theorem integral_thetaProcess_eq_phiTime (p : unitInterval) {u : ℝ} (hup : u * (p : ℝ) ≠ 1)
    (t : ℕ) :
    ∫ B, thetaProcess u u B t ∂(bernoulliSeqMeasure p) = phiTime (p : ℝ) t u := by
  let A : (ℕ → Bool) → ℕ := fun B => t + 1 - lastCatastropheTime B t
  have hA_meas : Measurable A :=
    Measurable.of_discrete.comp (measurable_lastCatastropheTime t)
  have hdecomp : ∀ B : ℕ → Bool, thetaProcess u u B t =
      ∑ k ∈ Finset.Icc 1 (t + 1), (A ⁻¹' {k}).indicator (fun _ => u ^ k) B := by
    intro B
    rw [thetaProcess_eq_pow]
    have hmem : A B ∈ Finset.Icc 1 (t + 1) := by
      have hle := lastCatastropheTime_le B t
      simp only [A, Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (A B)]
    · simp [A]
    · intro k _ hkne
      simp [hkne.symm]
    · intro hnot; exact absurd hmem hnot
  have hint : ∀ k ∈ Finset.Icc 1 (t + 1),
      Integrable ((A ⁻¹' {k}).indicator (fun _ => u ^ k))
        (bernoulliSeqMeasure p) := fun k _ =>
    (integrable_const _).indicator (hA_meas (measurableSet_singleton k))
  simp_rw [hdecomp]
  rw [integral_finset_sum_real _ hint,
    Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le t))]
  have hpre : ∀ k, A ⁻¹' {k} = {B : ℕ → Bool | t + 1 - lastCatastropheTime B t = k} := fun _ => rfl
  have hterm : ∀ k ∈ Finset.Icc 1 t,
      (∫ B, (A ⁻¹' {k}).indicator (fun _ => u ^ k) B ∂(bernoulliSeqMeasure p)) =
        u ^ k * (1 - (p : ℝ)) * (p : ℝ) ^ (k - 1) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkt⟩
    rw [integral_indicator_const _ (hA_meas (measurableSet_singleton k)), smul_eq_mul, hpre,
      bernoulliSeqMeasure_age_singleton p hk1 (hkt.trans (Nat.le_succ t)), ite_eq_left hkt]
    ring
  rw [Finset.sum_congr rfl hterm,
    integral_indicator_const _ (hA_meas (measurableSet_singleton (t + 1))), smul_eq_mul, hpre,
    bernoulliSeqMeasure_age_singleton p (by omega) le_rfl,
    ite_eq_right (Nat.not_succ_le_self t), mul_comm, phiTime_eq_sum hup t]

/-- General probability space version of Proposition 1 (`arXiv:2211.00751`, Section 2.2): on any
probability space carrying an i.i.d. Bernoulli($p$) environment sequence `B` ($p \ne 1$),
$t + 1 - T_{N(t)}$ has the same law as $\min(G, t + 1)$ for $G \sim \mathrm{Geom}_1(1 - p)$. -/
theorem proposition_1_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} (hp : p ≠ 1) {B : Ω → ℕ → Bool}
    (hB : Measurable B) (hB_law : P.map B = bernoulliSeqMeasure p) {t : ℕ} (ht : 1 ≤ t) :
    IdentDistrib
      (fun ω => t + 1 - (catastropheArrival (B ω) (catastropheCount (B ω) t)).toNat)
      (fun k : ℕ => min k (t + 1)) P
      (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)) := by
  let g : (ℕ → Bool) → ℕ := fun b => t + 1 - (catastropheArrival b (catastropheCount b t)).toNat
  have hg : Measurable g := by
    simp only [g, catastropheArrival_catastropheCount]
    exact measurable_const.sub (measurable_lastCatastropheTime t)
  refine ⟨(hg.comp hB).aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
  change P.map (g ∘ B) = _
  rw [← Measure.map_map hg hB, hB_law]
  exact (proposition_1 hp ht).map_eq

/-- Unconditional non-degenerate witness for Proposition 1 and $\mathbb{E}[\Theta_t(u)] = \phi_t(u)$
at $p = 1/2$, $u = 1/2$, and $t = 1$. -/
theorem renewal_nonvacuity :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    p ≠ 1 ∧
      IdentDistrib
        (fun B : ℕ → Bool => 1 + 1 - (catastropheArrival B (catastropheCount B 1)).toNat)
        (fun k : ℕ => min k (1 + 1)) (bernoulliSeqMeasure p)
        (ProbabilityTheory.shiftedGeometricMeasure (unitInterval.symm p)) ∧
      ∫ B, thetaProcess (1 / 2) (1 / 2) B 1 ∂(bernoulliSeqMeasure p) =
        phiTime (p : ℝ) 1 (1 / 2) := by
  intro p
  have hp : p ≠ 1 := by
    intro h
    have hval : (p : ℝ) = (1 : ℝ) := congrArg Subtype.val h
    norm_num [p] at hval
  refine ⟨hp, proposition_1 hp le_rfl, integral_thetaProcess_eq_phiTime p (by norm_num [p]) 1⟩

end Papers.arxiv_2211_00751
