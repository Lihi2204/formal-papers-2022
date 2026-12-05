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

public import Papers.arxiv_2204_12814.AlwaysStronglySync

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Adversarial (Positive and Bounded) Synchronizing Objectives

This module formalizes Section 6.1 of Doyen and van den Bogaard (`arXiv:2204.12814`):

* **Remark 3** (`rem:expressiveness`): inclusions between synchronizing modes (`always ⊆ strongly
  ⊆ weakly ⊆ event`), `bounded ⊆ positive`, coincidence `winRegion .event .positive =
  winRegion .event .bounded`, and `winRegion .always .bounded = winRegion .always .positive ∩
  winRegion .strongly .bounded`.
* **Uniform strategy `Strategy.uniform` and graph characterizations**: reduction of positive
  winning in all four modes to `Strategy.uniform`, eventual periodicity of `Supp(M_i^{σ_u})` with
  `k₀ + p ≤ 2^n`, reachability for positive/bounded eventually, reachable cycle leading to `T` for
  positive weakly (plus a compiling 3-state counterexample
  `positive_weakly_self_cycle_counterexample` showing that `main.tex` L1671–1672's requirement of
  a cycle through `q ∈ T` itself is strictly stronger), and `∀ i ≥ 2^n` for positive strongly.
* **Freezing strategy `M.freezingStrategy` and Lemma 6** (`lem:pos-bounded`): key support identity
  `Supp(M_i^{σ_f}) ∩ ℰ = Supp(M_i^{σ_u}) ∩ ℰ` for `i ≥ 2^n`, uniform positive lower bound on
  end-component states under `σ_f`, equivalences (a), (b), (c) of Lemma 6, and the reachability-of-
  `ℰ ∩ T` characterization of boundedly weakly synchronizing MDPs.
* **Figure 1 (`fig:mc`) separation witness**: 2-state Markov chain separating positive and bounded
  winning for all synchronizing modes except eventually.

## Main definitions

* `WalkRel`: exact-length directed walks along a binary relation.
* `MDP.uniformEdge`, `MDP.uniformPost`: underlying transition graph under `Strategy.uniform`.
* `MDP.ecStayDist`, `MDP.ecStayStrategy`, `MDP.freezingStrategy`: end-component staying strategy
  `σ_ℰ` and freezing strategy `σ_f` (playing `σ_u` for `2^n` steps, then `σ_ℰ`).
* `fig1MDP`: the two-state Markov chain of Figure 1 (`fig:mc`).

## Main results

* `MDP.winRegion_always_subset_strongly`, `MDP.winRegion_strongly_subset_weakly`,
  `MDP.winRegion_weakly_subset_event`, `MDP.winRegion_bounded_subset_positive`,
  `MDP.winRegion_event_positive_eq_bounded`, `MDP.winRegion_always_bounded_eq_inter`:
  **Remark 3** (`rem:expressiveness`).
* `MDP.mem_winRegion_positive_iff_uniform`, `MDP.mem_winRegion_event_positive_iff_reach`,
  `MDP.mem_winRegion_weakly_positive_iff_reach_cycle`,
  `MDP.mem_winRegion_strongly_positive_iff_uniform`: positive synchronizing characterizations.
* `positive_weakly_self_cycle_counterexample`: 3-state disproof of the prose cycle-through-`T`
  criterion on `main.tex` L1671–1672.
* `MDP.support_freezingStrategy_inter_ec_eq`, `MDP.freezingStrategy_ec_lower_bound`: key support
  identity and uniform end-component mass bound for the freezing strategy.
* `MDP.mem_winRegion_always_positive_iff_uniform`,
  `MDP.mem_winRegion_strongly_bounded_iff_uniform`,
  `MDP.mem_winRegion_always_bounded_iff_uniform`: **Lemma 6** (`lem:pos-bounded`, (a)–(c)).
* `MDP.mem_winRegion_weakly_bounded_iff_reach_ec`, `MDP.event_bounded_explicit_bound`:
  boundedly weakly synchronizing characterization and explicit eventually bound.
* `fig1_positive_not_bounded`: Figure 1 (`fig:mc`) strict separation witness.
-/

open Filter
open scoped ENNReal

public section

namespace Papers.arxiv_2204_12814

section Remark3

variable {Q A : Type*}

private theorem isSyncSeq_always_imp_strongly {P : PMF Q → Prop} {seq : ℕ → PMF Q}
    (h : IsSyncSeq .always P seq) : IsSyncSeq .strongly P seq :=
  isSyncSeq_strongly_iff.mpr ⟨0, fun i _ => isSyncSeq_always_iff.mp h i⟩

private theorem isSyncSeq_strongly_imp_weakly {P : PMF Q → Prop} {seq : ℕ → PMF Q}
    (h : IsSyncSeq .strongly P seq) : IsSyncSeq .weakly P seq := by
  obtain ⟨N, hN⟩ := isSyncSeq_strongly_iff.mp h
  exact isSyncSeq_weakly_iff.mpr fun M => ⟨max M N, le_max_left M N, hN _ (le_max_right M N)⟩

private theorem isSyncSeq_weakly_imp_event {P : PMF Q → Prop} {seq : ℕ → PMF Q}
    (h : IsSyncSeq .weakly P seq) : IsSyncSeq .event P seq := by
  obtain ⟨i, _, hi⟩ := isSyncSeq_weakly_iff.mp h 0
  exact isSyncSeq_event_iff.mpr ⟨i, hi⟩

private theorem winRegion_mono_mode (M : MDP Q A) {m₁ m₂ : SyncMode}
    (hm : ∀ {P : PMF Q → Prop} {seq : ℕ → PMF Q}, IsSyncSeq m₁ P seq → IsSyncSeq m₂ P seq)
    (win : WinMode) (T : Set Q) : M.winRegion m₁ win T ⊆ M.winRegion m₂ win T := by
  intro d₀ h
  cases win with
  | sure =>
    rcases (M.mem_winRegion_sure_iff m₁ T d₀).mp h with ⟨σ, hσ⟩
    exact (M.mem_winRegion_sure_iff m₂ T d₀).mpr ⟨σ, hm hσ⟩
  | almost =>
    rcases (M.mem_winRegion_almost_iff m₁ T d₀).mp h with ⟨σ, hσ⟩
    exact (M.mem_winRegion_almost_iff m₂ T d₀).mpr ⟨σ, fun ε hε => hm (hσ ε hε)⟩
  | limit =>
    exact (M.mem_winRegion_limit_iff m₂ T d₀).mpr fun ε hε =>
      let ⟨σ, hσ⟩ := (M.mem_winRegion_limit_iff m₁ T d₀).mp h ε hε; ⟨σ, hm hσ⟩
  | positive =>
    rcases (M.mem_winRegion_positive_iff m₁ T d₀).mp h with ⟨σ, hσ⟩
    exact (M.mem_winRegion_positive_iff m₂ T d₀).mpr ⟨σ, hm hσ⟩
  | bounded =>
    rcases (M.mem_winRegion_bounded_iff m₁ T d₀).mp h with ⟨σ, ε, hε, hσ⟩
    exact (M.mem_winRegion_bounded_iff m₂ T d₀).mpr ⟨σ, ε, hε, hm hσ⟩

/-- **Remark 3 (`rem:expressiveness`)**: Always synchronizing implies strongly synchronizing for
every winning mode. -/
theorem MDP.winRegion_always_subset_strongly (M : MDP Q A) (win : WinMode) (T : Set Q) :
    M.winRegion .always win T ⊆ M.winRegion .strongly win T :=
  winRegion_mono_mode M isSyncSeq_always_imp_strongly win T

/-- **Remark 3 (`rem:expressiveness`)**: Strongly synchronizing implies weakly synchronizing for
every winning mode. -/
theorem MDP.winRegion_strongly_subset_weakly (M : MDP Q A) (win : WinMode) (T : Set Q) :
    M.winRegion .strongly win T ⊆ M.winRegion .weakly win T :=
  winRegion_mono_mode M isSyncSeq_strongly_imp_weakly win T

/-- **Remark 3 (`rem:expressiveness`)**: Weakly synchronizing implies eventually synchronizing for
every winning mode. -/
theorem MDP.winRegion_weakly_subset_event (M : MDP Q A) (win : WinMode) (T : Set Q) :
    M.winRegion .weakly win T ⊆ M.winRegion .event win T :=
  winRegion_mono_mode M isSyncSeq_weakly_imp_event win T

/-- **Remark 3 (`rem:expressiveness`)**: Bounded winning implies positive winning for every
synchronizing mode. -/
theorem MDP.winRegion_bounded_subset_positive (M : MDP Q A) (mode : SyncMode) (T : Set Q) :
    M.winRegion mode .bounded T ⊆ M.winRegion mode .positive T := by
  intro d₀ h
  rcases (M.mem_winRegion_bounded_iff mode T d₀).mp h with ⟨σ, ε, hε, hσ⟩
  rw [M.mem_winRegion_positive_iff]
  refine ⟨σ, ?_⟩
  have hlt : ∀ i, IsStrictlyPSynchronized ε T (M.dist d₀ σ i) →
      IsStrictlyPSynchronized 0 T (M.dist d₀ σ i) := fun i hi =>
    isStrictlyPSynchronized_iff.mpr (hε.trans (isStrictlyPSynchronized_iff.mp hi))
  cases mode with
  | always => exact isSyncSeq_always_iff.mpr fun i => hlt i (isSyncSeq_always_iff.mp hσ i)
  | event =>
    obtain ⟨i, hi⟩ := isSyncSeq_event_iff.mp hσ
    exact isSyncSeq_event_iff.mpr ⟨i, hlt i hi⟩
  | weakly =>
    exact isSyncSeq_weakly_iff.mpr fun N =>
      let ⟨i, hiN, hi⟩ := isSyncSeq_weakly_iff.mp hσ N; ⟨i, hiN, hlt i hi⟩
  | strongly =>
    obtain ⟨N, hN⟩ := isSyncSeq_strongly_iff.mp hσ
    exact isSyncSeq_strongly_iff.mpr ⟨N, fun i hi => hlt i (hN i hi)⟩

/-- **Remark 3 (`rem:expressiveness`)**: Positive and bounded eventually synchronizing winning
regions coincide: `⟨⟨>0⟩⟩^event(T) = ⟨⟨>0⟩⟩_bound^event(T)`. -/
theorem MDP.winRegion_event_positive_eq_bounded (M : MDP Q A) (T : Set Q) :
    M.winRegion .event .positive T = M.winRegion .event .bounded T := by
  refine Set.Subset.antisymm ?_ (M.winRegion_bounded_subset_positive .event T)
  intro d₀ h
  rcases (M.mem_winRegion_positive_iff .event T d₀).mp h with ⟨σ, hσ⟩
  obtain ⟨i, hi⟩ := isSyncSeq_event_iff.mp hσ
  have hpos : 0 < probMass (M.dist d₀ σ i) T := isStrictlyPSynchronized_iff.mp hi
  exact (M.mem_winRegion_bounded_iff .event T d₀).mpr
    ⟨σ, probMass (M.dist d₀ σ i) T / 2, by linarith,
      isSyncSeq_event_iff.mpr ⟨i, isStrictlyPSynchronized_iff.mpr (by linarith)⟩⟩

/-- **Remark 3 (`rem:expressiveness`)**: Boundedly always synchronizing equals the intersection of
positively always synchronizing and boundedly strongly synchronizing. -/
theorem MDP.winRegion_always_bounded_eq_inter [Finite Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    M.winRegion .always .bounded T =
      M.winRegion .always .positive T ∩ M.winRegion .strongly .bounded T := by
  refine Set.Subset.antisymm
    (Set.subset_inter (M.winRegion_bounded_subset_positive .always T)
      (M.winRegion_always_subset_strongly .bounded T)) ?_
  rintro d₀ ⟨hpos, hbnd⟩
  rcases (M.mem_winRegion_positive_iff .always T d₀).mp hpos with ⟨σ₁, hσ₁⟩
  rcases (M.mem_winRegion_bounded_iff .strongly T d₀).mp hbnd with ⟨σ₂, ε, hε, hσ₂⟩
  obtain ⟨N, hN⟩ := isSyncSeq_strongly_iff.mp hσ₂
  obtain ⟨σ, hσ⟩ := M.exists_strategy_probMass_midpoint d₀ σ₁ σ₂
  rw [M.mem_winRegion_bounded_iff]
  by_cases hN0 : N = 0
  · refine ⟨σ, ε / 2, by linarith, isSyncSeq_always_iff.mpr fun i =>
      isStrictlyPSynchronized_iff.mpr ?_⟩
    rw [hσ i T]
    have h1 : 0 ≤ probMass (M.dist d₀ σ₁ i) T := probMass_nonneg _ _
    have h2 : ε < probMass (M.dist d₀ σ₂ i) T := isStrictlyPSynchronized_iff.mp (hN i (by omega))
    linarith
  · have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN0
    let m₁ := (Finset.range N).inf' hne fun i => probMass (M.dist d₀ σ₁ i) T
    have hm₁_pos : 0 < m₁ := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact isStrictlyPSynchronized_iff.mp (isSyncSeq_always_iff.mp hσ₁ i)
    let ε' := min (ε / 2) (m₁ / 4)
    refine ⟨σ, ε', lt_min (by linarith) (by linarith), isSyncSeq_always_iff.mpr fun i =>
      isStrictlyPSynchronized_iff.mpr ?_⟩
    rw [hσ i T]
    by_cases hi : i < N
    · have hle : m₁ ≤ probMass (M.dist d₀ σ₁ i) T :=
        Finset.inf'_le (f := fun j => probMass (M.dist d₀ σ₁ j) T) (Finset.mem_range.mpr hi)
      have h2 : 0 ≤ probMass (M.dist d₀ σ₂ i) T := probMass_nonneg _ _
      have hε' : ε' ≤ m₁ / 4 := min_le_right _ _
      linarith
    · have h1 : 0 ≤ probMass (M.dist d₀ σ₁ i) T := probMass_nonneg _ _
      have h2 : ε < probMass (M.dist d₀ σ₂ i) T :=
        isStrictlyPSynchronized_iff.mp (hN i (by omega))
      have hε' : ε' ≤ ε / 2 := min_le_left _ _
      linarith

end Remark3

section UniformStrategyGraph

variable {Q A : Type*}

/-- Exact-length directed walks along a relation `R : Q → Q → Prop`. -/
def WalkRel (R : Q → Q → Prop) : ℕ → Q → Q → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, WalkRel R k u w ∧ R w v

/-- Unfolding `WalkRel R 0`. -/
@[simp] theorem walkRel_zero (R : Q → Q → Prop) (u v : Q) : WalkRel R 0 u v ↔ u = v := Iff.rfl

/-- Unfolding `WalkRel R (k + 1)`. -/
@[simp] theorem walkRel_succ (R : Q → Q → Prop) (k : ℕ) (u v : Q) :
    WalkRel R (k + 1) u v ↔ ∃ w, WalkRel R k u w ∧ R w v := Iff.rfl

/-- Concatenation of exact-length walks. -/
theorem walkRel_add {R : Q → Q → Prop} {k₁ k₂ : ℕ} {u v w : Q}
    (h₁ : WalkRel R k₁ u v) (h₂ : WalkRel R k₂ v w) : WalkRel R (k₁ + k₂) u w := by
  induction k₂ generalizing w with
  | zero => exact h₂ ▸ h₁
  | succ k₂ ih =>
    rcases h₂ with ⟨x, hvx, hxw⟩
    exact ⟨x, ih hvx, hxw⟩

/-- Splitting an exact-length walk at an intermediate position. -/
theorem walkRel_add_iff {R : Q → Q → Prop} {k₁ k₂ : ℕ} {u w : Q} :
    WalkRel R (k₁ + k₂) u w ↔ ∃ v, WalkRel R k₁ u v ∧ WalkRel R k₂ v w := by
  constructor
  · induction k₂ generalizing w with
    | zero => intro h; exact ⟨w, h, rfl⟩
    | succ k₂ ih =>
      rintro ⟨x, hux, hxw⟩
      obtain ⟨v, huv, hvx⟩ := ih hux
      exact ⟨v, huv, ⟨x, hvx, hxw⟩⟩
  · rintro ⟨v, h₁, h₂⟩; exact walkRel_add h₁ h₂

/-- A walk of length `1` is a single edge. -/
theorem walkRel_one_iff {R : Q → Q → Prop} {u v : Q} : WalkRel R 1 u v ↔ R u v := by
  simp

/-- Monotonicity of `WalkRel` in the underlying edge relation. -/
theorem walkRel_mono {R₁ R₂ : Q → Q → Prop} (hsub : ∀ u v, R₁ u v → R₂ u v) {k : ℕ} {u v : Q}
    (h : WalkRel R₁ k u v) : WalkRel R₂ k u v := by
  induction k generalizing v with
  | zero => exact h
  | succ k ih => rcases h with ⟨w, h₁, h₂⟩; exact ⟨w, ih h₁, hsub w v h₂⟩

/-- Existence of a walk of some length is equivalent to `Relation.ReflTransGen`. -/
theorem exists_walkRel_iff_reflTransGen {R : Q → Q → Prop} {u v : Q} :
    (∃ k : ℕ, WalkRel R k u v) ↔ Relation.ReflTransGen R u v := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing v with
    | zero => rw [hk]
    | succ k ih =>
      rcases hk with ⟨w, h₁, h₂⟩
      exact Relation.ReflTransGen.tail (ih h₁) h₂
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, _, hk, hstep⟩

/-- Existence of a positive-length walk is equivalent to `Relation.TransGen`. -/
theorem exists_pos_walkRel_iff_transGen {R : Q → Q → Prop} {u v : Q} :
    (∃ k : ℕ, 1 ≤ k ∧ WalkRel R k u v) ↔ Relation.TransGen R u v := by
  constructor
  · rintro ⟨k, hk1, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rcases hk with ⟨w, hmw, hwv⟩
    have hrt : Relation.ReflTransGen R u w := exists_walkRel_iff_reflTransGen.mp ⟨m, hmw⟩
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp hrt).elim
      (fun h => h ▸ Relation.TransGen.single hwv) (fun h => Relation.TransGen.tail h hwv)
  · intro h
    induction h with
    | single huv => exact ⟨1, le_rfl, u, rfl, huv⟩
    | tail _ hstep ih =>
      rcases ih with ⟨k, hk1, hk⟩
      exact ⟨k + 1, by omega, _, hk, hstep⟩

/-- A walk of length `k` can be realized as a sequence `f : Fin (k + 1) → Q`. -/
private theorem walkRel_exists_seq {R : Q → Q → Prop} {k : ℕ} {u v : Q} (h : WalkRel R k u v) :
    ∃ f : Fin (k + 1) → Q, f 0 = u ∧ f (Fin.last k) = v ∧
      ∀ j : Fin k, R (f j.castSucc) (f j.succ) := by
  induction k generalizing v with
  | zero =>
    refine ⟨fun _ => u, rfl, h, fun j => j.elim0⟩
  | succ k ih =>
    rcases h with ⟨w, hwalk, hwv⟩
    obtain ⟨f, hf0, hflast, hfstep⟩ := ih hwalk
    refine ⟨Fin.snoc f v, by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hf0], by simp, fun j => ?_⟩
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hflast]
      exact hwv
    · intro j'
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hfstep j'

private theorem walkRel_of_seq {R : Q → Q → Prop} {k : ℕ} (f : Fin (k + 1) → Q)
    (hstep : ∀ j : Fin k, R (f j.castSucc) (f j.succ)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    WalkRel R (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := by
  have hmain : ∀ d (hd : a + d ≤ k), WalkRel R d (f ⟨a, by omega⟩) (f ⟨a + d, by omega⟩) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih => intro hd; exact ⟨f ⟨a + d, by omega⟩, ih (by omega), hstep ⟨a + d, by omega⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  exact hmain d hb

/-- Directed edge relation of the Markov chain induced by `Strategy.uniform`: `q → q'` iff some
action `a` moves from `q` to `q'` with positive probability. -/
def MDP.uniformEdge (M : MDP Q A) (q q' : Q) : Prop :=
  ∃ a : A, q' ∈ (M.delta q a).support

/-- Characterization of `M.uniformEdge`. -/
theorem MDP.uniformEdge_iff (M : MDP Q A) {q q' : Q} :
    M.uniformEdge q q' ↔ ∃ a : A, q' ∈ (M.delta q a).support := Iff.rfl

/-- One-step post-image under `M.uniformEdge`. -/
def MDP.uniformPost (M : MDP Q A) (S : Set Q) : Set Q :=
  {q' | ∃ q ∈ S, M.uniformEdge q q'}

/-- Characterization of `M.uniformPost`. -/
theorem MDP.mem_uniformPost_iff (M : MDP Q A) {S : Set Q} {q' : Q} :
    q' ∈ M.uniformPost S ↔ ∃ q ∈ S, M.uniformEdge q q' := Iff.rfl

/-- Support recursion for the uniform strategy `Strategy.uniform`. -/
theorem MDP.dist_uniform_support_succ [Fintype A] [Nonempty A] (M : MDP Q A) (d₀ : PMF Q) (k : ℕ) :
    (M.dist d₀ Strategy.uniform (k + 1)).support =
      M.uniformPost (M.dist d₀ Strategy.uniform k).support := by
  ext q'
  rw [Strategy.uniform_eq_ofMemoryless, dist_ofMemoryless_succ, PMF.mem_support_bind_iff,
    M.mem_uniformPost_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [PMF.mem_support_bind_iff] at h
    rcases h with ⟨a, _, hq'⟩
    exact ⟨q, hq, a, hq'⟩
  · rintro ⟨q, hq, a, hq'⟩
    refine ⟨q, hq, ?_⟩
    rw [PMF.mem_support_bind_iff]
    exact ⟨a, by simp [uniformOfFintype_support], hq'⟩

/-- Support of `M.dist d₀ Strategy.uniform k` as iterated `M.uniformPost`. -/
theorem MDP.dist_uniform_support_eq_iter [Fintype A] [Nonempty A] (M : MDP Q A) (d₀ : PMF Q)
    (k : ℕ) : (M.dist d₀ Strategy.uniform k).support = (M.uniformPost^[k]) d₀.support := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [M.dist_uniform_support_succ, ih, Function.iterate_succ_apply']

/-- Exact-length walk characterization of `Supp(M_k^{σ_u})`. -/
theorem MDP.mem_dist_uniform_support_iff_walk [Fintype A] [Nonempty A] (M : MDP Q A) (d₀ : PMF Q)
    (k : ℕ) (q' : Q) :
    q' ∈ (M.dist d₀ Strategy.uniform k).support ↔
      ∃ q ∈ d₀.support, WalkRel M.uniformEdge k q q' := by
  induction k generalizing q' with
  | zero => simp
  | succ k ih =>
    rw [M.dist_uniform_support_succ, M.mem_uniformPost_iff]
    constructor
    · rintro ⟨w, hw, hwq'⟩
      obtain ⟨q, hq, hwalk⟩ := (ih w).mp hw
      exact ⟨q, hq, w, hwalk, hwq'⟩
    · rintro ⟨q, hq, w, hwalk, hwq'⟩
      exact ⟨w, (ih w).mpr ⟨q, hq, hwalk⟩, hwq'⟩

/-- Eventual periodicity of `i ↦ Supp(M_i^{σ_u})` with preperiod + period `≤ 2^n`. -/
theorem MDP.dist_uniform_support_eventually_periodic [Fintype Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) :
    ∃ k₀ p : ℕ, k₀ + p ≤ 2 ^ Fintype.card Q ∧ 1 ≤ p ∧
      ∀ i ≥ k₀,
        (M.dist d₀ Strategy.uniform (i + p)).support = (M.dist d₀ Strategy.uniform i).support := by
  classical
  let f : Fin (2 ^ Fintype.card Q + 1) → Finset Q :=
    fun j => Finset.univ.filter (· ∈ (M.dist d₀ Strategy.uniform j.1).support)
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, Fintype.card_finset] at hle
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨j₁, j₂, hfeq, hne⟩
  have hsupp_eq : ∀ a b : Fin (2 ^ Fintype.card Q + 1), f a = f b →
      (M.dist d₀ Strategy.uniform a.1).support = (M.dist d₀ Strategy.uniform b.1).support := by
    intro a b hab
    ext q
    have := Finset.ext_iff.mp hab q
    simpa [f] using this
  have hstep : ∀ a b : ℕ, a < b → b ≤ 2 ^ Fintype.card Q →
      (M.dist d₀ Strategy.uniform a).support = (M.dist d₀ Strategy.uniform b).support →
      ∃ k₀ p : ℕ, k₀ + p ≤ 2 ^ Fintype.card Q ∧ 1 ≤ p ∧
        ∀ i ≥ k₀, (M.dist d₀ Strategy.uniform (i + p)).support =
          (M.dist d₀ Strategy.uniform i).support := by
    intro a b hlt hble heq
    refine ⟨a, b - a, by omega, by omega, fun i hi => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction d with
    | zero =>
      simp only [add_zero]
      rw [Nat.add_sub_cancel' (le_of_lt hlt), heq]
    | succ d ih =>
      rw [show a + (d + 1) + (b - a) = (a + d + (b - a)) + 1 by omega,
        show a + (d + 1) = (a + d) + 1 by omega,
        M.dist_uniform_support_succ, M.dist_uniform_support_succ, ih (Nat.le_add_right a d)]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hstep j₁.1 j₂.1 hlt (Nat.lt_succ_iff.mp j₂.2) (hsupp_eq j₁ j₂ hfeq)
  · exact hstep j₂.1 j₁.1 hgt (Nat.lt_succ_iff.mp j₁.2) (hsupp_eq j₂ j₁ hfeq.symm)

/-- For every distribution `d`, `0 < d(T)` iff `Supp(d) ∩ T` is nonempty. -/
theorem probMass_pos_iff_support_inter_nonempty (d : PMF Q) (T : Set Q) :
    0 < probMass d T ↔ (d.support ∩ T).Nonempty := by
  constructor
  · intro hpos
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : probMass d T = 0 := (probMass_eq_zero_iff d T).mpr hemp
    linarith
  · rintro ⟨q, hqsupp, hqT⟩
    have hpos : 0 < (d q).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff d q).mp hqsupp) (pmf_apply_ne_top d q)
    have hle : (d q).toReal ≤ probMass d T := by
      have h1 := probMass_mono d (Set.singleton_subset_iff.mpr hqT)
      rw [probMass_singleton] at h1
      exact h1
    linarith

/-- Positive winning in any synchronizing mode is witnessed by the uniform strategy
`Strategy.uniform`. -/
theorem MDP.mem_winRegion_positive_iff_uniform [Fintype A] [Nonempty A]
    (M : MDP Q A) (mode : SyncMode) (T : Set Q) (d₀ : PMF Q) :
    d₀ ∈ M.winRegion mode .positive T ↔
      IsSyncSeq mode (IsStrictlyPSynchronized 0 T) (M.dist d₀ Strategy.uniform) := by
  rw [M.mem_winRegion_positive_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    have hmono : ∀ i, IsStrictlyPSynchronized 0 T (M.dist d₀ σ i) →
        IsStrictlyPSynchronized 0 T (M.dist d₀ Strategy.uniform i) := fun i hi => by
      rw [isStrictlyPSynchronized_iff, probMass_pos_iff_support_inter_nonempty] at hi ⊢
      rcases hi with ⟨q, hqsupp, hqT⟩
      exact ⟨q, M.support_dist_mono_of_supportLe d₀ (Strategy.supportLe_uniform σ) i hqsupp, hqT⟩
    cases mode with
    | always => exact isSyncSeq_always_iff.mpr fun i => hmono i (isSyncSeq_always_iff.mp hσ i)
    | event =>
      obtain ⟨i, hi⟩ := isSyncSeq_event_iff.mp hσ
      exact isSyncSeq_event_iff.mpr ⟨i, hmono i hi⟩
    | weakly =>
      exact isSyncSeq_weakly_iff.mpr fun N =>
        let ⟨i, hiN, hi⟩ := isSyncSeq_weakly_iff.mp hσ N; ⟨i, hiN, hmono i hi⟩
    | strongly =>
      obtain ⟨N, hN⟩ := isSyncSeq_strongly_iff.mp hσ
      exact isSyncSeq_strongly_iff.mpr ⟨N, fun i hi => hmono i (hN i hi)⟩
  · intro hu; exact ⟨Strategy.uniform, hu⟩

/-- **Lemma 6 (`lem:pos-bounded`), (a)**: `d₀ ∈ ⟨⟨>0⟩⟩^always(T)` iff `M_i^{σ_u}(T) > 0` for all
`i ≥ 0`. -/
theorem MDP.mem_winRegion_always_positive_iff_uniform [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .always .positive T ↔
      ∀ i : ℕ, 0 < probMass (M.dist d₀ Strategy.uniform i) T := by
  rw [M.mem_winRegion_positive_iff_uniform, isSyncSeq_always_iff]
  simp_rw [isStrictlyPSynchronized_iff]

/-- Characterization of positive strongly synchronizing via `M_i^{σ_u}(T) > 0` for all `i ≥ 2^n`. -/
theorem MDP.mem_winRegion_strongly_positive_iff_uniform [Fintype Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .strongly .positive T ↔
      ∀ i ≥ 2 ^ Fintype.card Q, 0 < probMass (M.dist d₀ Strategy.uniform i) T := by
  rw [M.mem_winRegion_positive_iff_uniform, isSyncSeq_strongly_iff]
  simp_rw [isStrictlyPSynchronized_iff, probMass_pos_iff_support_inter_nonempty]
  constructor
  · rintro ⟨N, hN⟩ i hi
    obtain ⟨k₀, p, hkp, hp1, hper⟩ := M.dist_uniform_support_eventually_periodic d₀
    have hshift : ∀ m : ℕ,
        (M.dist d₀ Strategy.uniform (i + m * p)).support =
          (M.dist d₀ Strategy.uniform i).support := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show i + (m + 1) * p = (i + m * p) + p by ring, hper _ (by omega), ih]
    rw [← hshift N]
    exact hN (i + N * p) (by have : N ≤ N * p := Nat.le_mul_of_pos_right N hp1; omega)
  · intro h; exact ⟨2 ^ Fintype.card Q, h⟩

/-- Graph reachability characterization of positive eventually synchronizing. -/
theorem MDP.mem_winRegion_event_positive_iff_reach [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .event .positive T ↔
      ∃ q₀ ∈ d₀.support, ∃ q ∈ T, Relation.ReflTransGen M.uniformEdge q₀ q := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [M.mem_winRegion_positive_iff_uniform, isSyncSeq_event_iff]
  simp_rw [isStrictlyPSynchronized_iff, probMass_pos_iff_support_inter_nonempty]
  constructor
  · rintro ⟨i, q, hqsupp, hqT⟩
    obtain ⟨q₀, hq₀, hwalk⟩ := (M.mem_dist_uniform_support_iff_walk d₀ i q).mp hqsupp
    exact ⟨q₀, hq₀, q, hqT, exists_walkRel_iff_reflTransGen.mp ⟨i, hwalk⟩⟩
  · rintro ⟨q₀, hq₀, q, hqT, hrt⟩
    obtain ⟨i, hwalk⟩ := exists_walkRel_iff_reflTransGen.mpr hrt
    exact ⟨i, q, (M.mem_dist_uniform_support_iff_walk d₀ i q).mpr ⟨q₀, hq₀, hwalk⟩, hqT⟩

/-- Graph reachability characterization of boundedly eventually synchronizing. -/
theorem MDP.mem_winRegion_event_bounded_iff_reach [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .event .bounded T ↔
      ∃ q₀ ∈ d₀.support, ∃ q ∈ T, Relation.ReflTransGen M.uniformEdge q₀ q := by
  rw [← M.winRegion_event_positive_eq_bounded]
  exact M.mem_winRegion_event_positive_iff_reach d₀ T

/-- Exact graph characterization of positive weakly synchronizing: there exists a reachable cycle
vertex `v` (`q₀ →* v →+ v`) from which some target state `q ∈ T` is reachable (`v →* q`).
(See `positive_weakly_self_cycle_counterexample` for why `v` need not itself lie in `T`.) -/
theorem MDP.mem_winRegion_weakly_positive_iff_reach_cycle [Finite Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .weakly .positive T ↔
      ∃ q₀ ∈ d₀.support, ∃ v : Q, ∃ q ∈ T,
        Relation.ReflTransGen M.uniformEdge q₀ v ∧
        Relation.TransGen M.uniformEdge v v ∧
        Relation.ReflTransGen M.uniformEdge v q := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  rw [M.mem_winRegion_positive_iff_uniform, isSyncSeq_weakly_iff]
  simp_rw [isStrictlyPSynchronized_iff, probMass_pos_iff_support_inter_nonempty]
  constructor
  · intro hinf
    obtain ⟨i, hi, q, hqsupp, hqT⟩ := hinf (Fintype.card Q)
    obtain ⟨q₀, hq₀, hwalk⟩ := (M.mem_dist_uniform_support_iff_walk d₀ i q).mp hqsupp
    obtain ⟨f, hf0, hflast, hfstep⟩ := walkRel_exists_seq hwalk
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hle := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin] at hle
      omega
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨a, b, hfab, hne⟩
    have hbuild : ∀ x y : Fin (i + 1), x.1 < y.1 → f x = f y →
        ∃ q₀ ∈ d₀.support, ∃ v : Q, ∃ q ∈ T,
          Relation.ReflTransGen M.uniformEdge q₀ v ∧
          Relation.TransGen M.uniformEdge v v ∧
          Relation.ReflTransGen M.uniformEdge v q := by
      intro x y hxy hfeq
      refine ⟨q₀, hq₀, f x, q, hqT, ?_, ?_, ?_⟩
      · have hw := walkRel_of_seq f hfstep (Nat.zero_le x.1) (Nat.lt_succ_iff.mp x.2)
        rw [show (⟨0, by omega⟩ : Fin (i + 1)) = 0 from rfl, hf0] at hw
        exact exists_walkRel_iff_reflTransGen.mp ⟨x.1 - 0, hw⟩
      · have hw := walkRel_of_seq f hfstep (le_of_lt hxy) (Nat.lt_succ_iff.mp y.2)
        rw [show (⟨x.1, _⟩ : Fin (i + 1)) = x from Fin.eta x _,
          show (⟨y.1, _⟩ : Fin (i + 1)) = y from Fin.eta y _, hfeq] at hw
        exact exists_pos_walkRel_iff_transGen.mp ⟨y.1 - x.1, by omega, by simpa [hfeq] using hw⟩
      · have hw := walkRel_of_seq f hfstep (Nat.lt_succ_iff.mp y.2) le_rfl
        rw [show (⟨y.1, _⟩ : Fin (i + 1)) = y from Fin.eta y _,
          show (⟨i, _⟩ : Fin (i + 1)) = Fin.last i from rfl, hflast, ← hfeq] at hw
        exact exists_walkRel_iff_reflTransGen.mp ⟨i - y.1, hw⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hbuild a b hlt hfab
    · exact hbuild b a hgt hfab.symm
  · rintro ⟨q₀, hq₀, v, q, hqT, hrt1, htr, hrt2⟩
    obtain ⟨k₁, hk₁⟩ := exists_walkRel_iff_reflTransGen.mpr hrt1
    obtain ⟨k₂, hk₂pos, hk₂⟩ := exists_pos_walkRel_iff_transGen.mpr htr
    obtain ⟨k₃, hk₃⟩ := exists_walkRel_iff_reflTransGen.mpr hrt2
    intro N
    refine ⟨k₁ + N * k₂ + k₃, by have : N ≤ N * k₂ := Nat.le_mul_of_pos_right N hk₂pos; omega,
      q, ?_, hqT⟩
    have hpow : ∀ m, WalkRel M.uniformEdge (m * k₂) v v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul]; exact walkRel_add ih hk₂
    exact (M.mem_dist_uniform_support_iff_walk d₀ _ q).mpr
      ⟨q₀, hq₀, walkRel_add (walkRel_add hk₁ (hpow N)) hk₃⟩

/-- **Disproof of the prose cycle-through-`T` remark on `main.tex` L1671–1672**: on the 3-state
Markov chain `0 → {0, 1}` (each with probability `1/2`), `1 → 2`, `2 → 2` with `d₀ = pure 0` and
`T = {1}`, `d₀` is positively weakly (even positively strongly) synchronizing in `T`, yet no state
`q ∈ T` can reach itself (`¬ TransGen M.uniformEdge q q`). -/
theorem positive_weakly_self_cycle_counterexample :
    ∃ (M : MDP (Fin 3) Unit) (d₀ : PMF (Fin 3)) (T : Set (Fin 3)),
      d₀ ∈ M.winRegion .weakly .positive T ∧
      ¬ (∃ q₀ ∈ d₀.support, ∃ q ∈ T,
          Relation.ReflTransGen M.uniformEdge q₀ q ∧ Relation.TransGen M.uniformEdge q q) := by
  let s01 : Finset (Fin 3) := {0, 1}
  have hs01 : s01.Nonempty := ⟨0, by simp [s01]⟩
  let M : MDP (Fin 3) Unit :=
    ⟨fun q _ => if q = 0 then Cslib.Probability.PMF.uniformOfFinset s01 hs01 else PMF.pure 2⟩
  let d₀ : PMF (Fin 3) := PMF.pure 0
  let T : Set (Fin 3) := {1}
  have hedge00 : M.uniformEdge 0 0 := ⟨(), by simp [M, s01]⟩
  have hedge01 : M.uniformEdge 0 1 := ⟨(), by simp [M, s01]⟩
  have hedge_not0 : ∀ q : Fin 3, q ≠ 0 → ∀ q', M.uniformEdge q q' → q' = 2 := by
    intro q hq q' ⟨_, hq'⟩
    simpa [M, hq] using hq'
  refine ⟨M, d₀, T, ?_, ?_⟩
  · rw [M.mem_winRegion_weakly_positive_iff_reach_cycle]
    exact ⟨0, by simp [d₀], 0, 1, rfl, Relation.ReflTransGen.refl,
      Relation.TransGen.single hedge00, Relation.ReflTransGen.single hedge01⟩
  · rintro ⟨_, _, q, hqT, _, htr⟩
    have hq1 : q = 1 := hqT
    subst hq1
    have hreach2 : ∀ u, Relation.TransGen M.uniformEdge 1 u → u = 2 := by
      intro u hu
      induction hu with
      | single h1u => exact hedge_not0 1 (by decide) _ h1u
      | tail _ hstep ih => exact hedge_not0 _ (by rw [ih]; decide) _ hstep
    have h12 : (1 : Fin 3) = 2 := hreach2 1 htr
    exact absurd h12 (by decide)

end UniformStrategyGraph

section FreezingStrategyAndLemma6

variable {Q A : Type*}

/-- Submonoid Schur/Frobenius lemma: every additive submonoid `S ⊆ ℕ` containing a positive element
has a period `c > 0` dividing all of `S` such that all sufficiently large multiples `m * c` belong
to `S`. -/
private theorem submonoid_schur (S : Set ℕ) (h0 : 0 ∈ S)
    (hadd : ∀ x y, x ∈ S → y ∈ S → x + y ∈ S) (hpos : ∃ L₀ ∈ S, 0 < L₀) :
    ∃ c m₀ : ℕ, 0 < c ∧ (∀ x ∈ S, c ∣ x) ∧ (∀ m ≥ m₀, m * c ∈ S) := by
  classical
  have hmul : ∀ n x, x ∈ S → n * x ∈ S := by
    intro n x hx
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.succ_mul]; exact hadd _ _ ih hx
  rcases hpos with ⟨L₀, hL₀, hL₀pos⟩
  have hD : ∃ d : ℕ, 0 < d ∧ ∃ P Q, P ∈ S ∧ Q ∈ S ∧ P = Q + d :=
    ⟨L₀, hL₀pos, L₀, 0, hL₀, h0, by omega⟩
  let c := Nat.find hD
  obtain ⟨hcpos, P, Q, hP, hQ, hPQ⟩ := Nat.find_spec hD
  have hdvd : ∀ x ∈ S, c ∣ x := by
    intro x hx
    have hrem0 : x % c = 0 := by
      by_contra hne
      have hrpos : 0 < x % c := Nat.pos_of_ne_zero hne
      have hrlt : x % c < c := Nat.mod_lt x hcpos
      have hmin := Nat.find_min hD hrlt
      apply hmin
      refine ⟨hrpos, x + (x / c) * Q, (x / c) * P, hadd _ _ hx (hmul _ _ hQ), hmul _ _ hP, ?_⟩
      have hdiv : c * (x / c) + x % c = x := Nat.div_add_mod x c
      have hmulPQ : (x / c) * P = (x / c) * Q + (x / c) * c := by rw [hPQ, Nat.mul_add]
      have hcomm : (x / c) * c = c * (x / c) := Nat.mul_comm _ _
      omega
    exact Nat.dvd_of_mod_eq_zero hrem0
  let Q' := Q + L₀
  let P' := P + L₀
  have hQ' : Q' ∈ S := hadd Q L₀ hQ hL₀
  have hP' : P' ∈ S := hadd P L₀ hP hL₀
  have hQ'pos : 0 < Q' := by omega
  obtain ⟨B, hB⟩ := hdvd Q' hQ'
  have hBpos : 0 < B := by
    by_contra h0B
    have hB0 : B = 0 := by omega
    rw [hB0, mul_zero] at hB
    omega
  have hP'eq : P' = (B + 1) * c := by
    have : P' = Q' + c := by omega
    rw [this, hB]; ring
  refine ⟨c, B * B, hcpos, hdvd, fun m hm => ?_⟩
  let q := m / B
  let r := m % B
  have hrlt : r < B := Nat.mod_lt m hBpos
  have hqge : B ≤ q := by
    have h1 : B * B ≤ m := hm
    have h2 : B * B / B ≤ m / B := Nat.div_le_div_right h1
    rwa [Nat.mul_div_cancel B hBpos] at h2
  have hqr : r ≤ q := le_of_lt (lt_of_lt_of_le hrlt hqge)
  have hdecomp : m = (q - r) * B + r * (B + 1) := by
    have hdiv : B * q + r = m := Nat.div_add_mod m B
    have hsub : (q - r) * B + r * B = q * B := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hqr]
    have : (q - r) * B + r * (B + 1) = (q - r) * B + r * B + r := by ring
    rw [this, hsub, Nat.mul_comm q B, hdiv]
  have hmc : m * c = (q - r) * Q' + r * P' := by
    rw [hdecomp, Nat.add_mul, hB, hP'eq]; ring
  rw [hmc]
  exact hadd _ _ (hmul _ _ hQ') (hmul _ _ hP')

/-- End-component staying action distribution `σ_ℰ(q)`: uniform over `A_{ℰ(q)}(q)` when `q ∈ ℰ`,
and uniform over all actions `A` when `q ∉ ℰ`. -/
noncomputable def MDP.ecStayDist [Fintype A] [Nonempty A] (M : MDP Q A) (q : Q) : PMF A := by
  classical
  exact if hq : q ∈ M.endComponentUnion then
    Cslib.Probability.PMF.uniformOfFinset
      (Finset.univ.filter (· ∈ M.stayActions (M.maxEndComponent q) q))
      (by
        have hEC := M.isEndComponent_maxEndComponent hq
        obtain ⟨a, ha⟩ := (M.isClosed_iff.mp ((M.isEndComponent_iff.mp hEC).2.1))
          q (M.mem_maxEndComponent_self hq)
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩)
  else Cslib.Probability.PMF.uniformOfFintype A

/-- Memoryless strategy `σ_ℰ` playing `M.ecStayDist`. -/
noncomputable def MDP.ecStayStrategy [Fintype A] [Nonempty A] (M : MDP Q A) : Strategy Q A :=
  Strategy.ofMemoryless M.ecStayDist

/-- The freezing strategy `σ_f`: plays `Strategy.uniform` for the first `2^n` steps, then switches
to `M.ecStayStrategy` (`σ_ℰ`). -/
noncomputable def MDP.freezingStrategy [Fintype Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) : Strategy Q A :=
  Strategy.ofMarkov fun t q =>
    if t < 2 ^ Fintype.card Q then Cslib.Probability.PMF.uniformOfFintype A else M.ecStayDist q

/-- Support of `M.ecStayDist q` when `q ∈ ℰ` equals `M.stayActions (M.maxEndComponent q) q`. -/
theorem MDP.ecStayDist_support_of_mem_ec [Fintype A] [Nonempty A] (M : MDP Q A) {q : Q}
    (hq : q ∈ M.endComponentUnion) :
    (M.ecStayDist q).support = M.stayActions (M.maxEndComponent q) q := by
  classical
  ext a
  simp [MDP.ecStayDist, hq]

/-- Every action in the support of `M.ecStayDist q` has probability at least `1 / |A|`. -/
theorem MDP.ecStayDist_apply_ge [Fintype A] [Nonempty A] (M : MDP Q A) (q : Q) {a : A}
    (ha : a ∈ (M.ecStayDist q).support) :
    1 / (Fintype.card A : ℝ) ≤ (M.ecStayDist q a).toReal := by
  classical
  by_cases hq : q ∈ M.endComponentUnion
  · simp only [MDP.ecStayDist, hq, ↓reduceDIte] at ha ⊢
    rw [Cslib.Probability.PMF.uniformOfFinset_apply]
    split_ifs with hmem
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
      exact inv_anti₀ (by exact_mod_cast Finset.card_pos.mpr ⟨a, hmem⟩)
        (by exact_mod_cast Finset.card_le_univ _)
    · exfalso
      rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at ha
      exact hmem ha
  · simp only [MDP.ecStayDist, hq, ↓reduceDIte]
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      one_div]

/-- For `i ≤ 2^n`, the freezing strategy coincides in distribution with `Strategy.uniform`. -/
theorem MDP.dist_freezingStrategy_eq_uniform_of_le [Fintype Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) {i : ℕ} (hi : i ≤ 2 ^ Fintype.card Q) :
    M.dist d₀ M.freezingStrategy i = M.dist d₀ Strategy.uniform i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [MDP.freezingStrategy, M.dist_ofMarkov_succ,
      Strategy.uniform_eq_ofMemoryless, Strategy.ofMemoryless_eq_ofMarkov, M.dist_ofMarkov_succ]
    rw [← MDP.freezingStrategy, ← Strategy.ofMemoryless_eq_ofMarkov,
      ← Strategy.uniform_eq_ofMemoryless, ih (Nat.le_of_succ_le hi)]
    have hlt : i < 2 ^ Fintype.card Q := Nat.lt_of_succ_le hi
    simp [hlt]

/-- For `d ≥ 0`, `M.dist d₀ M.freezingStrategy (2^n + d)` evolves from `M_{2^n}^{σ_u}` under
`M.ecStayStrategy`. -/
theorem MDP.dist_freezingStrategy_add [Fintype Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (d : ℕ) :
    M.dist d₀ M.freezingStrategy (2 ^ Fintype.card Q + d) =
      M.dist (M.dist d₀ Strategy.uniform (2 ^ Fintype.card Q)) M.ecStayStrategy d := by
  induction d with
  | zero =>
    simpa using M.dist_freezingStrategy_eq_uniform_of_le d₀ le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, MDP.freezingStrategy, M.dist_ofMarkov_succ, ← MDP.freezingStrategy, ih,
      MDP.ecStayStrategy, dist_ofMemoryless_succ]
    have hnot : ¬ (2 ^ Fintype.card Q + d < 2 ^ Fintype.card Q) := by omega
    simp [hnot]

/-- Helper expanding `(d.bind f b).toReal` as a finite real sum. -/
private theorem toReal_bind_apply {α β : Type*} [Fintype α] (d : PMF α) (f : α → PMF β) (b : β) :
    (d.bind f b).toReal = ∑ a : α, (d a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top d a) (PMF.apply_ne_top (f a) b)]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul

/-- Every state in an end-component `C` has a positive-length closed walk in `(C, M.ecEdge C)`. -/
private theorem ec_exists_closed_walk (M : MDP Q A) {C : Set Q} (hEC : M.IsEndComponent C)
    {q : Q} (hq : q ∈ C) : ∃ L : ℕ, 1 ≤ L ∧ WalkRel (M.ecEdge C) L q q := by
  obtain ⟨_, hclosed, hconn⟩ := M.isEndComponent_iff.mp hEC
  obtain ⟨a, ha⟩ := (M.isClosed_iff.mp hclosed) q hq
  obtain ⟨q', hq'supp⟩ := (M.delta q a).support_nonempty
  have hq'C : q' ∈ C := (M.mem_stayActions_iff.mp ha) hq'supp
  have hedge : M.ecEdge C q q' := (M.ecEdge_iff).mpr ⟨hq, hq'C, a, ha, hq'supp⟩
  obtain ⟨k, hwalk⟩ := exists_walkRel_iff_reflTransGen.mpr (hconn q' hq'C q hq)
  exact ⟨1 + k, by omega, walkRel_add (walkRel_one_iff.mpr hedge) hwalk⟩

/-- Predecessor property inside an end-component `C`: for every `j ≥ 0`, every state in
`Supp(M_{2^n + j + 1}^{σ_u}) ∩ C` has an `M.ecEdge C`-predecessor in
`Supp(M_{2^n + j}^{σ_u}) ∩ C`. -/
private theorem ec_uniform_support_pred [Fintype Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) {C : Set Q} (hEC : M.IsEndComponent C) (j : ℕ) {v : Q}
    (hv : v ∈ (M.dist d₀ Strategy.uniform (2 ^ Fintype.card Q + (j + 1))).support ∩ C) :
    ∃ u ∈ (M.dist d₀ Strategy.uniform (2 ^ Fintype.card Q + j)).support ∩ C, M.ecEdge C u v := by
  obtain ⟨k₀, p, hkp, hp1, hper⟩ := M.dist_uniform_support_eventually_periodic d₀
  let S : ℕ → Set Q := fun t => (M.dist d₀ Strategy.uniform (2 ^ Fintype.card Q + t)).support ∩ C
  have hSper : ∀ t, S (t + p) = S t := fun t => by
    simp only [S]
    rw [show 2 ^ Fintype.card Q + (t + p) = (2 ^ Fintype.card Q + t) + p by omega,
      hper _ (by omega)]
  have hSstep : ∀ t u w, u ∈ S t → M.ecEdge C u w → w ∈ S (t + 1) := by
    intro t u w ⟨huS, _⟩ huw
    obtain ⟨_, hwC, a, _, hsupp⟩ := M.ecEdge_iff.mp huw
    refine ⟨?_, hwC⟩
    rw [← Nat.add_assoc, M.dist_uniform_support_succ, M.mem_uniformPost_iff]
    exact ⟨u, huS, a, hsupp⟩
  have hSwalk : ∀ t s u w, u ∈ S t → WalkRel (M.ecEdge C) s u w → w ∈ S (t + s) := by
    intro t s u w hu hw
    induction s generalizing w with
    | zero => exact hw ▸ hu
    | succ s ih =>
      rcases hw with ⟨x, hw1, hw2⟩
      rw [← Nat.add_assoc]
      exact hSstep (t + s) x w (ih x hw1) hw2
  obtain ⟨L, hL1, hloop⟩ := ec_exists_closed_walk M hEC hv.2
  have hLp_pos : 1 ≤ L * p := Nat.mul_pos hL1 hp1
  have hloop_p : ∀ m, WalkRel (M.ecEdge C) (m * L) v v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul]; exact walkRel_add ih hloop
  have hloopLp : WalkRel (M.ecEdge C) ((L * p - 1) + 1) v v := by
    rw [Nat.sub_add_cancel hLp_pos, Nat.mul_comm]; exact hloop_p p
  rcases hloopLp with ⟨u, hvu, huv⟩
  have huS : u ∈ S (j + 1 + (L * p - 1)) := hSwalk (j + 1) (L * p - 1) v u hv hvu
  have hmod_eq : ∀ m, S (j + m * p) = S j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, hSper, ih]
  have hidx : j + 1 + (L * p - 1) = j + L * p := by omega
  rw [hidx, hmod_eq L] at huS
  exact ⟨u, huS, huv⟩

/-- **Key Property of Lemma 6 (`lem:pos-bounded`)**: For all `i ≥ 2^n`, the freezing strategy and
the uniform strategy have identical support inside `ℰ`:
`Supp(M_i^{σ_f}) ∩ ℰ = Supp(M_i^{σ_u}) ∩ ℰ`. -/
theorem MDP.support_freezingStrategy_inter_ec_eq [Fintype Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) {i : ℕ} (hi : 2 ^ Fintype.card Q ≤ i) :
    (M.dist d₀ M.freezingStrategy i).support ∩ M.endComponentUnion =
      (M.dist d₀ Strategy.uniform i).support ∩ M.endComponentUnion := by
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.inter_subset_inter_left _
      (M.support_dist_mono_of_supportLe d₀ (Strategy.supportLe_uniform M.freezingStrategy) i)
  · rintro q ⟨hqsupp, hqE⟩
    refine ⟨?_, hqE⟩
    set C := M.maxEndComponent q
    have hEC : M.IsEndComponent C := M.isEndComponent_maxEndComponent hqE
    have hqC : q ∈ C := M.mem_maxEndComponent_self hqE
    have hsub : ∀ d,
        (M.dist d₀ Strategy.uniform (2 ^ Fintype.card Q + d)).support ∩ C ⊆
          (M.dist d₀ M.freezingStrategy (2 ^ Fintype.card Q + d)).support := by
      intro d
      induction d with
      | zero =>
        intro u hu
        rw [add_zero, M.dist_freezingStrategy_eq_uniform_of_le d₀ le_rfl]
        exact hu.1
      | succ d ih =>
        intro v hv
        obtain ⟨u, huS, huv⟩ := ec_uniform_support_pred M d₀ hEC d hv
        obtain ⟨huC, _, a, haStay, hvsupp⟩ := M.ecEdge_iff.mp huv
        have huE : u ∈ M.endComponentUnion := M.maxEndComponent_subset_endComponentUnion q huC
        have hCeq : M.maxEndComponent u = C := M.maxEndComponent_eq_of_mem hqE huC
        rw [M.dist_freezingStrategy_add, MDP.ecStayStrategy, dist_ofMemoryless_succ,
          PMF.mem_support_bind_iff]
        refine ⟨u, ?_, ?_⟩
        · rw [← MDP.ecStayStrategy, ← M.dist_freezingStrategy_add]; exact ih huS
        · rw [PMF.mem_support_bind_iff]
          refine ⟨a, ?_, hvsupp⟩
          rw [M.ecStayDist_support_of_mem_ec huE, hCeq]
          exact haStay
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact hsub d ⟨hqsupp, hqC⟩

/-- Probability lower bound for any state reached after `k` steps along `M.ecEdge C` under
`M.ecStayStrategy`. -/
private theorem ecStayStrategy_walk_prob_ge [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) {qstar : Q} (hqstar : qstar ∈ M.endComponentUnion) :
    ∀ (k : ℕ) (u v : Q), WalkRel (M.ecEdge (M.maxEndComponent qstar)) k u v →
      (M.minPosProb / (Fintype.card A : ℝ)) ^ k ≤
        (M.dist (PMF.pure u) M.ecStayStrategy k v).toReal := by
  classical
  set C := M.maxEndComponent qstar
  set β := M.minPosProb / (Fintype.card A : ℝ)
  have hβpos : 0 < β := div_pos M.minPosProb_pos (by exact_mod_cast Fintype.card_pos (α := A))
  intro k
  induction k with
  | zero => intro u v h; subst h; simp [MDP.dist_zero]
  | succ k ih =>
    intro u v ⟨w, huw, hwv⟩
    obtain ⟨hwC, _, a, haStay, hvsupp⟩ := M.ecEdge_iff.mp hwv
    have hwE : w ∈ M.endComponentUnion := M.maxEndComponent_subset_endComponentUnion qstar hwC
    have hCeq : M.maxEndComponent w = C := M.maxEndComponent_eq_of_mem hqstar hwC
    have ha_supp : a ∈ (M.ecStayDist w).support := by
      rw [M.ecStayDist_support_of_mem_ec hwE, hCeq]; exact haStay
    have hstep_ge : β ≤ (((M.ecStayDist w).bind fun a' => M.delta w a') v).toReal := by
      rw [toReal_bind_apply]
      have hterm : β ≤ (M.ecStayDist w a).toReal * (M.delta w a v).toReal := by
        calc β = (1 / (Fintype.card A : ℝ)) * M.minPosProb := by simp [β]; ring
          _ ≤ (M.ecStayDist w a).toReal * (M.delta w a v).toReal :=
            mul_le_mul (M.ecStayDist_apply_ge w ha_supp)
              (M.minPosProb_le_of_mem_support hvsupp)
              (le_of_lt M.minPosProb_pos) ENNReal.toReal_nonneg
      exact hterm.trans (Finset.single_le_sum
        (f := fun a' => (M.ecStayDist w a').toReal * (M.delta w a' v).toReal)
        (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ a))
    rw [MDP.ecStayStrategy, dist_ofMemoryless_succ, toReal_bind_apply]
    calc β ^ (k + 1) = β ^ k * β := pow_succ β k
      _ ≤ (M.dist (PMF.pure u) M.ecStayStrategy k w).toReal *
            (((M.ecStayDist w).bind fun a' => M.delta w a') v).toReal :=
          mul_le_mul (ih u w huw) hstep_ge (le_of_lt hβpos) ENNReal.toReal_nonneg
      _ ≤ ∑ x : Q, (M.dist (PMF.pure u) M.ecStayStrategy k x).toReal *
            (((M.ecStayDist x).bind fun a' => M.delta x a') v).toReal :=
          Finset.single_le_sum
            (f := fun x => (M.dist (PMF.pure u) M.ecStayStrategy k x).toReal *
              (((M.ecStayDist x).bind fun a' => M.delta x a') v).toReal)
            (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ w)

/-- Every state in the support of `M.dist d₀ M.freezingStrategy t` has mass at least
`α₀ · (α / |A|)^t`. -/
private theorem freezingStrategy_support_ge_pow [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) :
    ∀ (t : ℕ) (q : Q), q ∈ (M.dist d₀ M.freezingStrategy t).support →
      minPosDistProb d₀ * (M.minPosProb / (Fintype.card A : ℝ)) ^ t ≤
        (M.dist d₀ M.freezingStrategy t q).toReal := by
  classical
  set β := M.minPosProb / (Fintype.card A : ℝ)
  have hβpos : 0 < β := div_pos M.minPosProb_pos (by exact_mod_cast Fintype.card_pos (α := A))
  intro t
  induction t with
  | zero =>
    intro q hq
    simp only [pow_zero, mul_one, MDP.dist_zero] at hq ⊢
    exact minPosDistProb_le_of_mem_support d₀ hq
  | succ t ih =>
    intro q hq
    rw [MDP.freezingStrategy, M.dist_ofMarkov_succ] at hq ⊢
    rw [PMF.mem_support_bind_iff] at hq
    rcases hq with ⟨u, hu, hq⟩
    rw [PMF.mem_support_bind_iff] at hq
    rcases hq with ⟨a, ha, hq⟩
    let μu : PMF A :=
      if t < 2 ^ Fintype.card Q then Cslib.Probability.PMF.uniformOfFintype A else M.ecStayDist u
    have ha_ge : 1 / (Fintype.card A : ℝ) ≤ (μu a).toReal := by
      dsimp only [μu] at ha ⊢
      split_ifs at ha ⊢
      · rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, one_div]
      · exact M.ecStayDist_apply_ge u ha
    have hstep_ge : β ≤ ((μu.bind fun a' => M.delta u a') q).toReal := by
      rw [toReal_bind_apply]
      have hterm : β ≤ (μu a).toReal * (M.delta u a q).toReal := by
        calc β = (1 / (Fintype.card A : ℝ)) * M.minPosProb := by simp [β]; ring
          _ ≤ _ := mul_le_mul ha_ge (M.minPosProb_le_of_mem_support hq)
            (le_of_lt M.minPosProb_pos) ENNReal.toReal_nonneg
      exact hterm.trans (Finset.single_le_sum
        (f := fun a' => (μu a').toReal * (M.delta u a' q).toReal)
        (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ a))
    rw [toReal_bind_apply]
    calc minPosDistProb d₀ * β ^ (t + 1) = (minPosDistProb d₀ * β ^ t) * β := by rw [pow_succ]; ring
      _ ≤ (M.dist d₀ M.freezingStrategy t u).toReal *
            ((μu.bind fun a' => M.delta u a') q).toReal :=
          mul_le_mul (ih u hu) hstep_ge (le_of_lt hβpos) ENNReal.toReal_nonneg
      _ ≤ _ := Finset.single_le_sum
          (f := fun x => (M.dist d₀ M.freezingStrategy t x).toReal *
            (((if t < 2 ^ Fintype.card Q then Cslib.Probability.PMF.uniformOfFintype A
              else M.ecStayDist x).bind fun a' => M.delta x a') q).toReal)
          (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ u)

/-- Uniform positive lower bound for a single maximal end-component under `M.freezingStrategy`. -/
private theorem freezingStrategy_single_ec_lower_bound [Fintype Q] [Nonempty Q]
    [Fintype A] [Nonempty A] (M : MDP Q A) (d₀ : PMF Q) {qstar : Q}
    (hqstar : qstar ∈ M.endComponentUnion) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ≥ 2 ^ Fintype.card Q,
      ∀ q ∈ (M.dist d₀ M.freezingStrategy i).support ∩ M.maxEndComponent qstar,
        ε ≤ (M.dist d₀ M.freezingStrategy i q).toReal := by
  classical
  set C := M.maxEndComponent qstar
  set n := Fintype.card Q
  set β := M.minPosProb / (Fintype.card A : ℝ)
  have hβpos : 0 < β := div_pos M.minPosProb_pos (by exact_mod_cast Fintype.card_pos (α := A))
  have hβle1 : β ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Fintype.card_pos (α := A))]
    exact M.minPosProb_le_one.trans (by exact_mod_cast Fintype.card_pos (α := A))
  have hEC : M.IsEndComponent C := M.isEndComponent_maxEndComponent hqstar
  have hqstarC : qstar ∈ C := M.mem_maxEndComponent_self hqstar
  obtain ⟨L₀, hL₀pos, hL₀walk⟩ := ec_exists_closed_walk M hEC hqstarC
  obtain ⟨c, m₀, hcpos, hcdvd, hcmul⟩ := submonoid_schur {L | WalkRel (M.ecEdge C) L qstar qstar}
    rfl (fun _ _ h1 h2 => walkRel_add h1 h2) ⟨L₀, hL₀walk, hL₀pos⟩
  have hconn := (M.isEndComponent_iff.mp hEC).2.2
  have hex_ab : ∀ u : Q, u ∈ C →
      ∃ a b : ℕ, WalkRel (M.ecEdge C) a u qstar ∧ WalkRel (M.ecEdge C) b qstar u := fun u hu => by
    obtain ⟨a, ha⟩ := exists_walkRel_iff_reflTransGen.mpr (hconn u hu qstar hqstarC)
    obtain ⟨b, hb⟩ := exists_walkRel_iff_reflTransGen.mpr (hconn qstar hqstarC u hu)
    exact ⟨a, b, ha, hb⟩
  let aLen : Q → ℕ := fun u => if hu : u ∈ C then Classical.choose (hex_ab u hu) else 0
  let bLen : Q → ℕ := fun u =>
    if hu : u ∈ C then Classical.choose (Classical.choose_spec (hex_ab u hu)) else 0
  have haWalk : ∀ u ∈ C, WalkRel (M.ecEdge C) (aLen u) u qstar := fun u hu => by
    simpa [aLen, hu] using (Classical.choose_spec (Classical.choose_spec (hex_ab u hu))).1
  have hbWalk : ∀ u ∈ C, WalkRel (M.ecEdge C) (bLen u) qstar u := fun u hu => by
    simpa [bLen, hu] using (Classical.choose_spec (Classical.choose_spec (hex_ab u hu))).2
  let Amax : ℕ := Finset.univ.sup fun u => aLen u + bLen u
  let M₀ : ℕ := (m₀ + 2 * Amax) * c
  have hba_dvd : ∀ u ∈ C, c ∣ bLen u + aLen u := fun u hu =>
    hcdvd _ (walkRel_add (hbWalk u hu) (haWalk u hu))
  have hedge_mod : ∀ u v, M.ecEdge C u v → bLen v % c = (bLen u + 1) % c := by
    intro u v huv
    have huC := (M.ecEdge_iff.mp huv).1
    have hvC := (M.ecEdge_iff.mp huv).2.1
    obtain ⟨k₁, hk₁⟩ := hcdvd _
      (walkRel_add (walkRel_add (hbWalk u huC) (walkRel_one_iff.mpr huv)) (haWalk v hvC))
    obtain ⟨k₂, hk₂⟩ := hba_dvd v hvC
    rcases le_total k₁ k₂ with hle | hle
    · have heq : bLen v = (bLen u + 1) + c * (k₂ - k₁) := by
        have : c * (k₂ - k₁) + c * k₁ = c * k₂ := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        omega
      rw [heq, Nat.add_mul_mod_self_left]
    · have heq : bLen u + 1 = bLen v + c * (k₁ - k₂) := by
        have : c * (k₁ - k₂) + c * k₂ = c * k₁ := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        omega
      rw [heq, Nat.add_mul_mod_self_left]
  have hwalk_mod : ∀ t u v, WalkRel (M.ecEdge C) t u v → bLen v % c = (bLen u + t) % c := by
    intro t u v hw
    induction t generalizing v with
    | zero => rw [hw]; simp
    | succ t ih =>
      rcases hw with ⟨w, huw, hwv⟩
      rw [hedge_mod w v hwv, Nat.add_mod, ih w huw, ← Nat.add_mod, Nat.add_assoc]
  have hsame_class_walk : ∀ u ∈ C, ∀ v ∈ C, bLen u % c = bLen v % c →
      WalkRel (M.ecEdge C) M₀ u v := by
    intro u hu v hv hmod
    have hba_u : (bLen u + aLen u) % c = 0 := Nat.mod_eq_zero_of_dvd (hba_dvd u hu)
    have hsum_mod : (aLen u + bLen v) % c = 0 := by
      rw [Nat.add_mod, ← hmod, ← Nat.add_mod, Nat.add_comm (aLen u), hba_u]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
    have hle1 : aLen u ≤ Amax := le_trans (Nat.le_add_right _ _)
      (Finset.le_sup (f := fun x => aLen x + bLen x) (Finset.mem_univ u))
    have hle2 : bLen v ≤ Amax := le_trans (Nat.le_add_left _ _)
      (Finset.le_sup (f := fun x => aLen x + bLen x) (Finset.mem_univ v))
    have hkle : k ≤ 2 * Amax := by
      have : k ≤ c * k := Nat.le_mul_of_pos_left k hcpos
      omega
    have hm_ge : m₀ ≤ m₀ + 2 * Amax - k := by omega
    have hmid : WalkRel (M.ecEdge C) ((m₀ + 2 * Amax - k) * c) qstar qstar := hcmul _ hm_ge
    have htot : aLen u + (m₀ + 2 * Amax - k) * c + bLen v = M₀ := by
      have h1 : (m₀ + 2 * Amax - k) * c + k * c = (m₀ + 2 * Amax) * c := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : k * c = c * k := Nat.mul_comm k c
      omega
    rw [← htot]
    exact walkRel_add (walkRel_add (haWalk u hu) hmid) (hbWalk v hv)
  let classOf : ℕ → Set Q := fun r => {u | u ∈ C ∧ bLen u % c = r % c}
  have hclass_step : ∀ (d : PMF Q) (r : ℕ),
      probMass d (classOf r) ≤ probMass (M.dist d M.ecStayStrategy 1) (classOf (r + 1)) := by
    intro d r
    rw [MDP.ecStayStrategy, dist_ofMemoryless_succ, MDP.dist_zero, probMass_bind, probMass_eq_sum,
      ← Finset.sum_filter]
    have hstep1 : ∀ u ∈ classOf r,
        probMass ((M.ecStayDist u).bind fun a => M.delta u a) (classOf (r + 1)) = 1 := by
      intro u ⟨huC, humod⟩
      rw [probMass_eq_one_iff]
      intro v hv
      rw [PMF.mem_support_bind_iff] at hv
      rcases hv with ⟨a, ha, hvsupp⟩
      have huE : u ∈ M.endComponentUnion := M.maxEndComponent_subset_endComponentUnion qstar huC
      have hCeq : M.maxEndComponent u = C := M.maxEndComponent_eq_of_mem hqstar huC
      rw [M.ecStayDist_support_of_mem_ec huE, hCeq] at ha
      have hvC : v ∈ C := (M.mem_stayActions_iff.mp ha) hvsupp
      have huv : M.ecEdge C u v := (M.ecEdge_iff).mpr ⟨huC, hvC, a, ha, hvsupp⟩
      refine ⟨hvC, ?_⟩
      rw [hedge_mod u v huv, Nat.add_mod, humod, ← Nat.add_mod]
    calc ∑ u ∈ Finset.univ.filter (· ∈ classOf r), (d u).toReal
        = ∑ u ∈ Finset.univ.filter (· ∈ classOf r),
            (d u).toReal *
              probMass ((M.ecStayDist u).bind fun a => M.delta u a) (classOf (r + 1)) :=
          Finset.sum_congr rfl fun u hu => by
            rw [hstep1 u (Finset.mem_filter.mp hu).2, mul_one]
      _ ≤ ∑ u : Q, (d u).toReal *
            probMass ((M.ecStayDist u).bind fun a => M.delta u a) (classOf (r + 1)) :=
          Finset.sum_le_univ_sum_of_nonneg fun u =>
            mul_nonneg ENNReal.toReal_nonneg (probMass_nonneg _ _)
  have hmem_add : ∀ (d : PMF Q) (t s : ℕ),
      M.dist d M.ecStayStrategy (t + s) =
        M.dist (M.dist d M.ecStayStrategy t) M.ecStayStrategy s := by
    intro d t s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [← Nat.add_assoc, MDP.ecStayStrategy, dist_ofMemoryless_succ, dist_ofMemoryless_succ,
        ← MDP.ecStayStrategy, ih]
  have hclass_mono : ∀ (d : PMF Q) (r t : ℕ),
      probMass d (classOf r) ≤ probMass (M.dist d M.ecStayStrategy t) (classOf (r + t)) := by
    intro d r t
    induction t with
    | zero => simp
    | succ t ih =>
      calc probMass d (classOf r)
          ≤ probMass (M.dist d M.ecStayStrategy t) (classOf (r + t)) := ih
        _ ≤ probMass (M.dist (M.dist d M.ecStayStrategy t) M.ecStayStrategy 1)
              (classOf (r + t + 1)) := hclass_step _ (r + t)
        _ = probMass (M.dist d M.ecStayStrategy (t + 1)) (classOf (r + (t + 1))) := by
            rw [← hmem_add, Nat.add_assoc]
  have hwalk_back : ∀ (d : ℕ) (q : Q),
      q ∈ (M.dist d₀ Strategy.uniform (2 ^ n + d)).support ∩ C →
      ∃ u₀ ∈ (M.dist d₀ Strategy.uniform (2 ^ n)).support ∩ C, WalkRel (M.ecEdge C) d u₀ q := by
    intro d
    induction d with
    | zero => intro q hq; exact ⟨q, by simpa using hq, rfl⟩
    | succ d ih =>
      intro q hq
      obtain ⟨w, hw, hwq⟩ := ec_uniform_support_pred M d₀ hEC d hq
      obtain ⟨u₀, hu₀, hu₀w⟩ := ih w hw
      exact ⟨u₀, hu₀, w, hu₀w, hwq⟩
  refine ⟨minPosDistProb d₀ * β ^ (2 ^ n + M₀),
    mul_pos (minPosDistProb_pos d₀) (pow_pos hβpos _), fun i hi q ⟨hqsupp, hqC⟩ => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  by_cases hd : d < M₀
  · have hpow := freezingStrategy_support_ge_pow M d₀ (2 ^ n + d) q hqsupp
    have hpow_mono : β ^ (2 ^ n + M₀) ≤ β ^ (2 ^ n + d) :=
      pow_le_pow_of_le_one (le_of_lt hβpos) hβle1 (by omega)
    exact (mul_le_mul_of_nonneg_left hpow_mono (le_of_lt (minPosDistProb_pos d₀))).trans hpow
  · have hM₀le : M₀ ≤ d := by omega
    have hqE : q ∈ M.endComponentUnion := M.maxEndComponent_subset_endComponentUnion qstar hqC
    have hqu : q ∈ (M.dist d₀ Strategy.uniform (2 ^ n + d)).support ∩ C := by
      have hmem : q ∈ (M.dist d₀ M.freezingStrategy (2 ^ n + d)).support ∩ M.endComponentUnion :=
        ⟨hqsupp, hqE⟩
      rw [M.support_freezingStrategy_inter_ec_eq d₀ hi] at hmem
      exact ⟨hmem.1, hqC⟩
    obtain ⟨u₀, ⟨hu₀supp, hu₀C⟩, hwalk⟩ := hwalk_back d q hqu
    set d₀' := M.dist d₀ Strategy.uniform (2 ^ n)
    set t := d - M₀
    set r := bLen u₀
    have hu₀_ge : minPosDistProb d₀ * β ^ (2 ^ n) ≤ (d₀' u₀).toReal := by
      have h1 := freezingStrategy_support_ge_pow M d₀ (2 ^ n) u₀
      rw [M.dist_freezingStrategy_eq_uniform_of_le d₀ le_rfl] at h1
      exact h1 hu₀supp
    have hclass_ge : minPosDistProb d₀ * β ^ (2 ^ n) ≤
        probMass (M.dist d₀' M.ecStayStrategy t) (classOf (r + t)) :=
      (hu₀_ge.trans (toReal_le_probMass d₀' (T := classOf r) ⟨hu₀C, rfl⟩)).trans
        (hclass_mono d₀' r t)
    have hbind : M.dist (M.dist d₀' M.ecStayStrategy t) M.ecStayStrategy M₀ =
        (M.dist d₀' M.ecStayStrategy t).bind
          fun v => M.dist (PMF.pure v) M.ecStayStrategy M₀ := by
      rw [MDP.dist_eq_map_last, historyDist_eq_bind_pure, PMF.map_bind]
      congr 1; funext v; rw [MDP.dist_eq_map_last]
    have hq_eq : M.dist d₀ M.freezingStrategy (2 ^ n + d) =
        (M.dist d₀' M.ecStayStrategy t).bind fun v => M.dist (PMF.pure v) M.ecStayStrategy M₀ := by
      rw [M.dist_freezingStrategy_add, show d = t + M₀ by omega, hmem_add, hbind]
    have hmod_q : bLen q % c = (r + t) % c := by
      rw [hwalk_mod d u₀ q hwalk, show d = t + M₀ by omega, ← Nat.add_assoc,
        show M₀ = c * (m₀ + 2 * Amax) by simp [M₀, Nat.mul_comm], Nat.add_mul_mod_self_left]
    rw [hq_eq, toReal_bind_apply]
    calc minPosDistProb d₀ * β ^ (2 ^ n + M₀)
        = (minPosDistProb d₀ * β ^ (2 ^ n)) * β ^ M₀ := by rw [pow_add]; ring
      _ ≤ probMass (M.dist d₀' M.ecStayStrategy t) (classOf (r + t)) * β ^ M₀ :=
          mul_le_mul_of_nonneg_right hclass_ge (le_of_lt (pow_pos hβpos _))
      _ = ∑ v ∈ Finset.univ.filter (· ∈ classOf (r + t)),
            (M.dist d₀' M.ecStayStrategy t v).toReal * β ^ M₀ := by
          rw [probMass_eq_sum, ← Finset.sum_filter, Finset.sum_mul]
      _ ≤ ∑ v ∈ Finset.univ.filter (· ∈ classOf (r + t)),
            (M.dist d₀' M.ecStayStrategy t v).toReal *
              (M.dist (PMF.pure v) M.ecStayStrategy M₀ q).toReal := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hvC, hvmod⟩ := (Finset.mem_filter.mp hv).2
          have hvwalk : WalkRel (M.ecEdge C) M₀ v q :=
            hsame_class_walk v hvC q hqC (hvmod.trans hmod_q.symm)
          exact mul_le_mul_of_nonneg_left
            (ecStayStrategy_walk_prob_ge M hqstar M₀ v q hvwalk) ENNReal.toReal_nonneg
      _ ≤ ∑ v : Q, (M.dist d₀' M.ecStayStrategy t v).toReal *
            (M.dist (PMF.pure v) M.ecStayStrategy M₀ q).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ =>
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Uniform positive lower bound on all end-component states in the support of `M_i^{σ_f}` for
`i ≥ 2^n`. -/
theorem MDP.freezingStrategy_ec_lower_bound [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ≥ 2 ^ Fintype.card Q,
      ∀ q ∈ (M.dist d₀ M.freezingStrategy i).support ∩ M.endComponentUnion,
        ε ≤ (M.dist d₀ M.freezingStrategy i q).toReal := by
  classical
  let Efin : Finset Q := Finset.univ.filter (· ∈ M.endComponentUnion)
  by_cases hE : Efin.Nonempty
  · let f : Q → ℝ := fun u =>
      if hu : u ∈ M.endComponentUnion then
        Classical.choose (freezingStrategy_single_ec_lower_bound M d₀ hu)
      else 1
    refine ⟨Efin.inf' hE f, (Finset.lt_inf'_iff hE).mpr fun u hu => ?_,
      fun i hi q ⟨hqsupp, hqE⟩ => ?_⟩
    · have huE : u ∈ M.endComponentUnion := (Finset.mem_filter.mp hu).2
      simpa only [f, huE, ↓reduceDIte] using
        (Classical.choose_spec (freezingStrategy_single_ec_lower_bound M d₀ huE)).1
    · have hle1 : Efin.inf' hE f ≤ f q :=
        Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqE⟩)
      have hspec := (Classical.choose_spec (freezingStrategy_single_ec_lower_bound M d₀ hqE)).2
      exact hle1.trans (by
        simpa only [f, hqE, ↓reduceDIte] using
          hspec i hi q ⟨hqsupp, M.mem_maxEndComponent_self hqE⟩)
  · exact ⟨1, zero_lt_one, fun _ _ q ⟨_, hqE⟩ =>
      absurd ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqE⟩⟩ hE⟩

/-- Helper: `probMass d T ≤ probMass d (E ∩ T) + (1 - probMass d E)`. -/
private theorem probMass_le_inter_add_compl (d : PMF Q) (E T : Set Q) :
    probMass d T ≤ probMass d (E ∩ T) + (1 - probMass d E) := by
  classical
  have hsub : T ⊆ (E ∩ T) ∪ Eᶜ := fun x hx =>
    if hxE : x ∈ E then Or.inl ⟨hxE, hx⟩ else Or.inr hxE
  calc probMass d T
      ≤ probMass d ((E ∩ T) ∪ Eᶜ) := probMass_mono d hsub
    _ = probMass d (E ∩ T) + probMass d Eᶜ :=
        probMass_union_disjoint d (Set.disjoint_left.mpr fun _ hx hxc => hxc hx.1)
    _ = probMass d (E ∩ T) + (1 - probMass d E) := by rw [probMass_compl]

/-- **Lemma 6 (`lem:pos-bounded`), (b)**: `d₀ ∈ ⟨⟨>0⟩⟩_b^strongly(T)` iff
`∀ i ≥ 2^n, M_i^{σ_u}(ℰ ∩ T) > 0`. -/
theorem MDP.mem_winRegion_strongly_bounded_iff_uniform [Fintype Q] [Nonempty Q]
    [Fintype A] [Nonempty A] (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .strongly .bounded T ↔
      ∀ i ≥ 2 ^ Fintype.card Q,
        0 < probMass (M.dist d₀ Strategy.uniform i) (M.endComponentUnion ∩ T) := by
  rw [M.mem_winRegion_bounded_iff]
  constructor
  · rintro ⟨σ, ε, hε, hσ⟩
    obtain ⟨N, hN⟩ := isSyncSeq_strongly_iff.mp hσ
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨i₀, hi₀, hle0⟩
    have hzero_u : probMass (M.dist d₀ Strategy.uniform i₀) (M.endComponentUnion ∩ T) = 0 :=
      le_antisymm hle0 (probMass_nonneg _ _)
    obtain ⟨k₀, p, hkp, hp1, hper⟩ := M.dist_uniform_support_eventually_periodic d₀
    have hshift : ∀ m : ℕ,
        (M.dist d₀ Strategy.uniform (i₀ + m * p)).support =
          (M.dist d₀ Strategy.uniform i₀).support := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show i₀ + (m + 1) * p = (i₀ + m * p) + p by ring, hper _ (by omega), ih]
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (M.tendsto_endComponentUnion_one d₀ σ))
      (ε / 2) (half_pos hε)
    let m := max N K
    let j := i₀ + m * p
    have hmle : m ≤ m * p := Nat.le_mul_of_pos_right m hp1
    have hjN : N ≤ j := by have : N ≤ m := le_max_left N K; dsimp [j]; omega
    have hjK : K ≤ j := by have : K ≤ m := le_max_right N K; dsimp [j]; omega
    have hTge : ε ≤ probMass (M.dist d₀ σ j) T :=
      le_of_lt (isStrictlyPSynchronized_iff.mp (hN j hjN))
    have hEgt : 1 - ε / 2 < probMass (M.dist d₀ σ j) M.endComponentUnion := by
      have hdist := hK j hjK; rw [Real.dist_eq, abs_lt] at hdist; linarith
    have hET0 : probMass (M.dist d₀ σ j) (M.endComponentUnion ∩ T) = 0 := by
      rw [probMass_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
      rintro q ⟨hqsupp, hqET⟩
      have hqu : q ∈ (M.dist d₀ Strategy.uniform j).support :=
        M.support_dist_mono_of_supportLe d₀ (Strategy.supportLe_uniform σ) j hqsupp
      rw [hshift m] at hqu
      exact Set.eq_empty_iff_forall_notMem.mp ((probMass_eq_zero_iff _ _).mp hzero_u) q ⟨hqu, hqET⟩
    have hbound := probMass_le_inter_add_compl (M.dist d₀ σ j) M.endComponentUnion T
    linarith
  · intro hcond
    obtain ⟨ε, hεpos, hε⟩ := M.freezingStrategy_ec_lower_bound d₀
    refine ⟨M.freezingStrategy, ε / 2, half_pos hεpos,
      isSyncSeq_strongly_iff.mpr ⟨2 ^ Fintype.card Q, fun i hi => ?_⟩⟩
    obtain ⟨q, hqsupp, hqE, hqT⟩ :=
      (probMass_pos_iff_support_inter_nonempty _ _).mp (hcond i hi)
    have hqf : q ∈ (M.dist d₀ M.freezingStrategy i).support ∩ M.endComponentUnion := by
      rw [M.support_freezingStrategy_inter_ec_eq d₀ hi]; exact ⟨hqsupp, hqE⟩
    have hge := (hε i hi q hqf).trans (toReal_le_probMass _ hqT)
    rw [isStrictlyPSynchronized_iff]; linarith

/-- **Lemma 6 (`lem:pos-bounded`), (c)**: `d₀ ∈ ⟨⟨>0⟩⟩_b^always(T)` iff both
`∀ i ≥ 0, M_i^{σ_u}(T) > 0` and `∀ i ≥ 2^n, M_i^{σ_u}(ℰ ∩ T) > 0`. -/
theorem MDP.mem_winRegion_always_bounded_iff_uniform [Fintype Q] [Nonempty Q]
    [Fintype A] [Nonempty A] (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .always .bounded T ↔
      (∀ i : ℕ, 0 < probMass (M.dist d₀ Strategy.uniform i) T) ∧
      (∀ i ≥ 2 ^ Fintype.card Q,
        0 < probMass (M.dist d₀ Strategy.uniform i) (M.endComponentUnion ∩ T)) := by
  rw [M.winRegion_always_bounded_eq_inter, Set.mem_inter_iff,
    M.mem_winRegion_always_positive_iff_uniform, M.mem_winRegion_strongly_bounded_iff_uniform]

/-- Characterization of boundedly weakly synchronizing MDPs: `d₀ ∈ ⟨⟨>0⟩⟩_b^weakly(T)` iff some
state `q ∈ ℰ ∩ T` is reachable from `Supp(d₀)` along `M.uniformEdge`. -/
theorem MDP.mem_winRegion_weakly_bounded_iff_reach_ec [Finite Q] [Nonempty Q]
    [Finite A] [Nonempty A] (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .weakly .bounded T ↔
      ∃ q₀ ∈ d₀.support, ∃ q ∈ M.endComponentUnion ∩ T,
        Relation.ReflTransGen M.uniformEdge q₀ q := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  rw [M.mem_winRegion_bounded_iff]
  constructor
  · rintro ⟨σ, ε, hε, hσ⟩
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (M.tendsto_endComponentUnion_one d₀ σ))
      (ε / 2) (half_pos hε)
    obtain ⟨i, hiK, hiT⟩ := isSyncSeq_weakly_iff.mp hσ K
    have hTge : ε ≤ probMass (M.dist d₀ σ i) T := le_of_lt (isStrictlyPSynchronized_iff.mp hiT)
    have hEgt : 1 - ε / 2 < probMass (M.dist d₀ σ i) M.endComponentUnion := by
      have hdist := hK i hiK; rw [Real.dist_eq, abs_lt] at hdist; linarith
    have hpos : 0 < probMass (M.dist d₀ σ i) (M.endComponentUnion ∩ T) := by
      have hbound := probMass_le_inter_add_compl (M.dist d₀ σ i) M.endComponentUnion T; linarith
    obtain ⟨q, hqsupp, hqET⟩ := (probMass_pos_iff_support_inter_nonempty _ _).mp hpos
    have hqu : q ∈ (M.dist d₀ Strategy.uniform i).support :=
      M.support_dist_mono_of_supportLe d₀ (Strategy.supportLe_uniform σ) i hqsupp
    obtain ⟨q₀, hq₀, hwalk⟩ := (M.mem_dist_uniform_support_iff_walk d₀ i q).mp hqu
    exact ⟨q₀, hq₀, q, hqET, exists_walkRel_iff_reflTransGen.mp ⟨i, hwalk⟩⟩
  · rintro ⟨q₀, hq₀, q, ⟨hqE, hqT⟩, hrt⟩
    obtain ⟨k, hwalk⟩ := exists_walkRel_iff_reflTransGen.mpr hrt
    obtain ⟨L, hLpos, hloop⟩ := ec_exists_closed_walk M
      (M.isEndComponent_maxEndComponent hqE) (M.mem_maxEndComponent_self hqE)
    have hloop_u : WalkRel M.uniformEdge L q q :=
      walkRel_mono (fun _ _ h => let ⟨_, _, a, _, hs⟩ := M.ecEdge_iff.mp h; ⟨a, hs⟩) hloop
    have hloop_pow : ∀ m, WalkRel M.uniformEdge (m * L) q q := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul]; exact walkRel_add ih hloop_u
    obtain ⟨ε, hεpos, hε⟩ := M.freezingStrategy_ec_lower_bound d₀
    refine ⟨M.freezingStrategy, ε / 2, half_pos hεpos, isSyncSeq_weakly_iff.mpr fun N => ?_⟩
    let m := 2 ^ Fintype.card Q + N
    let i := k + m * L
    have hmle : m ≤ m * L := Nat.le_mul_of_pos_right m hLpos
    have hiN : N ≤ i := le_trans (Nat.le_add_left N _) (le_trans hmle (Nat.le_add_left _ k))
    have hi2n : 2 ^ Fintype.card Q ≤ i :=
      le_trans (Nat.le_add_right _ N) (le_trans hmle (Nat.le_add_left _ k))
    have hqu : q ∈ (M.dist d₀ Strategy.uniform i).support :=
      (M.mem_dist_uniform_support_iff_walk d₀ i q).mpr ⟨q₀, hq₀, walkRel_add hwalk (hloop_pow m)⟩
    have hqf : q ∈ (M.dist d₀ M.freezingStrategy i).support ∩ M.endComponentUnion := by
      rw [M.support_freezingStrategy_inter_ec_eq d₀ hi2n]; exact ⟨hqu, hqE⟩
    have hge := (hε i hi2n q hqf).trans (toReal_le_probMass _ hqT)
    exact ⟨i, hiN, by rw [isStrictlyPSynchronized_iff]; linarith⟩

/-- Explicit quantitative bound for eventually synchronizing MDPs (`main.tex` L1871–1874): whenever
`d₀ ∈ ⟨⟨>0⟩⟩^event(T)`, `Strategy.uniform` achieves probability mass at least
`α₀ · (α / |A|)^n` in `T` within fewer than `n` steps. -/
theorem MDP.event_bounded_explicit_bound [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (h : d₀ ∈ M.winRegion .event .positive T) :
    ∃ i < Fintype.card Q,
      minPosDistProb d₀ * (M.minPosProb / (Fintype.card A : ℝ)) ^ Fintype.card Q ≤
        probMass (M.dist d₀ Strategy.uniform i) T := by
  classical
  obtain ⟨q₀, hq₀, q, hqT, hrt⟩ := (M.mem_winRegion_event_positive_iff_reach d₀ T).mp h
  have hex : ∃ k, WalkRel M.uniformEdge k q₀ q := exists_walkRel_iff_reflTransGen.mpr hrt
  let k := Nat.find hex
  have hk : WalkRel M.uniformEdge k q₀ q := Nat.find_spec hex
  have hklt : k < Fintype.card Q := by
    by_contra hge
    push Not at hge
    obtain ⟨f, hf0, hflast, hfstep⟩ := walkRel_exists_seq hk
    have hnotinj : ¬ Function.Injective f := fun hinj => by
      have hle := Fintype.card_le_of_injective f hinj; rw [Fintype.card_fin] at hle; omega
    rw [Function.Injective] at hnotinj; push Not at hnotinj
    rcases hnotinj with ⟨a, b, hfab, hne⟩
    have hshort : ∀ x y : Fin (k + 1), x.1 < y.1 → f x = f y → False := by
      intro x y hxy hfeq
      have hw1 := walkRel_of_seq f hfstep (Nat.zero_le x.1) (Nat.lt_succ_iff.mp x.2)
      rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, hf0,
        show (⟨x.1, _⟩ : Fin (k + 1)) = x from Fin.eta x _] at hw1
      have hw2 := walkRel_of_seq f hfstep (Nat.lt_succ_iff.mp y.2) le_rfl
      rw [show (⟨y.1, _⟩ : Fin (k + 1)) = y from Fin.eta y _,
        show (⟨k, _⟩ : Fin (k + 1)) = Fin.last k from rfl, hflast, ← hfeq] at hw2
      exact Nat.find_min hex (show x.1 - 0 + (k - y.1) < k by omega) (walkRel_add hw1 hw2)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hshort a b hlt hfab
    · exact hshort b a hgt hfab.symm
  have hkle2n : k ≤ 2 ^ Fintype.card Q :=
    le_of_lt (lt_of_lt_of_le hklt (Nat.le_of_lt (Nat.lt_two_pow_self)))
  have hqsupp : q ∈ (M.dist d₀ M.freezingStrategy k).support := by
    rw [M.dist_freezingStrategy_eq_uniform_of_le d₀ hkle2n]
    exact (M.mem_dist_uniform_support_iff_walk d₀ k q).mpr ⟨q₀, hq₀, hk⟩
  have hge := freezingStrategy_support_ge_pow M d₀ k q hqsupp
  rw [M.dist_freezingStrategy_eq_uniform_of_le d₀ hkle2n] at hge
  set β := M.minPosProb / (Fintype.card A : ℝ)
  have hβpos : 0 < β := div_pos M.minPosProb_pos (by exact_mod_cast Fintype.card_pos (α := A))
  have hβle1 : β ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Fintype.card_pos (α := A))]
    exact M.minPosProb_le_one.trans (by exact_mod_cast Fintype.card_pos (α := A))
  have hpow : β ^ Fintype.card Q ≤ β ^ k := pow_le_pow_of_le_one (le_of_lt hβpos) hβle1 (by omega)
  exact ⟨k, hklt, ((mul_le_mul_of_nonneg_left hpow (le_of_lt (minPosDistProb_pos d₀))).trans
    hge).trans (toReal_le_probMass _ hqT)⟩

end FreezingStrategyAndLemma6

section Figure1Witness

/-- The two-state Markov chain of **Figure 1 (`fig:mc`)**: `false` (`q₀`, initial and target)
transitions with probability `1/2` to `false` and `1/2` to `true`, while `true` (`q₁`) is
absorbing. -/
noncomputable def fig1MDP : MDP Bool Unit where
  delta q _ := if q = false then Cslib.Probability.PMF.uniformOfFintype Bool else PMF.pure true

/-- **Figure 1 (`fig:mc`) separation witness**: `PMF.pure false` in `fig1MDP` with `T = {false}` is
positively winning in all four synchronizing modes and boundedly winning in `event`, but NOT
boundedly winning in `weakly`, `strongly`, or `always`. -/
theorem fig1_positive_not_bounded :
    let d₀ : PMF Bool := PMF.pure false
    let T : Set Bool := {false}
    (∀ mode : SyncMode, d₀ ∈ fig1MDP.winRegion mode .positive T) ∧
    d₀ ∈ fig1MDP.winRegion .event .bounded T ∧
    d₀ ∉ fig1MDP.winRegion .weakly .bounded T ∧
    d₀ ∉ fig1MDP.winRegion .strongly .bounded T ∧
    d₀ ∉ fig1MDP.winRegion .always .bounded T := by
  intro d₀ T
  have hsupp_bool : ∀ b : Bool, b ∈ (Cslib.Probability.PMF.uniformOfFintype Bool).support := by
    intro b
    rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
    simp
  have hloop : fig1MDP.uniformEdge false false := ⟨(), by simp [fig1MDP, hsupp_bool]⟩
  have hwalk_all : ∀ i : ℕ, WalkRel fig1MDP.uniformEdge i false false := by
    intro i; induction i with | zero => rfl | succ i ih => exact ⟨false, ih, hloop⟩
  have halways_pos : d₀ ∈ fig1MDP.winRegion .always .positive T := by
    rw [fig1MDP.mem_winRegion_always_positive_iff_uniform]
    intro i
    rw [probMass_pos_iff_support_inter_nonempty]
    exact ⟨false, (fig1MDP.mem_dist_uniform_support_iff_walk d₀ i false).mpr
      ⟨false, by simp [d₀], hwalk_all i⟩, rfl⟩
  have hall_pos : ∀ mode : SyncMode, d₀ ∈ fig1MDP.winRegion mode .positive T := by
    intro mode
    cases mode with
    | always => exact halways_pos
    | strongly => exact fig1MDP.winRegion_always_subset_strongly .positive T halways_pos
    | weakly =>
      exact fig1MDP.winRegion_strongly_subset_weakly .positive T
        (fig1MDP.winRegion_always_subset_strongly .positive T halways_pos)
    | event =>
      exact fig1MDP.winRegion_weakly_subset_event .positive T
        (fig1MDP.winRegion_strongly_subset_weakly .positive T
          (fig1MDP.winRegion_always_subset_strongly .positive T halways_pos))
  have hevent_bound : d₀ ∈ fig1MDP.winRegion .event .bounded T := by
    rw [← fig1MDP.winRegion_event_positive_eq_bounded]; exact hall_pos .event
  have hnot_weakly_bound : d₀ ∉ fig1MDP.winRegion .weakly .bounded T := by
    rw [fig1MDP.mem_winRegion_weakly_bounded_iff_reach_ec]
    rintro ⟨_, _, q, ⟨hqE, hqT⟩, _⟩
    have hqf : q = false := hqT; subst hqf
    obtain ⟨C, hEC, hfC⟩ := fig1MDP.mem_endComponentUnion_iff.mp hqE
    obtain ⟨_, hclosed, hconn⟩ := fig1MDP.isEndComponent_iff.mp hEC
    obtain ⟨a, ha⟩ := (fig1MDP.isClosed_iff.mp hclosed) false hfC
    have htC : true ∈ C := (fig1MDP.mem_stayActions_iff.mp ha) (by simp [fig1MDP, hsupp_bool])
    have hstay_true : ∀ u, Relation.ReflTransGen (fig1MDP.ecEdge C) true u → u = true := by
      intro u hu
      induction hu with
      | refl => rfl
      | tail _ hstep ih =>
        obtain ⟨_, _, _, _, husupp⟩ := fig1MDP.ecEdge_iff.mp hstep
        subst ih; simpa [fig1MDP] using husupp
    exact absurd (hstay_true false (hconn true htC false hfC)) (by decide)
  exact ⟨hall_pos, hevent_bound, hnot_weakly_bound,
    fun h => hnot_weakly_bound (fig1MDP.winRegion_strongly_subset_weakly .bounded T h),
    fun h => hnot_weakly_bound (fig1MDP.winRegion_strongly_subset_weakly .bounded T
      (fig1MDP.winRegion_always_subset_strongly .bounded T h))⟩

end Figure1Witness

end Papers.arxiv_2204_12814
