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

public import Papers.arxiv_2204_12814.WeaklySyncSureLoop

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Always Synchronizing Markov Decision Processes

This module formalizes Section 5 of Doyen and van den Bogaard (`arXiv:2204.12814`):

* Sure safety fixed point `M.safeSet T` (`ν X. T ∩ Pre(X)`) and `[DMS19, Lemma 2]`: coincidence
  of sure, almost-sure, and limit-sure always synchronizing winning regions with sure safety `□ T`.
* Sure reachability fixed point `M.sureReachSet S` (`μ X. S ∪ Pre(X)`) and `[DMS19, Lemma 27 &
  Corollary 28]`: characterization of sure and almost-sure/limit-sure strongly synchronizing
  winning regions via sure and almost-sure reachability of `M.safeSet T`.
* **Theorem 3** (`theo:epsilon-always-strongly`): quantitative bounds for always synchronizing
  (`ε_a = α₀ · α^n / n`) and strongly synchronizing (`ε_s = α₀ · α^(2n) / n^2` and `1`-sync
  gaps `i_{j+1} - i_j ≤ n`). Includes both the non-strict `≤ 1 - ε` bounds holding for all `n ≥ 1`
  (matching `main.tex` L1558), the strict `< 1 - ε` bounds holding for all `n ≥ 2`, and a
  compiling `n = 1, T = ∅` counterexample showing literal strict `<` fails at `n = 1`.

## Main definitions

* `MDP.safeIter`, `MDP.safeSet`: greatest fixed point `ν X. T ∩ Pre(X)` (sure winning region for
  safety `□ T`).
* `MDP.sureReachIter`, `MDP.sureReachSet`: least fixed point `μ X. S ∪ Pre(X)` (sure winning
  region for reachability `◇ S`).

## Main results

* `MDP.mem_winRegion_always_sure_iff`, `MDP.winRegion_always_sure_eq_almost`,
  `MDP.winRegion_always_sure_eq_limit`: `[DMS19, Lemma 2]`.
* `MDP.mem_winRegion_strongly_sure_iff`, `MDP.mem_winRegion_strongly_almost_iff`,
  `MDP.winRegion_strongly_limit_eq_almost`: `[DMS19, Lemma 27 & Corollary 28]`.
* `MDP.not_sure_always_bound_le`, `MDP.not_sure_always_bound_lt`,
  `MDP.not_sure_strongly_gaps`, `MDP.not_almost_strongly_bound_le`,
  `MDP.not_almost_strongly_bound_lt`: **Theorem 3** (`theo:epsilon-always-strongly`).
* `theo3_strict_counterexample_card_one`: compiling `n = 1, T = ∅` disproof of the literal strict
  `< 1 - ε_a` and `< 1 - ε_s` inequalities in Theorem 3 bullets 1 and 3.
-/

open Filter
open scoped ENNReal

public section

namespace Papers.arxiv_2204_12814

section Helpers

variable {Q A : Type*}

/-- Decomposing `M.historyDist d₀ σ j` as a bind over the initial distribution `d₀`. -/
theorem historyDist_eq_bind_pure (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (j : ℕ) :
    M.historyDist d₀ σ j = d₀.bind fun q => M.historyDist (PMF.pure q) σ j := by
  induction j with
  | zero =>
    rw [MDP.historyDist_zero]
    ext ρ
    simp only [PMF.map_apply, PMF.bind_apply, MDP.historyDist_zero]
    refine tsum_congr fun q => ?_
    rw [tsum_eq_single q]
    · simp
    · intro x hx; simp [hx]
  | succ j ih =>
    rw [MDP.historyDist_succ, ih, PMF.bind_bind]
    congr 1; funext q
    rw [MDP.historyDist_succ]

private theorem dist_eq_bind_pure (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (j : ℕ) :
    M.dist d₀ σ j = d₀.bind fun q => M.dist (PMF.pure q) σ j := by
  rw [MDP.dist_eq_map_last, historyDist_eq_bind_pure, PMF.map_bind]
  congr 1; funext q
  rw [MDP.dist_eq_map_last]

private theorem map_last_append_historyDist (M : MDP Q A) (ρ₁ : History Q A) (σ : Strategy Q A)
    (j : ℕ) :
    ((M.historyDist (PMF.pure ρ₁.last) σ j).map (ρ₁.append ·)).map History.last =
      M.dist (PMF.pure ρ₁.last) σ j := by
  rw [MDP.dist_eq_map_last, PMF.map_comp]
  ext q'
  simp only [PMF.map_apply]
  refine tsum_congr fun ρ₂ => ?_
  by_cases hmem : ρ₂ ∈ (M.historyDist (PMF.pure ρ₁.last) σ j).support
  · have hlast := history_last_append_of_eq (historyDist_pure_first M ρ₁.last σ j ρ₂ hmem).symm
    rw [Function.comp_apply, hlast]
  · rw [PMF.mem_support_iff, not_not] at hmem
    simp [hmem]

private theorem dist_pure_succ (M : MDP Q A) (q : Q) (σ : Strategy Q A) (j : ℕ) :
    M.dist (PMF.pure q) σ (j + 1) =
      (σ (.start q)).bind fun a =>
        (M.delta q a).bind fun q' =>
          M.dist (PMF.pure q') (σ.shift (.step (.start q) a q')) j := by
  have h1 : M.historyDist (PMF.pure q) σ 1 =
      (σ (.start q)).bind fun a => (M.delta q a).map fun q' => History.step (.start q) a q' := by
    rw [MDP.historyDist_succ, MDP.historyDist_zero, PMF.pure_map, PMF.pure_bind]; rfl
  rw [MDP.dist_eq_map_last, show j + 1 = 1 + j by omega, historyDist_add, h1, PMF.map_bind,
    PMF.bind_bind]
  congr 1; funext a
  rw [PMF.bind_map]
  congr 1; funext q'
  exact map_last_append_historyDist M (.step (.start q) a q') (σ.shift (.step (.start q) a q')) j

/-- One-step recurrence for distributions under a memoryless strategy. -/
theorem dist_ofMemoryless_succ (M : MDP Q A) (d₀ : PMF Q) (f : Q → PMF A) (k : ℕ) :
    M.dist d₀ (Strategy.ofMemoryless f) (k + 1) =
      (M.dist d₀ (Strategy.ofMemoryless f) k).bind fun q => (f q).bind fun a => M.delta q a := by
  rw [Strategy.ofMemoryless_eq_ofMarkov, M.dist_ofMarkov_succ]

/-- Lower bound on `M_j^σ(S)` from a single initial state `q`. -/
theorem probMass_dist_ge_single [Finite Q] (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (j : ℕ) (S : Set Q) (q : Q) :
    (d₀ q).toReal * probMass (M.dist (PMF.pure q) σ j) S ≤ probMass (M.dist d₀ σ j) S := by
  let _ : Fintype Q := Fintype.ofFinite Q
  conv_rhs => rw [dist_eq_bind_pure, probMass_bind]
  exact Finset.single_le_sum
    (f := fun x => (d₀ x).toReal * probMass (M.dist (PMF.pure x) σ j) S)
    (fun x _ => mul_nonneg ENNReal.toReal_nonneg (probMass_nonneg _ _))
    (Finset.mem_univ q)

private theorem historyProb_nonneg (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (ρ : History Q A) : 0 ≤ M.historyProb d₀ σ ρ := by
  induction ρ with
  | start _ => rw [MDP.historyProb_start]; exact ENNReal.toReal_nonneg
  | step ρ a q ih =>
    rw [MDP.historyProb_step]
    exact mul_nonneg (mul_nonneg ih ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

private theorem isCompatibleHistory_step_iff (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (ρ : History Q A) (a : A) (q : Q) :
    M.IsCompatibleHistory d₀ σ (.step ρ a q) ↔
      M.IsCompatibleHistory d₀ σ ρ ∧ a ∈ (σ ρ).support ∧ q ∈ (M.delta ρ.last a).support := by
  simp only [MDP.isCompatibleHistory_iff, MDP.historyProb_step, PMF.mem_support_iff]
  have h1 := historyProb_nonneg M d₀ σ ρ
  have h2 : 0 ≤ (σ ρ a).toReal := ENNReal.toReal_nonneg
  have h3 : 0 ≤ (M.delta ρ.last a q).toReal := ENNReal.toReal_nonneg
  have hpos1 : 0 < (σ ρ a).toReal ↔ σ ρ a ≠ 0 :=
    ⟨fun h h0 => by simp [h0] at h, fun h => ENNReal.toReal_pos h (pmf_apply_ne_top _ _)⟩
  have hpos2 : 0 < (M.delta ρ.last a q).toReal ↔ M.delta ρ.last a q ≠ 0 :=
    ⟨fun h h0 => by simp [h0] at h, fun h => ENNReal.toReal_pos h (pmf_apply_ne_top _ _)⟩
  rw [← hpos1, ← hpos2]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · by_contra hle; push Not at hle; rw [le_antisymm hle h1] at h; simp at h
    · by_contra hle; push Not at hle; rw [le_antisymm hle h2] at h; simp at h
    · by_contra hle; push Not at hle; rw [le_antisymm hle h3] at h; simp at h
  · rintro ⟨ha, hb, hc⟩; exact mul_pos (mul_pos ha hb) hc

/-- Support-level characterization of compatible infinite paths. -/
theorem isCompatiblePath_iff_support (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (π : ℕ → Q × A) :
    M.IsCompatiblePath d₀ σ π ↔
      (π 0).1 ∈ d₀.support ∧ ∀ k : ℕ,
        (π k).2 ∈ (σ (History.ofPath π k)).support ∧
        (π (k + 1)).1 ∈ (M.delta (π k).1 (π k).2).support := by
  rw [M.isCompatiblePath_iff]
  have hlast : ∀ k, (History.ofPath π k).last = (π k).1 := fun k => by cases k <;> rfl
  constructor
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · have h0 := (M.isCompatibleHistory_iff d₀ σ (.start (π 0).1)).mp (h 0)
      rw [MDP.historyProb_start] at h0
      rw [PMF.mem_support_iff]; intro hz; simp [hz] at h0
    · have hk := (isCompatibleHistory_step_iff M d₀ σ _ _ _).mp (h (k + 1))
      exact ⟨hk.2.1, by rw [← hlast k]; exact hk.2.2⟩
  · rintro ⟨h0, hstep⟩ k
    induction k with
    | zero =>
      rw [M.isCompatibleHistory_iff]
      change 0 < M.historyProb d₀ σ (.start (π 0).1)
      rw [MDP.historyProb_start]
      exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp h0) (pmf_apply_ne_top _ _)
    | succ k ih =>
      exact (isCompatibleHistory_step_iff M d₀ σ _ _ _).mpr
        ⟨ih, (hstep k).1, by rw [hlast k]; exact (hstep k).2⟩

/-- Every finite prefix of a compatible path belongs to the support of `M.historyDist`. -/
theorem ofPath_mem_support_historyDist_of_compatible (M : MDP Q A) (d₀ : PMF Q)
    (σ : Strategy Q A) (π : ℕ → Q × A) (hπ : M.IsCompatiblePath d₀ σ π) (N : ℕ) :
    History.ofPath π N ∈ (M.historyDist d₀ σ N).support := by
  have hlen : (History.ofPath π N).len = N := by
    induction N with | zero => rfl | succ k ih => exact congrArg Nat.succ ih
  have hpos : 0 < (M.historyDist d₀ σ N (History.ofPath π N)).toReal := by
    rw [M.historyDist_apply_toReal]
    simp only [hlen, ↓reduceIte]
    exact (M.isCompatibleHistory_iff d₀ σ _).mp ((M.isCompatiblePath_iff d₀ σ π).mp hπ N)
  rw [PMF.mem_support_iff]; intro h0; simp [h0] at hpos

private def historyStateAt : History Q A → ℕ → Q
  | .start q, _ => q
  | .step ρ _ q, k => if k ≤ ρ.len then historyStateAt ρ k else q

private def historyActAt (default : A) : History Q A → ℕ → A
  | .start _, _ => default
  | .step ρ a _, k => if k < ρ.len then historyActAt default ρ k else a

private theorem exists_compatiblePath_extending_support [Nonempty A] (M : MDP Q A) (d₀ : PMF Q)
    (σ : Strategy Q A) {k : ℕ} (ρ : History Q A) (hρ : ρ ∈ (M.historyDist d₀ σ k).support) :
    ∃ π : ℕ → Q × A, M.IsCompatiblePath d₀ σ π ∧ History.ofPath π ρ.len = ρ := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hlen := M.len_eq_of_mem_support_historyDist d₀ σ hρ
  have hcomp_ρ : M.IsCompatibleHistory d₀ σ ρ := by
    rw [M.isCompatibleHistory_iff]
    have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hρ) (pmf_apply_ne_top _ _)
    rw [M.historyDist_apply_toReal] at hpos
    simpa [hlen] using hpos
  let extH : ℕ → History Q A := Nat.rec ρ fun _ cur =>
    let a := Classical.choose (σ cur).support_nonempty
    let q' := Classical.choose (M.delta cur.last a).support_nonempty
    .step cur a q'
  let π : ℕ → Q × A := fun j =>
    if j < ρ.len then (historyStateAt ρ j, historyActAt a₀ ρ j)
    else ((extH (j - ρ.len)).last, Classical.choose (σ (extH (j - ρ.len))).support_nonempty)
  have hstate_last : ∀ ρ' : History Q A, historyStateAt ρ' ρ'.len = ρ'.last := fun ρ' => by
    cases ρ' with | start _ => rfl | step r _ _ => simp [historyStateAt]
  have hpref_gen : ∀ (ρ' : History Q A) (π' : ℕ → Q × A),
      (∀ j ≤ ρ'.len, (π' j).1 = historyStateAt ρ' j) →
      (∀ j < ρ'.len, (π' j).2 = historyActAt a₀ ρ' j) →
      History.ofPath π' ρ'.len = ρ' := by
    intro ρ' π'
    induction ρ' with
    | start q => intro hs _; exact congrArg History.start (hs 0 le_rfl)
    | step r a q ih =>
      intro hs ha
      have hsub := ih (fun j hj => by simpa [historyStateAt, hj] using hs j (Nat.le_succ_of_le hj))
        (fun j hj => by simpa [historyActAt, hj] using ha j (Nat.lt_succ_of_lt hj))
      change History.step (History.ofPath π' r.len) (π' r.len).2 (π' (r.len + 1)).1 = .step r a q
      rw [hsub, ha r.len (Nat.lt_succ_self _), hs (r.len + 1) le_rfl]
      simp [historyActAt, historyStateAt]
  have hpref : History.ofPath π ρ.len = ρ := hpref_gen ρ π
    (fun j hj => by
      by_cases hlt : j < ρ.len
      · simp [π, hlt]
      · have heq : j = ρ.len := by omega
        subst heq; simp [π, extH, hstate_last])
    (fun j hj => by simp [π, hj])
  have hcomp_pref : ∀ (ρ' : History Q A) (π' : ℕ → Q × A), M.IsCompatibleHistory d₀ σ ρ' →
      History.ofPath π' ρ'.len = ρ' →
      ∀ j ≤ ρ'.len, M.IsCompatibleHistory d₀ σ (History.ofPath π' j) := by
    intro ρ' π'
    induction ρ' with
    | start q =>
      intro hc hp j hj
      have hj0 : j = 0 := by simp [History.len_start] at hj; omega
      subst hj0; rw [show History.ofPath π' 0 = .start q from hp]; exact hc
    | step r a q ih =>
      intro hc hp j hj
      by_cases hle : j ≤ r.len
      · have hpr : History.ofPath π' r.len = r := by
          change History.step (History.ofPath π' r.len) _ _ = History.step r a q at hp
          exact (History.step.inj hp).1
        exact ih ((isCompatibleHistory_step_iff M d₀ σ r a q).mp hc).1 hpr j hle
      · have hjeq : j = r.len + 1 := by simp [History.len_step] at hj; omega
        rw [hjeq, show History.ofPath π' (r.len + 1) = .step r a q from hp]; exact hc
  have hext : ∀ d, History.ofPath π (ρ.len + d) = extH d ∧ M.IsCompatibleHistory d₀ σ (extH d) := by
    intro d
    induction d with
    | zero => exact ⟨by simpa [extH] using hpref, hcomp_ρ⟩
    | succ d ih =>
      let a' := Classical.choose (σ (extH d)).support_nonempty
      have hact : (π (ρ.len + d)).2 = a' := by simp [π, a']
      have hst : (π (ρ.len + d + 1)).1 =
          Classical.choose (M.delta (extH d).last a').support_nonempty := by
        have hnot : ¬ (ρ.len + d + 1 < ρ.len) := by omega
        have hsub : ρ.len + d + 1 - ρ.len = d + 1 := by omega
        simp only [π, hnot, ↓reduceIte, hsub]; rfl
      refine ⟨?_, ?_⟩
      · change History.step (History.ofPath π (ρ.len + d))
          (π (ρ.len + d)).2 (π (ρ.len + d + 1)).1 = _
        rw [ih.1, hact, hst]
      · exact (isCompatibleHistory_step_iff M d₀ σ _ _ _).mpr ⟨ih.2,
          Classical.choose_spec (σ (extH d)).support_nonempty,
          Classical.choose_spec (M.delta (extH d).last _).support_nonempty⟩
  refine ⟨π, (M.isCompatiblePath_iff d₀ σ π).mpr fun j => ?_, hpref⟩
  by_cases hle : j ≤ ρ.len
  · exact hcomp_pref ρ π hcomp_ρ hpref j hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : ρ.len ≤ j)
    rw [(hext d).1]; exact (hext d).2

/-- Sure winning implies almost-sure winning for every synchronizing mode. -/
theorem MDP.winRegion_sure_subset_almost (M : MDP Q A) (mode : SyncMode) (T : Set Q) :
    M.winRegion mode .sure T ⊆ M.winRegion mode .almost T := by
  intro d₀ h
  rw [M.mem_winRegion_sure_iff] at h
  rw [M.mem_winRegion_almost_iff]
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ, fun ε hε => ?_⟩
  have hle : ∀ i, IsPSynchronized 1 T (M.dist d₀ σ i) →
      IsPSynchronized (1 - ε) T (M.dist d₀ σ i) := fun i hi =>
    isPSynchronized_iff.mpr (by linarith [isPSynchronized_iff.mp hi])
  cases mode with
  | event =>
    obtain ⟨i, hi⟩ := isSyncSeq_event_iff.mp hσ
    exact isSyncSeq_event_iff.mpr ⟨i, hle i hi⟩
  | weakly =>
    exact isSyncSeq_weakly_iff.mpr fun N =>
      let ⟨i, hiN, hi⟩ := isSyncSeq_weakly_iff.mp hσ N; ⟨i, hiN, hle i hi⟩
  | strongly =>
    obtain ⟨N, hN⟩ := isSyncSeq_strongly_iff.mp hσ
    exact isSyncSeq_strongly_iff.mpr ⟨N, fun i hi => hle i (hN i hi)⟩
  | always =>
    exact isSyncSeq_always_iff.mpr fun i => hle i (isSyncSeq_always_iff.mp hσ i)

/-- Almost-sure winning implies limit-sure winning for every synchronizing mode. -/
theorem MDP.winRegion_almost_subset_limit (M : MDP Q A) (mode : SyncMode) (T : Set Q) :
    M.winRegion mode .almost T ⊆ M.winRegion mode .limit T := by
  intro d₀ h
  rw [M.mem_winRegion_almost_iff] at h
  rw [M.mem_winRegion_limit_iff]
  rcases h with ⟨σ, hσ⟩
  exact fun ε hε => ⟨σ, hσ ε hε⟩

/-- Sure winning implies limit-sure winning for every synchronizing mode. -/
theorem MDP.winRegion_sure_subset_limit (M : MDP Q A) (mode : SyncMode) (T : Set Q) :
    M.winRegion mode .sure T ⊆ M.winRegion mode .limit T :=
  (M.winRegion_sure_subset_almost mode T).trans (M.winRegion_almost_subset_limit mode T)

end Helpers

section SafetyRegion

variable {Q A : Type*}

/-- Iterated safety operator `S_0 = T`, `S_{k+1} = T ∩ Pre(S_k)`. -/
def MDP.safeIter (M : MDP Q A) (T : Set Q) : ℕ → Set Q
  | 0 => T
  | k + 1 => T ∩ M.pre (M.safeIter T k)

/-- Unfolding `M.safeIter T 0`. -/
@[simp] theorem MDP.safeIter_zero (M : MDP Q A) (T : Set Q) : M.safeIter T 0 = T := by rfl

/-- Unfolding `M.safeIter T (k + 1)`. -/
@[simp] theorem MDP.safeIter_succ (M : MDP Q A) (T : Set Q) (k : ℕ) :
    M.safeIter T (k + 1) = T ∩ M.pre (M.safeIter T k) := by rfl

/-- Greatest fixed point `ν X. T ∩ Pre(X)`: the sure-winning region for safety `□ T`. -/
def MDP.safeSet (M : MDP Q A) (T : Set Q) : Set Q :=
  ⋂ k : ℕ, M.safeIter T k

/-- Membership characterization for `M.safeSet T`. -/
theorem MDP.mem_safeSet_iff (M : MDP Q A) (T : Set Q) (q : Q) :
    q ∈ M.safeSet T ↔ ∀ k : ℕ, q ∈ M.safeIter T k := by
  simp [MDP.safeSet]

/-- `M.safeIter T` is antitone. -/
theorem MDP.safeIter_antitone (M : MDP Q A) (T : Set Q) : Antitone (M.safeIter T) := by
  refine antitone_nat_of_succ_le fun k => ?_
  induction k with
  | zero => exact Set.inter_subset_left
  | succ k ih => exact Set.inter_subset_inter_right T (M.pre_mono ih)

/-- Every iterate `M.safeIter T k` is a subset of `T`. -/
theorem MDP.safeIter_subset (M : MDP Q A) (T : Set Q) (k : ℕ) : M.safeIter T k ⊆ T :=
  M.safeIter_antitone T (Nat.zero_le k)

/-- `M.safeSet T` is a subset of `T`. -/
theorem MDP.safeSet_subset (M : MDP Q A) (T : Set Q) : M.safeSet T ⊆ T :=
  fun _ h => (M.mem_safeSet_iff T _).mp h 0

/-- On a finite nonempty MDP, `M.safeIter T` stabilizes by step `|Q| - 1`. -/
theorem MDP.safeSet_eq_safeIter_pred [Fintype Q] [Nonempty Q] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    M.safeSet T = M.safeIter T (Fintype.card Q - 1) := by
  classical
  have hconst : ∀ m, M.safeIter T (m + 1) = M.safeIter T m →
      ∀ j ≥ m, M.safeIter T j = M.safeIter T m := by
    intro m hm j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, MDP.safeIter_succ, ih (Nat.le_add_right m d), ← MDP.safeIter_succ, hm]
  have hstab : M.safeIter T (Fintype.card Q) = M.safeIter T (Fintype.card Q - 1) := by
    by_cases hTun : T = Set.univ
    · have hall : ∀ k, M.safeIter T k = Set.univ := by
        intro k
        induction k with
        | zero => simpa using hTun
        | succ k ih =>
          rw [MDP.safeIter_succ, ih, hTun]
          ext q; simp only [Set.mem_inter_iff, Set.mem_univ, true_and, iff_true]
          obtain ⟨a⟩ := ‹Nonempty A›
          exact M.mem_pre_iff.mpr ⟨a, Set.subset_univ _⟩
      rw [hall, hall]
    · by_cases hex : ∃ k < Fintype.card Q - 1, M.safeIter T (k + 1) = M.safeIter T k
      · rcases hex with ⟨k, hlt, heq⟩
        have h1 := hconst k heq (Fintype.card Q) (by omega)
        have h2 := hconst k heq (Fintype.card Q - 1) (by omega)
        rw [h1, h2]
      · push Not at hex
        have hdrop : ∀ k ≤ Fintype.card Q - 1,
            (Finset.univ.filter (· ∈ M.safeIter T k)).card + k ≤
              (Finset.univ.filter (· ∈ T)).card := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hlt : k < Fintype.card Q - 1 := by omega
            have hsub := M.safeIter_antitone T (Nat.le_succ k)
            have hne := hex k hlt
            have hss : Finset.univ.filter (· ∈ M.safeIter T (k + 1)) ⊂
                Finset.univ.filter (· ∈ M.safeIter T k) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun x hx => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                exact hsub hx, fun heqF => hne ?_⟩
              ext x
              have := Finset.ext_iff.mp heqF x
              simpa using this
            have hcard_lt := Finset.card_lt_card hss
            have := ih (Nat.le_of_succ_le hk)
            omega
        have hTlt : (Finset.univ.filter (· ∈ T)).card < Fintype.card Q := by
          have hne : Finset.univ.filter (· ∈ T) ≠ Finset.univ := by
            intro heq; apply hTun; ext q
            have := Finset.ext_iff.mp heq q; simpa using this
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hne⟩)
        have h0 := hdrop (Fintype.card Q - 1) le_rfl
        have hemp : M.safeIter T (Fintype.card Q - 1) = ∅ := by
          have hc0 : (Finset.univ.filter (· ∈ M.safeIter T (Fintype.card Q - 1))).card = 0 := by
            have := Fintype.card_pos (α := Q); omega
          rw [Finset.card_eq_zero] at hc0
          ext q
          have := Finset.ext_iff.mp hc0 q
          simpa using this
        have hsubn := M.safeIter_antitone T (Nat.sub_le (Fintype.card Q) 1)
        rw [hemp] at hsubn ⊢
        exact Set.subset_empty_iff.mp hsubn
  have hn1 : Fintype.card Q - 1 + 1 = Fintype.card Q := Nat.sub_add_cancel Fintype.card_pos
  rw [← hn1] at hstab
  ext q
  rw [M.mem_safeSet_iff]
  constructor
  · intro h; exact h (Fintype.card Q - 1)
  · intro h k
    by_cases hk : k ≤ Fintype.card Q - 1
    · exact M.safeIter_antitone T hk h
    · rw [hconst (Fintype.card Q - 1) hstab k (by omega)]
      exact h

/-- Fixed-point equation `M.safeSet T = T ∩ Pre(M.safeSet T)`. -/
theorem MDP.safeSet_eq_inter_pre [Finite Q] [Nonempty Q] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    M.safeSet T = T ∩ M.pre (M.safeSet T) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  have h0 := M.safeSet_eq_safeIter_pred T
  have h1 : M.safeSet T ⊆ M.safeIter T (Fintype.card Q - 1 + 1) :=
    fun _ h => (M.mem_safeSet_iff T _).mp h _
  have h2 : M.safeIter T (Fintype.card Q - 1 + 1) ⊆ M.safeSet T := by
    rw [h0]; exact M.safeIter_antitone T (Nat.le_succ _)
  have heq : M.safeSet T = M.safeIter T (Fintype.card Q - 1 + 1) := Set.Subset.antisymm h1 h2
  conv_lhs => rw [heq, MDP.safeIter_succ, ← h0]

/-- There exists a pure memoryless strategy keeping every distribution supported on `M.safeSet T`
inside `M.safeSet T` forever. -/
theorem MDP.exists_memoryless_safe [Finite Q] [Nonempty Q] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    ∃ act : Q → A, ∀ q ∈ M.safeSet T, (M.delta q (act q)).support ⊆ M.safeSet T := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hex : ∀ q ∈ M.safeSet T, ∃ a : A, (M.delta q a).support ⊆ M.safeSet T := fun q hq => by
    rw [M.safeSet_eq_inter_pre] at hq
    exact M.mem_pre_iff.mp hq.2
  refine ⟨fun q => if hq : q ∈ M.safeSet T then Classical.choose (hex q hq) else a₀, ?_⟩
  intro q hq
  simpa [hq] using Classical.choose_spec (hex q hq)

private theorem escape_safeIter_sum [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    ∀ (k : ℕ) (q : Q), q ∉ M.safeIter T k → ∀ σ : Strategy Q A,
      M.minPosProb ^ k ≤ ∑ j ∈ Finset.range (k + 1), probMass (M.dist (PMF.pure q) σ j) Tᶜ := by
  intro k
  induction k with
  | zero =>
    intro q hq σ
    simp only [pow_zero, zero_add, Finset.range_one, Finset.sum_singleton, MDP.dist_zero]
    rw [probMass_pure_of_mem (show q ∈ Tᶜ from hq)]
  | succ k ih =>
    intro q hq σ
    by_cases hqT : q ∈ T
    · have hnotpre : q ∉ M.pre (M.safeIter T k) := fun hp => hq ⟨hqT, hp⟩
      rw [M.mem_pre_iff] at hnotpre
      push Not at hnotpre
      have hdrop : ∑ j ∈ Finset.range (k + 1), probMass (M.dist (PMF.pure q) σ (j + 1)) Tᶜ ≤
          ∑ j ∈ Finset.range (k + 2), probMass (M.dist (PMF.pure q) σ j) Tᶜ := by
        conv_rhs => rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ']
        linarith [probMass_nonneg (M.dist (PMF.pure q) σ 0) Tᶜ]
      refine le_trans ?_ hdrop
      have hexp : ∑ j ∈ Finset.range (k + 1), probMass (M.dist (PMF.pure q) σ (j + 1)) Tᶜ =
          ∑ a : A, (σ (.start q) a).toReal *
            ∑ q' : Q, (M.delta q a q').toReal *
              ∑ j ∈ Finset.range (k + 1),
                probMass (M.dist (PMF.pure q') (σ.shift (.step (.start q) a q')) j) Tᶜ := by
        have hstep : ∀ j, probMass (M.dist (PMF.pure q) σ (j + 1)) Tᶜ =
            ∑ a : A, (σ (.start q) a).toReal *
              ∑ q' : Q, (M.delta q a q').toReal *
                probMass (M.dist (PMF.pure q') (σ.shift (.step (.start q) a q')) j) Tᶜ := by
          intro j
          rw [dist_pure_succ, probMass_bind]
          exact Finset.sum_congr rfl fun a _ => by rw [probMass_bind]
        simp_rw [hstep, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
      rw [hexp]
      have ha_bound : ∀ a : A, M.minPosProb ^ (k + 1) ≤
          ∑ q' : Q, (M.delta q a q').toReal *
            ∑ j ∈ Finset.range (k + 1),
              probMass (M.dist (PMF.pure q') (σ.shift (.step (.start q) a q')) j) Tᶜ := by
        intro a
        obtain ⟨q', hq'supp, hq'not⟩ := Set.not_subset.mp (hnotpre a)
        have hδ : M.minPosProb ≤ (M.delta q a q').toReal := M.minPosProb_le_of_mem_support hq'supp
        have hih := ih q' hq'not (σ.shift (.step (.start q) a q'))
        calc M.minPosProb ^ (k + 1)
            = M.minPosProb * M.minPosProb ^ k := by rw [pow_succ']
          _ ≤ (M.delta q a q').toReal *
                ∑ j ∈ Finset.range (k + 1),
                  probMass (M.dist (PMF.pure q') (σ.shift (.step (.start q) a q')) j) Tᶜ :=
              mul_le_mul hδ hih (pow_nonneg (le_of_lt M.minPosProb_pos) k) ENNReal.toReal_nonneg
          _ ≤ ∑ q'' : Q, (M.delta q a q'').toReal *
                ∑ j ∈ Finset.range (k + 1),
                  probMass (M.dist (PMF.pure q'') (σ.shift (.step (.start q) a q'')) j) Tᶜ :=
              Finset.single_le_sum
                (f := fun q'' => (M.delta q a q'').toReal *
                  ∑ j ∈ Finset.range (k + 1),
                    probMass (M.dist (PMF.pure q'') (σ.shift (.step (.start q) a q'')) j) Tᶜ)
                (fun q'' _ => mul_nonneg ENNReal.toReal_nonneg
                  (Finset.sum_nonneg fun j _ => probMass_nonneg _ _))
                (Finset.mem_univ q')
      calc M.minPosProb ^ (k + 1)
          = (∑ a : A, (σ (.start q) a).toReal) * M.minPosProb ^ (k + 1) := by
            have h1 : ∑ a : A, (σ (.start q) a).toReal = 1 := by
              have := probMass_univ (σ (.start q))
              rw [probMass_eq_sum] at this
              simpa using this
            rw [h1, one_mul]
        _ = ∑ a : A, (σ (.start q) a).toReal * M.minPosProb ^ (k + 1) := Finset.sum_mul _ _ _
        _ ≤ ∑ a : A, (σ (.start q) a).toReal *
              ∑ q' : Q, (M.delta q a q').toReal *
                ∑ j ∈ Finset.range (k + 1),
                  probMass (M.dist (PMF.pure q') (σ.shift (.step (.start q) a q')) j) Tᶜ :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (ha_bound a) ENNReal.toReal_nonneg
    · have h0 : probMass (M.dist (PMF.pure q) σ 0) Tᶜ = 1 := by
        rw [MDP.dist_zero, probMass_pure_of_mem (show q ∈ Tᶜ from hqT)]
      have hge0 : probMass (M.dist (PMF.pure q) σ 0) Tᶜ ≤
          ∑ j ∈ Finset.range (k + 2), probMass (M.dist (PMF.pure q) σ j) Tᶜ :=
        Finset.single_le_sum (f := fun j => probMass (M.dist (PMF.pure q) σ j) Tᶜ)
          (fun j _ => probMass_nonneg _ _) (Finset.mem_range.mpr (Nat.succ_pos _))
      have hp1 : M.minPosProb ^ (k + 1) ≤ 1 :=
        pow_le_one₀ (le_of_lt M.minPosProb_pos) M.minPosProb_le_one
      linarith

/-- Quantitative escape bound (non-strict) from outside `M.safeSet T`. -/
theorem escape_safeSet_exists_le [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) {q : Q} (hq : q ∉ M.safeSet T) (σ : Strategy Q A) :
    ∃ j < Fintype.card Q,
      M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ) ≤
        probMass (M.dist (PMF.pure q) σ j) Tᶜ := by
  have hn_pos : 0 < Fintype.card Q := Fintype.card_pos
  have hnR_pos : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast hn_pos
  rw [M.safeSet_eq_safeIter_pred] at hq
  have hsum := escape_safeIter_sum M T (Fintype.card Q - 1) q hq σ
  rw [Nat.sub_add_cancel hn_pos] at hsum
  by_contra hall
  push Not at hall
  have hlt : ∑ j ∈ Finset.range (Fintype.card Q), probMass (M.dist (PMF.pure q) σ j) Tᶜ <
      ∑ _j ∈ Finset.range (Fintype.card Q),
        M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn_pos))
      fun j hj => hall j (Finset.mem_range.mp hj)
  have hconst : ∑ _j ∈ Finset.range (Fintype.card Q),
      M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ) =
      M.minPosProb ^ (Fintype.card Q - 1) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ne_of_gt hnR_pos]
  linarith

/-- Quantitative strict escape bound from outside `M.safeSet T` for `|Q| ≥ 2`. -/
theorem escape_safeSet_exists_lt [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) (hn2 : 2 ≤ Fintype.card Q) {q : Q} (hq : q ∉ M.safeSet T)
    (σ : Strategy Q A) :
    ∃ j < Fintype.card Q,
      M.minPosProb ^ Fintype.card Q / (Fintype.card Q : ℝ) <
        probMass (M.dist (PMF.pure q) σ j) Tᶜ := by
  set n := Fintype.card Q
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn1R_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hα_pos : 0 < M.minPosProb := M.minPosProb_pos
  have hα_le1 : M.minPosProb ≤ 1 := M.minPosProb_le_one
  by_cases hqT : q ∈ T
  · rw [M.safeSet_eq_safeIter_pred] at hq
    have hsum := escape_safeIter_sum M T (n - 1) q hq σ
    rw [Nat.sub_add_cancel hn_pos] at hsum
    have h0 : probMass (M.dist (PMF.pure q) σ 0) Tᶜ = 0 := by
      rw [MDP.dist_zero, probMass_pure_of_notMem (by simpa using hqT)]
    have hsum' : M.minPosProb ^ (n - 1) ≤
        ∑ j ∈ Finset.Ico 1 n, probMass (M.dist (PMF.pure q) σ j) Tᶜ := by
      have hsplit : ∑ j ∈ Finset.range n, probMass (M.dist (PMF.pure q) σ j) Tᶜ =
          probMass (M.dist (PMF.pure q) σ 0) Tᶜ +
            ∑ j ∈ Finset.Ico 1 n, probMass (M.dist (PMF.pure q) σ j) Tᶜ := by
        have h1 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [h1, Finset.sum_insert (by simp)]
      linarith
    have hstrict : M.minPosProb ^ n / (n : ℝ) < M.minPosProb ^ (n - 1) / ((n - 1 : ℕ) : ℝ) := by
      have hpow : M.minPosProb ^ n ≤ M.minPosProb ^ (n - 1) :=
        pow_le_pow_of_le_one (le_of_lt hα_pos) hα_le1 (Nat.sub_le n 1)
      have hlt_n : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
      have h1 : M.minPosProb ^ n / (n : ℝ) < M.minPosProb ^ n / ((n - 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_left (pow_pos hα_pos n) hn1R_pos hlt_n
      have h2 : M.minPosProb ^ n / ((n - 1 : ℕ) : ℝ) ≤
          M.minPosProb ^ (n - 1) / ((n - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hpow (le_of_lt hn1R_pos)
      exact lt_of_lt_of_le h1 h2
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ j ∈ Finset.Ico 1 n, probMass (M.dist (PMF.pure q) σ j) Tᶜ <
        ∑ _j ∈ Finset.Ico 1 n, M.minPosProb ^ (n - 1) / ((n - 1 : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr (by omega)) fun j hj =>
        lt_of_le_of_lt (hall j (Finset.mem_Ico.mp hj).2) hstrict
    have hconst : ∑ _j ∈ Finset.Ico 1 n, M.minPosProb ^ (n - 1) / ((n - 1 : ℕ) : ℝ) =
        M.minPosProb ^ (n - 1) := by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      field_simp [ne_of_gt hn1R_pos]
    linarith
  · refine ⟨0, hn_pos, ?_⟩
    rw [MDP.dist_zero, probMass_pure_of_mem (show q ∈ Tᶜ from hqT)]
    have hp1 : M.minPosProb ^ n ≤ 1 := pow_le_one₀ (le_of_lt hα_pos) hα_le1
    have hnR_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    rw [div_lt_iff₀ hnR_pos]
    linarith

end SafetyRegion

section AlwaysSync

variable {Q A : Type*}

/-- `[DMS19, Lemma 2]`: Sure always synchronizing characterization via `M.safeSet T`. -/
theorem MDP.mem_winRegion_always_sure_iff [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .always .sure T ↔ d₀.support ⊆ M.safeSet T := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  constructor
  · intro hwin q hqsupp
    rw [M.mem_winRegion_sure_iff] at hwin
    rcases hwin with ⟨σ, hσ⟩
    rw [isSyncSeq_always_iff] at hσ
    by_contra hnot
    obtain ⟨j, _, hj⟩ := escape_safeSet_exists_le M T hnot σ
    have hge := probMass_dist_ge_single M d₀ σ j Tᶜ q
    have hpos : 0 < (d₀ q).toReal * (M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ)) :=
      mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff d₀ q).mp hqsupp) (pmf_apply_ne_top d₀ q))
        (div_pos (pow_pos M.minPosProb_pos _) (by exact_mod_cast Fintype.card_pos (α := Q)))
    have hsync := isPSynchronized_iff.mp (hσ j)
    have hcompl := probMass_add_compl (M.dist d₀ σ j) T
    have hle : (d₀ q).toReal * (M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ)) ≤
        probMass (M.dist d₀ σ j) Tᶜ :=
      (mul_le_mul_of_nonneg_left hj ENNReal.toReal_nonneg).trans hge
    linarith
  · intro hsub
    obtain ⟨act, hact⟩ := M.exists_memoryless_safe T
    let σ : Strategy Q A := Strategy.ofMemoryless fun q => PMF.pure (act q)
    have hstay : ∀ i, (M.dist d₀ σ i).support ⊆ M.safeSet T := by
      intro i
      induction i with
      | zero => simpa using hsub
      | succ i ih =>
        intro q' hq'
        rw [dist_ofMemoryless_succ, PMF.mem_support_bind_iff] at hq'
        rcases hq' with ⟨q, hq, hq'⟩
        rw [PMF.mem_support_bind_iff] at hq'
        rcases hq' with ⟨a, ha, hq'⟩
        rw [PMF.mem_support_pure_iff] at ha
        subst ha
        exact hact q (ih hq) hq'
    rw [M.mem_winRegion_sure_iff]
    refine ⟨σ, isSyncSeq_always_iff.mpr fun i => isPSynchronized_iff.mpr ?_⟩
    rw [(probMass_eq_one_iff _ _).mpr ((hstay i).trans (M.safeSet_subset T))]

/-- `[DMS19, Lemma 2]`: Sure always synchronizing coincides with sure winning for safety `□ T`. -/
theorem MDP.isSureWinningEvent_alwaysEvent_iff [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    M.IsSureWinningEvent d₀ (alwaysEvent T) ↔ d₀.support ⊆ M.safeSet T := by
  rw [M.isSureWinningEvent_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    apply (M.mem_winRegion_always_sure_iff d₀ T).mp
    rw [M.mem_winRegion_sure_iff]
    refine ⟨σ, isSyncSeq_always_iff.mpr fun i => isPSynchronized_iff.mpr ?_⟩
    refine le_of_eq ((probMass_eq_one_iff _ _).mpr ?_).symm
    intro q hq
    obtain ⟨ρ, hρsupp, rfl⟩ := by
      rw [MDP.dist_eq_map_last, PMF.mem_support_map_iff] at hq
      exact hq
    obtain ⟨π, hπcomp, hπpref⟩ := exists_compatiblePath_extending_support M d₀ σ ρ hρsupp
    have hlen := M.len_eq_of_mem_support_historyDist d₀ σ hρsupp
    have hmem := hσ π hπcomp
    rw [mem_alwaysEvent_iff] at hmem
    have hlast : (π i).1 = ρ.last := by
      rw [← hlen]
      have : (History.ofPath π ρ.len).last = (π ρ.len).1 := by
        induction ρ.len with
        | zero => rfl
        | succ k _ => rfl
      rw [← this, hπpref]
    rw [← hlast]
    exact hmem i
  · intro hsub
    obtain ⟨act, hact⟩ := M.exists_memoryless_safe T
    let σ : Strategy Q A := Strategy.ofMemoryless fun q => PMF.pure (act q)
    refine ⟨σ, fun π hπ => mem_alwaysEvent_iff.mpr fun i => ?_⟩
    rw [isCompatiblePath_iff_support] at hπ
    have hsafe : ∀ k, (π k).1 ∈ M.safeSet T := by
      intro k
      induction k with
      | zero => exact hsub hπ.1
      | succ k ih =>
        have hstep := hπ.2 k
        have ha : (π k).2 = act (π k).1 := by
          have := hstep.1
          simp only [σ, Strategy.ofMemoryless_apply, PMF.mem_support_pure_iff] at this
          have hlast : (History.ofPath π k).last = (π k).1 := by
            cases k <;> rfl
          rwa [hlast] at this
        rw [ha] at hstep
        exact hact (π k).1 ih hstep.2
    exact M.safeSet_subset T (hsafe i)

/-- **Theorem 3 (`theo:epsilon-always-strongly`), bullet 1 (non-strict `≤`, all `n ≥ 1`)**:
If `d₀ ∉ ⟨⟨1⟩⟩_sure^always(T)`, then for every strategy `σ`, there exists `i < n` (in particular
`i ≤ n`) such that `M_i^σ(T) ≤ 1 - ε_a` where `ε_a = α₀ · α^n / n`. -/
theorem MDP.not_sure_always_bound_le [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (hnot : d₀ ∉ M.winRegion .always .sure T)
    (σ : Strategy Q A) :
    let n := Fintype.card Q
    let εa := minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ)
    ∃ i < n, probMass (M.dist d₀ σ i) T ≤ 1 - εa := by
  rw [M.mem_winRegion_always_sure_iff, Set.not_subset] at hnot
  rcases hnot with ⟨q, hqsupp, hqnot⟩
  obtain ⟨j, hjlt, hj⟩ := escape_safeSet_exists_le M T hqnot σ
  refine ⟨j, hjlt, ?_⟩
  have hα₀ : minPosDistProb d₀ ≤ (d₀ q).toReal := minPosDistProb_le_of_mem_support d₀ hqsupp
  have hpow : M.minPosProb ^ Fintype.card Q ≤ M.minPosProb ^ (Fintype.card Q - 1) :=
    pow_le_pow_of_le_one (le_of_lt M.minPosProb_pos) M.minPosProb_le_one (Nat.sub_le _ 1)
  have hn_pos : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos (α := Q)
  have hge := probMass_dist_ge_single M d₀ σ j Tᶜ q
  have hle : minPosDistProb d₀ * M.minPosProb ^ Fintype.card Q / (Fintype.card Q : ℝ) ≤
      probMass (M.dist d₀ σ j) Tᶜ := by
    calc minPosDistProb d₀ * M.minPosProb ^ Fintype.card Q / (Fintype.card Q : ℝ)
        = minPosDistProb d₀ * (M.minPosProb ^ Fintype.card Q / (Fintype.card Q : ℝ)) := by ring
      _ ≤ (d₀ q).toReal * (M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ)) :=
          mul_le_mul hα₀ (div_le_div_of_nonneg_right hpow (le_of_lt hn_pos))
            (div_nonneg (pow_nonneg (le_of_lt M.minPosProb_pos) _) (le_of_lt hn_pos))
            ENNReal.toReal_nonneg
      _ ≤ (d₀ q).toReal * probMass (M.dist (PMF.pure q) σ j) Tᶜ :=
          mul_le_mul_of_nonneg_left hj ENNReal.toReal_nonneg
      _ ≤ probMass (M.dist d₀ σ j) Tᶜ := hge
  linarith [probMass_add_compl (M.dist d₀ σ j) T]

/-- **Theorem 3 (`theo:epsilon-always-strongly`), bullet 1 (strict `<`, all `n ≥ 2`)**:
If `|Q| ≥ 2` and `d₀ ∉ ⟨⟨1⟩⟩_sure^always(T)`, then for every strategy `σ`, there exists `i < n`
such that `M_i^σ` is not `(1 - ε_a)`-synchronized in `T`, i.e. `M_i^σ(T) < 1 - ε_a`. -/
theorem MDP.not_sure_always_bound_lt [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (hn2 : 2 ≤ Fintype.card Q)
    (hnot : d₀ ∉ M.winRegion .always .sure T) (σ : Strategy Q A) :
    let n := Fintype.card Q
    let εa := minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ)
    ∃ i < n, ¬ IsPSynchronized (1 - εa) T (M.dist d₀ σ i) := by
  rw [M.mem_winRegion_always_sure_iff, Set.not_subset] at hnot
  rcases hnot with ⟨q, hqsupp, hqnot⟩
  obtain ⟨j, hjlt, hj⟩ := escape_safeSet_exists_lt M T hn2 hqnot σ
  refine ⟨j, hjlt, ?_⟩
  rw [isPSynchronized_iff, not_le]
  have hα₀ : minPosDistProb d₀ ≤ (d₀ q).toReal := minPosDistProb_le_of_mem_support d₀ hqsupp
  have hdq_pos : 0 < (d₀ q).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff d₀ q).mp hqsupp) (pmf_apply_ne_top d₀ q)
  have hn_pos : (0 : ℝ) < (Fintype.card Q : ℝ) := by exact_mod_cast Fintype.card_pos (α := Q)
  have hge := probMass_dist_ge_single M d₀ σ j Tᶜ q
  have hlt : minPosDistProb d₀ * M.minPosProb ^ Fintype.card Q / (Fintype.card Q : ℝ) <
      probMass (M.dist d₀ σ j) Tᶜ := by
    calc minPosDistProb d₀ * M.minPosProb ^ Fintype.card Q / (Fintype.card Q : ℝ)
        = minPosDistProb d₀ * (M.minPosProb ^ Fintype.card Q / (Fintype.card Q : ℝ)) := by ring
      _ ≤ (d₀ q).toReal * (M.minPosProb ^ Fintype.card Q / (Fintype.card Q : ℝ)) :=
          mul_le_mul_of_nonneg_right hα₀
            (div_nonneg (pow_nonneg (le_of_lt M.minPosProb_pos) _) (le_of_lt hn_pos))
      _ < (d₀ q).toReal * probMass (M.dist (PMF.pure q) σ j) Tᶜ :=
          mul_lt_mul_of_pos_left hj hdq_pos
      _ ≤ probMass (M.dist d₀ σ j) Tᶜ := hge
  linarith [probMass_add_compl (M.dist d₀ σ j) T]

/-- `[DMS19, Lemma 2]`: Limit-sure and sure always synchronizing winning regions coincide. -/
theorem MDP.winRegion_always_sure_eq_limit [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    M.winRegion .always .sure T = M.winRegion .always .limit T := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  refine Set.Subset.antisymm (M.winRegion_sure_subset_limit .always T) fun d₀ hd₀ => ?_
  by_contra hnot
  let n := Fintype.card Q
  let εa := minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ)
  have hεa_pos : 0 < εa := div_pos
    (mul_pos (minPosDistProb_pos d₀) (pow_pos M.minPosProb_pos n))
    (by exact_mod_cast Fintype.card_pos (α := Q))
  rw [M.mem_winRegion_limit_iff] at hd₀
  obtain ⟨σ, hσ⟩ := hd₀ (εa / 2) (by linarith)
  rw [isSyncSeq_always_iff] at hσ
  obtain ⟨i, _, hi⟩ := M.not_sure_always_bound_le d₀ T hnot σ
  have hsync := isPSynchronized_iff.mp (hσ i)
  linarith

/-- `[DMS19, Lemma 2]`: Almost-sure and sure always synchronizing winning regions coincide. -/
theorem MDP.winRegion_always_sure_eq_almost [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    M.winRegion .always .sure T = M.winRegion .always .almost T :=
  Set.Subset.antisymm (M.winRegion_sure_subset_almost .always T)
    ((M.winRegion_almost_subset_limit .always T).trans
      (M.winRegion_always_sure_eq_limit T).symm.subset)

end AlwaysSync

end Papers.arxiv_2204_12814
