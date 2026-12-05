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

public import Papers.arxiv_2204_12814.EventuallySync

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Almost-Sure Weakly Synchronizing Helpers and Sure-Loop Construction

This module provides shared history-distribution, modular-counter, and suffix-coupling helpers for
the almost-sure weakly synchronizing strategy construction of `[DMS19, Lemma 23 & Theorem 7]`, and
handles the sure-loop subcase where `T' ⊆ Pre^{r₁}(T')` for some `r₁ ≥ 1`.

## Main results

* `probMass_suffix_stay_reach_le`: couples a strategy suffix that plays a memoryless reachability
  action until hitting `R × {0}` to `M.trackCounter r` for uniform geometric decay.
* `probMass_bind_decay_bound`: decomposes probability mass after `m₁ + d` steps via `historyDist`.
* `winAlmost_weakly_of_sure_loop`: constructs an almost-sure weakly synchronizing strategy when
  `d₀ ∈ ⟨⟨1⟩⟩_limit^event(T')` and `T' ⊆ Pre^{r₁}(T')` with `r₁ ≥ 1`.
-/

open Filter
open scoped ENNReal

public section

namespace Papers.arxiv_2204_12814

section Helpers

variable {Q A : Type*}

/-- Cyclic decrement of a modulo-`r` tracking counter. -/
def decFin (r : ℕ) [NeZero r] (j : Fin r) : Fin r :=
  ⟨(j.1 + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩

/-- Explicit component form of `decFin`. -/
theorem decFin_eq_mk (r : ℕ) [NeZero r] (j : Fin r) :
    decFin r j = ⟨(j.1 + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
  rfl

/-- Decrementing counter value `0` wraps around to `r - 1`. -/
theorem decFin_val_zero (r : ℕ) [NeZero r] (j : Fin r) (hj : j.1 = 0) :
    (decFin r j).1 = r - 1 := by
  have hr : 0 < r := NeZero.pos r
  simp only [decFin, hj, zero_add]
  exact Nat.mod_eq_of_lt (Nat.sub_lt hr zero_lt_one)

/-- Decrementing a positive counter value subtracts `1`. -/
theorem decFin_val_pos (r : ℕ) [NeZero r] (j : Fin r) (hj : 0 < j.1) :
    (decFin r j).1 = j.1 - 1 := by
  simp only [decFin]
  have heq : j.1 + r - 1 = (j.1 - 1) + r := by omega
  rw [heq, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Stepping time forward by `1` while decrementing `j` preserves `(s + j) % r`. -/
theorem decFin_add_mod (r : ℕ) [NeZero r] (s : ℕ) (j : Fin r) :
    (s + 1 + (decFin r j).1) % r = (s + j.1) % r := by
  by_cases hj : j.1 = 0
  · rw [decFin_val_zero r j hj, hj, add_zero]
    have hr : 1 ≤ r := NeZero.pos r
    have heq : s + 1 + (r - 1) = s + r := by omega
    rw [heq, Nat.add_mod_right]
  · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj
    rw [decFin_val_pos r j hjpos]
    have heq : s + 1 + (j.1 - 1) = s + j.1 := by omega
    rw [heq]

/-- `counterAfter` at `k + 1` equals `decFin` of `counterAfter` at `k`. -/
theorem counterAfter_succ_eq_decFin (r : ℕ) [NeZero r] (t : Fin r) (k : ℕ) :
    counterAfter r t (k + 1) = decFin r (counterAfter r t k) := by
  apply Fin.ext
  rw [counterAfter_succ]
  rfl

/-- If `(s + c) % r = a % r` and `s % r = a % r` for `c : Fin r`, then `c = 0`. -/
theorem fin_val_eq_zero_of_add_mod_eq {r : ℕ} [NeZero r] {s a : ℕ} {c : Fin r}
    (h1 : (s + c.1) % r = a % r) (h2 : s % r = a % r) : c.1 = 0 := by
  have hlt : c.1 < r := c.2
  have ha : a % r < r := Nat.mod_lt a (NeZero.pos r)
  rw [Nat.add_mod, h2, Nat.mod_eq_of_lt hlt] at h1
  by_contra hne
  have hpos : 0 < c.1 := Nat.pos_of_ne_zero hne
  by_cases hsum : a % r + c.1 < r
  · rw [Nat.mod_eq_of_lt hsum] at h1; omega
  · have hsub : (a % r + c.1) % r = a % r + c.1 - r := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h1; omega

/-- Cancellation of an additive shift modulo `r`. -/
theorem mod_eq_of_add_mod_eq {r a b c : ℕ} (hr : 0 < r) (h : (a + c) % r = (b + c) % r) :
    a % r = b % r := by
  have ha : a % r < r := Nat.mod_lt a hr
  have hb : b % r < r := Nat.mod_lt b hr
  have hc : c % r < r := Nat.mod_lt c hr
  rw [Nat.add_mod a c, Nat.add_mod b c] at h
  by_cases h1 : a % r + c % r < r <;> by_cases h2 : b % r + c % r < r
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · have hsub : (b % r + c % r) % r = b % r + c % r - r := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1, hsub] at h; omega
  · have hsub : (a % r + c % r) % r = a % r + c % r - r := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub, Nat.mod_eq_of_lt h2] at h; omega
  · have hsub1 : (a % r + c % r) % r = a % r + c % r - r := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hsub2 : (b % r + c % r) % r = b % r + c % r - r := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub1, hsub2] at h; omega

/-- Stepping `s` by `1` decreases the modular distance `(a + P - s % P) % P` by `1` when
`s % P ≠ a`. -/
theorem modDist_succ {P a s : ℕ} (hP : 0 < P) (ha : a < P) (hne : s % P ≠ a) :
    (a + P - (s + 1) % P) % P + 1 = (a + P - s % P) % P := by
  have hs : s % P < P := Nat.mod_lt s hP
  have h1 : (s + 1) % P = if s % P + 1 = P then 0 else s % P + 1 := by
    rw [Nat.add_mod s 1]
    split_ifs with heq
    · by_cases hP1 : P = 1
      · omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 < P), heq, Nat.mod_self]
    · have hP1 : 1 < P := by omega
      rw [Nat.mod_eq_of_lt hP1, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  split_ifs with heq
  · have hval1 : (a + P - 0) % P = a := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have hval2 : (a + P - s % P) % P = a + 1 := by
      have : a + P - s % P = a + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hval1, hval2]
  · by_cases hlt : s % P < a
    · have hval1 : (a + P - (s % P + 1)) % P = a - (s % P + 1) := by
        have : a + P - (s % P + 1) = (a - (s % P + 1)) + P := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hval2 : (a + P - s % P) % P = a - s % P := by
        have : a + P - s % P = (a - s % P) + P := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hval1, hval2]; omega
    · have hgt : a < s % P := by omega
      have hval1 : (a + P - (s % P + 1)) % P = a + P - (s % P + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have hval2 : (a + P - s % P) % P = a + P - s % P :=
        Nat.mod_eq_of_lt (by omega)
      rw [hval1, hval2]; omega

/-- Lifting histories into `M.trackCounter r` from a fixed initial counter is injective. -/
theorem liftTrack_injective (r : ℕ) [NeZero r] (t : Fin r) :
    Function.Injective (History.liftTrack (Q := Q) (A := A) r t) := by
  intro ρ₁ ρ₂ h
  induction ρ₁ generalizing ρ₂ with
  | start q₁ =>
    cases ρ₂ with
    | start q₂ =>
      simp only [History.liftTrack_start, History.start.injEq, Prod.mk.injEq] at h
      rw [h.1]
    | step _ _ _ => simp [History.liftTrack_start, History.liftTrack_step] at h
  | step ρ₁ a₁ q₁ ih =>
    cases ρ₂ with
    | start _ => simp [History.liftTrack_start, History.liftTrack_step] at h
    | step ρ₂ a₂ q₂ =>
      simp only [History.liftTrack_step, History.step.injEq, Prod.mk.injEq] at h
      rw [ih h.1, h.2.1, h.2.2.1]

/-- Deterministic cyclic action table preserving the `r`-periodic family `Pre^j(R)`. -/
theorem exists_pre_cycle_action [Nonempty A] (M : MDP Q A) {R : Set Q} {r : ℕ} [NeZero r]
    (hR : (M.pre^[r]) R = R) :
    ∃ act : Fin r → Q → A, ∀ (j : Fin r) (q : Q), q ∈ (M.pre^[j.1]) R →
      (M.delta q (act j q)).support ⊆ (M.pre^[(decFin r j).1]) R := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hex : ∀ (j : Fin r) (q : Q), q ∈ (M.pre^[j.1]) R →
      ∃ a : A, (M.delta q a).support ⊆ (M.pre^[(decFin r j).1]) R := by
    intro j q hq
    by_cases hj : j.1 = 0
    · rw [decFin_val_zero r j hj]
      have hqR : q ∈ R := by simpa [hj] using hq
      have hqPre : q ∈ (M.pre^[r]) R := hR.symm ▸ hqR
      have hr : r = (r - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos r)).symm
      rw [hr, Function.iterate_succ_apply'] at hqPre
      exact M.mem_pre_iff.mp hqPre
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj
      rw [decFin_val_pos r j hjpos]
      have hj_eq : j.1 = (j.1 - 1) + 1 := (Nat.sub_add_cancel hjpos).symm
      rw [hj_eq, Function.iterate_succ_apply'] at hq
      exact M.mem_pre_iff.mp hq
  refine ⟨fun j q => if hq : q ∈ (M.pre^[j.1]) R then Classical.choose (hex j q hq) else a₀, ?_⟩
  intro j q hq
  simpa [hq] using Classical.choose_spec (hex j q hq)

/-- Deterministic countdown action table stepping from `Pre^{j+1}(U)` into `Pre^j(U)`. -/
theorem exists_pre_countdown_action [Nonempty A] (M : MDP Q A) (U : Set Q) :
    ∃ act : ℕ → Q → A, ∀ (j : ℕ) (q : Q), q ∈ (M.pre^[j + 1]) U →
      (M.delta q (act j q)).support ⊆ (M.pre^[j]) U := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨fun j q =>
    if hq : q ∈ M.pre ((M.pre^[j]) U) then Classical.choose (M.mem_pre_iff.mp hq) else a₀, ?_⟩
  intro j q hq
  rw [Function.iterate_succ_apply'] at hq
  simpa [hq] using Classical.choose_spec (M.mem_pre_iff.mp hq)

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext b
  simp only [PMF.map_apply, PMF.pure_apply]
  rw [tsum_eq_single a]
  · simp
  · intro x hx; simp [hx]

/-- The last state of `ρ₁.append ρ₂` equals `ρ₂.last` when `ρ₁.last = ρ₂.first`. -/
theorem history_last_append_of_eq {ρ₁ ρ₂ : History Q A} (h : ρ₁.last = ρ₂.first) :
    (ρ₁.append ρ₂).last = ρ₂.last := by
  cases ρ₂ with
  | start q => simpa [History.append_start, History.first_start] using h
  | step _ _ _ => rfl

/-- The length of `ρ₁.append ρ₂` equals `ρ₁.len + ρ₂.len`. -/
theorem history_len_append (ρ₁ ρ₂ : History Q A) :
    (ρ₁.append ρ₂).len = ρ₁.len + ρ₂.len := by
  induction ρ₂ with
  | start _ => simp [History.append_start, History.len_start]
  | step ρ₂ a q ih => simp [History.append_step, History.len_step, ih, Nat.add_assoc]

/-- Every history supported under `M.historyDist (PMF.pure q) σ m` begins at `q`. -/
theorem historyDist_pure_first (M : MDP Q A) (q : Q) (σ : Strategy Q A) (m : ℕ) :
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

/-- Chapman–Kolmogorov decomposition of `historyDist` at step `m₁ + m₂`. -/
theorem historyDist_add (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (m₁ m₂ : ℕ) :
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

/-- Pointwise step formula for `historyDist`. -/
theorem historyDist_step_apply (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (m : ℕ) (ρ : History Q A) (a : A) (q : Q) :
    M.historyDist d₀ σ (m + 1) (.step ρ a q) =
      M.historyDist d₀ σ m ρ * (σ ρ a * M.delta ρ.last a q) := by
  simp only [MDP.historyDist_succ, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single ρ]
  · congr 1
    rw [tsum_eq_single a]
    · congr 1
      rw [tsum_eq_single q]
      · simp
      · intro x hx; simp [hx.symm]
    · intro a' ha'; simp [ha'.symm]
  · intro ρ' hρ'; simp [hρ'.symm]

/-- Pointwise zero-step formula for `historyDist` on `.start q`. -/
theorem historyDist_zero_start (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (q : Q) :
    M.historyDist d₀ σ 0 (.start q) = d₀ q := by
  simp only [MDP.historyDist_zero, PMF.map_apply]
  rw [tsum_eq_single q]
  · simp
  · intro x hx; simp [hx.symm]

/-- Positive-step `historyDist` assigns mass `0` to `.start q`. -/
theorem historyDist_succ_start (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A)
    (m : ℕ) (q : Q) :
    M.historyDist d₀ σ (m + 1) (.start q) = 0 := by
  simp [MDP.historyDist_succ, PMF.bind_apply, PMF.map_apply]

/-- Strategies agreeing on all histories of length `< L` induce the same `historyDist` up to `L`. -/
theorem historyDist_eq_of_strategy_eq_lt (M : MDP Q A) (d₀ : PMF Q)
    (σ₁ σ₂ : Strategy Q A) (L : ℕ) (h : ∀ ρ, ρ.len < L → σ₁ ρ = σ₂ ρ) :
    ∀ m ≤ L, M.historyDist d₀ σ₁ m = M.historyDist d₀ σ₂ m := by
  intro m hm
  induction m with
  | zero => simp only [MDP.historyDist_zero]
  | succ m ih =>
    have hprev := ih (Nat.le_of_succ_le hm)
    ext ρ
    cases ρ with
    | start q => rw [historyDist_succ_start, historyDist_succ_start]
    | step ρ₀ a q =>
      rw [historyDist_step_apply, historyDist_step_apply, hprev]
      by_cases hlen : ρ₀.len = m
      · rw [h ρ₀ (by omega)]
      · have h0 : M.historyDist d₀ σ₂ m ρ₀ = 0 := by
          by_contra hne
          have hmem : ρ₀ ∈ (M.historyDist d₀ σ₂ m).support := (PMF.mem_support_iff _ _).mpr hne
          exact hlen (M.len_eq_of_mem_support_historyDist d₀ σ₂ hmem)
        simp [h0]

/-- Support-restricted implication implies inequality of `probMass` on histories. -/
theorem probMass_le_of_history_implication
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (m : ℕ) (P₁ P₂ : History Q A → Prop)
    (himp : ∀ ρ ∈ (M.historyDist d₀ σ m).support, P₁ ρ → P₂ ρ) :
    probMass (M.historyDist d₀ σ m) {ρ | P₁ ρ} ≤ probMass (M.historyDist d₀ σ m) {ρ | P₂ ρ} := by
  rw [probMass_eq_toOuterMeasure, probMass_eq_toOuterMeasure]
  refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun ρ => ?_
  by_cases hsupp : ρ ∈ (M.historyDist d₀ σ m).support
  · by_cases h1 : P₁ ρ
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (himp ρ hsupp h1)]
    · rw [Set.indicator_of_notMem h1]
      exact zero_le
  · rw [PMF.mem_support_iff, not_not] at hsupp
    simp [Set.indicator, hsupp]

/-- If every supported `d`-step continuation of a `P₁`-history satisfies `P₂`, then
`probMass m P₁ ≤ probMass (m + d) P₂`. -/
theorem probMass_step_transfer
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (m₁ d : ℕ)
    (P₁ P₂ : History Q A → Prop)
    (htransfer : ∀ ρ₁ ∈ (M.historyDist d₀ σ m₁).support, P₁ ρ₁ →
      ∀ ρ₂ ∈ (M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) d).support,
        P₂ (ρ₁.append ρ₂)) :
    probMass (M.historyDist d₀ σ m₁) {ρ | P₁ ρ} ≤
      probMass (M.historyDist d₀ σ (m₁ + d)) {ρ | P₂ ρ} := by
  rw [historyDist_add, probMass_eq_toOuterMeasure, probMass_eq_toOuterMeasure]
  refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun ρ₁ => ?_
  by_cases hsupp : ρ₁ ∈ (M.historyDist d₀ σ m₁).support
  · by_cases hP₁ : P₁ ρ₁
    · rw [Set.indicator_of_mem hP₁]
      have h1 : ((M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) d).map
          (ρ₁.append ·)).toOuterMeasure {r | P₂ r} = 1 := by
        have hpm : probMass ((M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) d).map
            (ρ₁.append ·)) {r | P₂ r} = 1 := by
          rw [probMass_eq_one_iff]
          intro r hr
          rw [PMF.mem_support_map_iff] at hr
          rcases hr with ⟨ρ₂, hρ₂, rfl⟩
          exact htransfer ρ₁ hsupp hP₁ ρ₂ hρ₂
        rw [probMass_eq_toOuterMeasure] at hpm
        exact (ENNReal.toReal_eq_one_iff _).mp hpm
      rw [h1, mul_one]
    · rw [Set.indicator_of_notMem hP₁]
      exact zero_le
  · rw [PMF.mem_support_iff, not_not] at hsupp
    simp [Set.indicator, hsupp]

/-- Couples a strategy suffix starting from `ρ₁` that follows a memoryless almost-sure reachability
action `actR` while `ctr` remains `some` to `M.trackCounter r`, yielding uniform geometric decay. -/
theorem probMass_suffix_stay_reach_le [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (σ : Strategy Q A) {r : ℕ} [NeZero r] (R : Set Q)
    (actR : Q × Fin r → A) (ctr : History Q A → Option (Fin r))
    (ρ₁ : History Q A) (c₁ : Fin r)
    (hStep : ∀ ρ₀ a q' c, ctr (.step (ρ₁.append ρ₀) a q') = some c →
      ∃ c', c = decFin r c' ∧ ctr (ρ₁.append ρ₀) = some c' ∧
        σ (ρ₁.append ρ₀) = PMF.pure (actR ((ρ₁.append ρ₀).last, c')) ∧
        (q', c) ∉ R ×ˢ {⟨0, NeZero.pos r⟩})
    (hctr₁ : ctr ρ₁ = some c₁)
    (hAS₁ : (ρ₁.last, c₁) ∈ (M.trackCounter r).almostSureReachSet (R ×ˢ {⟨0, NeZero.pos r⟩}))
    (hnotR₁ : (ρ₁.last, c₁) ∉ R ×ˢ {⟨0, NeZero.pos r⟩})
    (hdecay : ∀ L, ∀ p ∈ (M.trackCounter r).almostSureReachSet (R ×ˢ {⟨0, NeZero.pos r⟩}),
      probMass ((M.trackCounter r).historyDist (PMF.pure p)
          (Strategy.ofMemoryless fun x => PMF.pure (actR x)) (L * (Fintype.card Q * r)))
        {ρ | ρ.allStatesIn (R ×ˢ {⟨0, NeZero.pos r⟩})ᶜ} ≤
        (1 - (M.trackCounter r).minPosProb ^ (Fintype.card Q * r)) ^ L)
    (L : ℕ) :
    probMass (M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) (L * (Fintype.card Q * r)))
        {ρ₂ | (ctr (ρ₁.append ρ₂)).isSome} ≤
      (1 - (M.trackCounter r).minPosProb ^ (Fintype.card Q * r)) ^ L := by
  let N := M.trackCounter r
  let z₀ : Fin r := ⟨0, NeZero.pos r⟩
  let τR : Strategy (Q × Fin r) A := Strategy.ofMemoryless fun x => PMF.pure (actR x)
  have hcouple : ∀ d (ρ₂ : History Q A), ρ₂.len = d → ρ₂.first = ρ₁.last →
      (ctr (ρ₁.append ρ₂)).isSome →
      M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) d ρ₂ =
        N.historyDist (PMF.pure (ρ₁.last, c₁)) τR d (ρ₂.liftTrack r c₁) ∧
        (ρ₂.liftTrack r c₁).allStatesIn (R ×ˢ {z₀})ᶜ ∧
        ctr (ρ₁.append ρ₂) = some (counterAfter r c₁ d) := by
    intro d
    induction d with
    | zero =>
      intro ρ₂ hlen hfirst _
      cases ρ₂ with
      | start q =>
        simp only [History.first_start] at hfirst
        subst hfirst
        refine ⟨?_, ?_, ?_⟩
        · rw [History.liftTrack_start]
          rw [historyDist_zero_start, historyDist_zero_start, PMF.pure_apply_self,
            PMF.pure_apply_self]
        · exact (History.allStatesIn_start _ _).mpr hnotR₁
        · simpa [History.append_start, counterAfter_zero] using hctr₁
      | step _ _ _ => simp [History.len_step] at hlen
    | succ d ih =>
      intro ρ₂ hlen hfirst hsome
      cases ρ₂ with
      | start _ => simp [History.len_start] at hlen
      | step ρ₀ a q' =>
        simp only [History.len_step, Nat.add_right_cancel_iff] at hlen
        simp only [History.first_step] at hfirst
        simp only [History.append_step] at hsome
        rw [Option.isSome_iff_exists] at hsome
        rcases hsome with ⟨c, hc⟩
        obtain ⟨c', hc_eq, hctr0, hσ_eq, hnotR⟩ := hStep ρ₀ a q' c hc
        obtain ⟨hdist0, hall0, hctr0_cnt⟩ := ih ρ₀ hlen hfirst (by simp [hctr0])
        have hc'_eq : c' = counterAfter r c₁ d := Option.some.inj (hctr0.symm.trans hctr0_cnt)
        have hc_cnt : c = counterAfter r c₁ (d + 1) := by
          rw [hc_eq, hc'_eq, counterAfter_succ_eq_decFin]
        have hlast_eq : (ρ₁.append ρ₀).last = ρ₀.last := history_last_append_of_eq hfirst.symm
        have hlast_lift : (ρ₀.liftTrack r c₁).last = (ρ₀.last, counterAfter r c₁ d) := by
          rw [History.last_liftTrack, hlen]
        have hN_delta : N.delta (ρ₀.last, counterAfter r c₁ d) a (q', counterAfter r c₁ (d + 1)) =
            M.delta ρ₀.last a q' := by
          rw [MDP.trackCounter_delta, PMF.map_apply, tsum_eq_single q']
          · have hpair : (q', counterAfter r c₁ (d + 1)) =
                (q', ⟨((counterAfter r c₁ d).1 + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩) := by
              rw [counterAfter_succ_eq_decFin]; rfl
            simp [hpair]
          · intro x hx; simp [hx.symm]
        have hlift_step : (History.step ρ₀ a q').liftTrack r c₁ =
            History.step (ρ₀.liftTrack r c₁) a (q', counterAfter r c₁ (d + 1)) := by
          rw [History.liftTrack_step, hlen]
        refine ⟨?_, ?_, ?_⟩
        · rw [hlift_step, historyDist_step_apply, historyDist_step_apply, hdist0,
            Strategy.shift_apply, hσ_eq, hlast_eq, hc'_eq, hlast_lift, hN_delta]
          simp [τR, Strategy.ofMemoryless_apply, hlen]
        · rw [hlift_step]
          refine (History.allStatesIn_step _ _ _ _).mpr ⟨hall0, ?_⟩
          simpa [z₀, hc_cnt] using hnotR
        · simpa [History.append_step, hc_cnt] using hc
  let D := L * (Fintype.card Q * r)
  have hle_N :
      probMass (M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) D)
          {ρ₂ | (ctr (ρ₁.append ρ₂)).isSome} ≤
        probMass (N.historyDist (PMF.pure (ρ₁.last, c₁)) τR D)
          {ρ' | ρ'.allStatesIn (R ×ˢ {z₀})ᶜ} := by
    rw [probMass_eq_toOuterMeasure, probMass_eq_toOuterMeasure]
    refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    calc ∑' ρ₂ : History Q A,
            {ρ₂ | (ctr (ρ₁.append ρ₂)).isSome}.indicator
              (M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) D) ρ₂
        ≤ ∑' ρ₂ : History Q A,
            {ρ' | ρ'.allStatesIn (R ×ˢ {z₀})ᶜ}.indicator
              (N.historyDist (PMF.pure (ρ₁.last, c₁)) τR D) (ρ₂.liftTrack r c₁) := by
          refine tsum_le_tsum fun ρ₂ => ?_
          by_cases hsupp : ρ₂ ∈ (M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) D).support
          · by_cases hsome : (ctr (ρ₁.append ρ₂)).isSome
            · have hlen := M.len_eq_of_mem_support_historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) hsupp
              have hfirst := historyDist_pure_first M ρ₁.last (σ.shift ρ₁) D ρ₂ hsupp
              obtain ⟨hdist, hall, _⟩ := hcouple D ρ₂ hlen hfirst hsome
              rw [Set.indicator_of_mem hsome, Set.indicator_of_mem hall, hdist]
            · rw [Set.indicator_of_notMem hsome]
              exact zero_le
          · rw [PMF.mem_support_iff, not_not] at hsupp
            simp [Set.indicator, hsupp]
      _ ≤ ∑' ρ' : History (Q × Fin r) A,
            {ρ' | ρ'.allStatesIn (R ×ˢ {z₀})ᶜ}.indicator
              (N.historyDist (PMF.pure (ρ₁.last, c₁)) τR D) ρ' :=
          tsum_comp_le_tsum_of_injective (liftTrack_injective r c₁) _
  exact hle_N.trans (hdecay L (ρ₁.last, c₁) hAS₁)

/-- Decomposes the mass of `Bad` at step `m₁ + d` into `¬ Good₁` at `m₁` plus a uniform bound `δ`
for `Good₁`-prefixes. -/
theorem probMass_bind_decay_bound [Finite Q] [Finite A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (m₁ d : ℕ)
    (Bad : History Q A → Prop) (Good₁ : History Q A → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgood_bound : ∀ ρ₁ ∈ (M.historyDist d₀ σ m₁).support, Good₁ ρ₁ →
      probMass (M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) d) {ρ₂ | Bad (ρ₁.append ρ₂)} ≤ δ) :
    probMass (M.historyDist d₀ σ (m₁ + d)) {ρ | Bad ρ} ≤
      probMass (M.historyDist d₀ σ m₁) {ρ₁ | ¬ Good₁ ρ₁} + δ := by
  classical
  have hfin := M.finite_support_historyDist d₀ σ m₁
  rw [historyDist_add, probMass_bind_of_finite_support _ hfin]
  have hsum1 : ∑ ρ₁ ∈ hfin.toFinset, (M.historyDist d₀ σ m₁ ρ₁).toReal = 1 := by
    have h := probMass_univ (M.historyDist d₀ σ m₁)
    rw [probMass_eq_toOuterMeasure, PMF.toOuterMeasure_apply, tsum_eq_sum (s := hfin.toFinset)] at h
    · rw [ENNReal.toReal_sum] at h
      · simpa using h
      · intro ρ _; simpa using pmf_apply_ne_top _ ρ
    · intro ρ hρ
      rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hρ
      simp [hρ]
  have hnotGood :
      probMass (M.historyDist d₀ σ m₁) {ρ₁ | ¬ Good₁ ρ₁} =
        ∑ ρ₁ ∈ hfin.toFinset, if Good₁ ρ₁ then 0 else (M.historyDist d₀ σ m₁ ρ₁).toReal := by
    rw [probMass_eq_toOuterMeasure, PMF.toOuterMeasure_apply, tsum_eq_sum (s := hfin.toFinset)]
    · rw [ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases hG : Good₁ ρ <;> simp [hG]
      · intro ρ _
        by_cases hG : Good₁ ρ
        · simp [hG]
        · simpa [hG] using pmf_apply_ne_top _ ρ
    · intro ρ hρ
      rw [Set.Finite.mem_toFinset, PMF.mem_support_iff, not_not] at hρ
      simp [Set.indicator, hρ]
  calc ∑ ρ₁ ∈ hfin.toFinset,
          (M.historyDist d₀ σ m₁ ρ₁).toReal *
            probMass ((M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) d).map (ρ₁.append ·))
              {ρ | Bad ρ}
      ≤ ∑ ρ₁ ∈ hfin.toFinset,
          ((if Good₁ ρ₁ then 0 else (M.historyDist d₀ σ m₁ ρ₁).toReal) +
            (M.historyDist d₀ σ m₁ ρ₁).toReal * δ) := by
        refine Finset.sum_le_sum fun ρ₁ hρ₁ => ?_
        rw [probMass_map]
        by_cases hG : Good₁ ρ₁
        · simp only [hG, ↓reduceIte, zero_add]
          exact mul_le_mul_of_nonneg_left
            (hgood_bound ρ₁ ((Set.Finite.mem_toFinset _).mp hρ₁) hG) ENNReal.toReal_nonneg
        · simp only [hG, ↓reduceIte]
          have hle1 : probMass (M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) d)
              ((fun x => ρ₁.append x) ⁻¹' {ρ | Bad ρ}) ≤ 1 := probMass_le_one _ _
          have hnn : 0 ≤ (M.historyDist d₀ σ m₁ ρ₁).toReal := ENNReal.toReal_nonneg
          nlinarith
    _ = (∑ ρ₁ ∈ hfin.toFinset, if Good₁ ρ₁ then 0 else (M.historyDist d₀ σ m₁ ρ₁).toReal) +
          (∑ ρ₁ ∈ hfin.toFinset, (M.historyDist d₀ σ m₁ ρ₁).toReal) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = probMass (M.historyDist d₀ σ m₁) {ρ₁ | ¬ Good₁ ρ₁} + δ := by
        rw [hnotGood, hsum1, one_mul]

/-- Any base `c ∈ [0, 1)` admits a power `c ^ L ≤ ε` for every `ε > 0`. -/
theorem exists_pow_le {c ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hε : 0 < ε) :
    ∃ L : ℕ, c ^ L ≤ ε := by
  have ht := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1) ε hε
  rcases ht with ⟨L, hL⟩
  refine ⟨L, ?_⟩
  have h := hL L le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hc0 L)] at h
  exact le_of_lt h

end Helpers

section SureLoopCase

variable {Q A : Type*}

private inductive SureLoopMode (r₀ : ℕ)
  | reach (c₀ : Fin r₀)
  | wait (c₀ : Fin r₀)
  | count (rem : ℕ)
  | cycle (rem : ℕ)

/-- Subcase 1 of the almost-sure weakly synchronizing construction: if `T' ⊆ T`,
`d₀ ∈ ⟨⟨1⟩⟩_limit^event(T')`, and `T' ⊆ Pre^{r₁}(T')` with `r₁ ≥ 1`, then
`d₀ ∈ ⟨⟨1⟩⟩_almost^weakly(T)`. -/
theorem winAlmost_weakly_of_sure_loop [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) {T' T : Set Q} (hsub : T' ⊆ T)
    (hd₀ : d₀ ∈ M.winRegion .event .limit T') {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
    (hloop : T' ⊆ (M.pre^[r₁]) T') :
    d₀ ∈ M.winRegion .weakly .almost T := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  by_cases hsure : d₀ ∈ M.winRegion .event .sure T'
  · obtain ⟨k, hk⟩ := (M.mem_winRegion_event_sure_iff d₀ T').mp hsure
    obtain ⟨f₀, hf₀⟩ := M.exists_markov_pre_countdown T' k
    obtain ⟨fr, hfr⟩ := M.exists_markov_pre_countdown T' r₁
    let f : ℕ → Q → PMF A := fun t q => if t < k then f₀ t q else fr ((t - k) % r₁) q
    have hpre : ∀ j ≤ k,
        M.dist d₀ (Strategy.ofMarkov f) j = M.dist d₀ (Strategy.ofMarkov f₀) j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [M.dist_ofMarkov_succ, ih (Nat.le_of_succ_le hj), M.dist_ofMarkov_succ]
        have hlt : j < k := Nat.lt_of_succ_le hj
        simp [f, hlt]
    have hstep_r : ∀ c j, j ≤ r₁ →
        M.dist d₀ (Strategy.ofMarkov f) (k + c * r₁ + j) =
          M.dist (M.dist d₀ (Strategy.ofMarkov f) (k + c * r₁)) (Strategy.ofMarkov fr) j := by
      intro c j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← Nat.add_assoc, M.dist_ofMarkov_succ, ih (Nat.le_of_succ_le hj), M.dist_ofMarkov_succ]
        have hnotlt : ¬ k + c * r₁ + j < k := by omega
        have hmod : (k + c * r₁ + j - k) % r₁ = j := by
          have hsub' : k + c * r₁ + j - k = j + c * r₁ := by omega
          rw [hsub', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_of_succ_le hj)]
        simp [f, hnotlt, hmod]
    have hcycle : ∀ c : ℕ, probMass (M.dist d₀ (Strategy.ofMarkov f) (k + c * r₁)) T' = 1 := by
      intro c
      induction c with
      | zero =>
        simp only [zero_mul, add_zero, hpre k le_rfl]
        have h1 : probMass d₀ ((M.pre^[k]) T') = 1 := (probMass_eq_one_iff d₀ _).mpr hk
        exact le_antisymm (probMass_le_one _ _) (by linarith [hf₀ d₀])
      | succ c ih =>
        have hadd : k + (c + 1) * r₁ = k + c * r₁ + r₁ := by ring
        rw [hadd, hstep_r c r₁ le_rfl]
        have h1 :
            probMass (M.dist d₀ (Strategy.ofMarkov f) (k + c * r₁)) ((M.pre^[r₁]) T') = 1 := by
          rw [probMass_eq_one_iff]
          exact ((probMass_eq_one_iff _ _).mp ih).trans hloop
        exact le_antisymm (probMass_le_one _ _)
          (by linarith [hfr (M.dist d₀ (Strategy.ofMarkov f) (k + c * r₁))])
    rw [M.mem_winRegion_almost_iff]
    refine ⟨Strategy.ofMarkov f, fun ε hε => isSyncSeq_weakly_iff.mpr fun N => ?_⟩
    refine ⟨k + N * r₁, ?_, isPSynchronized_iff.mpr ?_⟩
    · have : N ≤ N * r₁ := Nat.le_mul_of_pos_right N (by omega)
      omega
    · have h1 := hcycle N
      have hle := probMass_mono (M.dist d₀ (Strategy.ofMarkov f) (k + N * r₁)) hsub
      linarith
  · obtain ⟨k₀, r₀, _, hr₀pos, _, hper⟩ := M.pre_eventually_periodic T'
    let _ : NeZero r₀ := ⟨Nat.ne_of_gt hr₀pos⟩
    let _ : NeZero r₁ := ⟨by omega⟩
    set R₀ := (M.pre^[k₀]) T'
    have hR₀_per : (M.pre^[r₀]) R₀ = R₀ := by
      change (M.pre^[r₀]) ((M.pre^[k₀]) T') = (M.pre^[k₀]) T'
      rw [← Function.iterate_add_apply, Nat.add_comm r₀ k₀]
      exact hper.symm
    have hd₀_R₀ : d₀ ∈ M.winRegion .event .limit R₀ := by
      rw [M.winRegion_event_limit_eq_union_pre T' k₀] at hd₀
      exact hd₀.resolve_left hsure
    obtain ⟨t₀, hAS₀⟩ := (M.mem_winRegion_event_limit_iff_trackCounter hR₀_per d₀).mp hd₀_R₀
    let N₀ := M.trackCounter r₀
    let z₀ : Fin r₀ := ⟨0, hr₀pos⟩
    have hsupp_AS : (distTrack d₀ t₀).support ⊆ N₀.almostSureReachSet (R₀ ×ˢ {z₀}) :=
      (N₀.isAlmostSureWinning_reachEvent_iff (distTrack d₀ t₀) (R₀ ×ˢ {z₀})).mp hAS₀
    obtain ⟨actR, hactR_stay, hactR_decay⟩ :=
      N₀.exists_memoryless_almostSureReach_uniform (R₀ ×ˢ {z₀})
    obtain ⟨actCyc, hactCyc⟩ := exists_pre_cycle_action M hR₀_per
    obtain ⟨actCnt, hactCnt⟩ := exists_pre_countdown_action M T'
    let P := r₀ * r₁
    have hPpos : 0 < P := Nat.mul_pos hr₀pos (by omega)
    have ht₀_lt_P : t₀.1 < P := lt_of_lt_of_le t₀.2 (Nat.le_mul_of_pos_right r₀ (by omega))
    let norm (step : ℕ) (q : Q) (m : SureLoopMode r₀) : SureLoopMode r₀ :=
      let m1 : SureLoopMode r₀ := match m with
        | .reach c₀ => if q ∈ R₀ ∧ c₀.1 = 0 then .wait c₀ else m
        | _ => m
      let m2 : SureLoopMode r₀ := match m1 with
        | .wait c₀ => if step % P = t₀.1 then .count k₀ else m1
        | _ => m1
      match m2 with
      | .count 0 => .cycle r₁
      | .cycle 0 => .cycle r₁
      | x => x
    let stepRaw : SureLoopMode r₀ → SureLoopMode r₀
      | .reach c₀ => .reach (decFin r₀ c₀)
      | .wait c₀ => .wait (decFin r₀ c₀)
      | .count rem => .count (rem - 1)
      | .cycle rem => .cycle (rem - 1)
    let modeOf : History Q A → SureLoopMode r₀ :=
      History.rec (fun q => norm 0 q (.reach t₀))
        (fun ρ _ q prev => norm (ρ.len + 1) q (stepRaw prev))
    have hmode_start : ∀ q, modeOf (.start q) = norm 0 q (.reach t₀) := fun _ => rfl
    have hmode_step : ∀ ρ a q, modeOf (.step ρ a q) = norm (ρ.len + 1) q (stepRaw (modeOf ρ)) :=
      fun _ _ _ => rfl
    let σ : Strategy Q A := fun ρ =>
      match modeOf ρ with
      | .reach c₀ => PMF.pure (actR (ρ.last, c₀))
      | .wait c₀ => PMF.pure (actCyc c₀ ρ.last)
      | .count rem => PMF.pure (actCnt (rem - 1) ρ.last)
      | .cycle rem => PMF.pure (actCnt (rem - 1) ρ.last)
    let Inv (len : ℕ) (q : Q) : SureLoopMode r₀ → Prop
      | .reach c₀ =>
          (q, c₀) ∈ N₀.almostSureReachSet (R₀ ×ˢ {z₀}) ∧ (len + c₀.1) % r₀ = t₀.1 ∧
            ¬ (q ∈ R₀ ∧ c₀.1 = 0)
      | .wait c₀ =>
          q ∈ (M.pre^[c₀.1]) R₀ ∧ (len + c₀.1) % r₀ = t₀.1 ∧ len % P ≠ t₀.1
      | .count rem =>
          1 ≤ rem ∧ rem ≤ k₀ ∧ q ∈ (M.pre^[rem]) T' ∧ (len + rem) % r₁ = (t₀.1 + k₀) % r₁
      | .cycle rem =>
          1 ≤ rem ∧ rem ≤ r₁ ∧ (rem = r₁ → q ∈ T') ∧ q ∈ (M.pre^[rem]) T' ∧
            (len + rem) % r₁ = (t₀.1 + k₀) % r₁
    have hnorm_inv : ∀ step q m,
        (match m with
          | .reach c₀ =>
              (q, c₀) ∈ N₀.almostSureReachSet (R₀ ×ˢ {z₀}) ∧ (step + c₀.1) % r₀ = t₀.1
          | .wait c₀ => q ∈ (M.pre^[c₀.1]) R₀ ∧ (step + c₀.1) % r₀ = t₀.1
          | .count rem =>
              rem ≤ k₀ ∧ q ∈ (M.pre^[rem]) T' ∧ (step + rem) % r₁ = (t₀.1 + k₀) % r₁
          | .cycle rem =>
              rem < r₁ ∧ q ∈ (M.pre^[rem]) T' ∧ (step + rem) % r₁ = (t₀.1 + k₀) % r₁) →
        Inv step q (norm step q m) := by
      intro step q m hm
      have hstep1 : ∀ m1 : SureLoopMode r₀,
          (match m1 with
            | .reach c₀ => (q, c₀) ∈ N₀.almostSureReachSet (R₀ ×ˢ {z₀}) ∧
                (step + c₀.1) % r₀ = t₀.1 ∧ ¬ (q ∈ R₀ ∧ c₀.1 = 0)
            | .wait c₀ => q ∈ (M.pre^[c₀.1]) R₀ ∧ (step + c₀.1) % r₀ = t₀.1
            | .count rem =>
                rem ≤ k₀ ∧ q ∈ (M.pre^[rem]) T' ∧ (step + rem) % r₁ = (t₀.1 + k₀) % r₁
            | .cycle rem =>
                rem < r₁ ∧ q ∈ (M.pre^[rem]) T' ∧ (step + rem) % r₁ = (t₀.1 + k₀) % r₁) →
          Inv step q (match (match m1 with
            | .wait c₀ => if step % P = t₀.1 then SureLoopMode.count k₀ else m1
            | _ => m1) with
            | .count 0 => .cycle r₁
            | .cycle 0 => .cycle r₁
            | x => x) := by
        intro m1 hm1
        cases m1 with
        | reach c₀ => exact hm1
        | wait c₀ =>
          dsimp only
          by_cases hmodP : step % P = t₀.1
          · simp only [hmodP, ↓reduceIte]
            have hmodr₀ : step % r₀ = t₀.1 % r₀ := by
              rw [← Nat.mod_mod_of_dvd step (dvd_mul_right r₀ r₁), hmodP]
            have h1mod : (step + c₀.1) % r₀ = t₀.1 % r₀ := by
              rw [hm1.2, Nat.mod_eq_of_lt t₀.2]
            have hc₀0 : c₀.1 = 0 := fin_val_eq_zero_of_add_mod_eq h1mod hmodr₀
            have hqR₀ : q ∈ R₀ := by simpa [hc₀0] using hm1.1
            have hmodr₁ : step % r₁ = t₀.1 % r₁ := by
              rw [← Nat.mod_mod_of_dvd step (dvd_mul_left r₁ r₀), hmodP]
            have hadd_mod : (step + k₀) % r₁ = (t₀.1 + k₀) % r₁ := by
              rw [Nat.add_mod, hmodr₁, ← Nat.add_mod]
            cases hk₀ : k₀ with
            | zero =>
              have hqT' : q ∈ T' := by simpa [R₀, hk₀] using hqR₀
              refine ⟨hr₁, le_rfl, fun _ => hqT', hloop hqT', ?_⟩
              rw [Nat.add_mod, hmodr₁, Nat.mod_self, add_zero, Nat.mod_mod]
              simp [hk₀]
            | succ k' =>
              refine ⟨Nat.succ_pos k', le_of_eq hk₀.symm, ?_, ?_⟩
              · simpa [R₀, hk₀] using hqR₀
              · simpa [hk₀] using hadd_mod
          · simp only [hmodP, ↓reduceIte]; exact ⟨hm1.1, hm1.2, hmodP⟩
        | count rem =>
          cases rem with
          | zero =>
            have hqT' : q ∈ T' := by simpa using hm1.2.1
            refine ⟨hr₁, le_rfl, fun _ => hqT', hloop hqT', ?_⟩
            simpa [Nat.add_mod] using hm1.2.2
          | succ rem' => exact ⟨Nat.succ_pos _, hm1.1, hm1.2.1, hm1.2.2⟩
        | cycle rem =>
          cases rem with
          | zero =>
            have hqT' : q ∈ T' := by simpa using hm1.2.1
            refine ⟨hr₁, le_rfl, fun _ => hqT', hloop hqT', ?_⟩
            simpa [Nat.add_mod] using hm1.2.2
          | succ rem' =>
            exact ⟨Nat.succ_pos _, le_of_lt hm1.1, fun h => absurd h (ne_of_lt hm1.1),
              hm1.2.1, hm1.2.2⟩
      cases m with
      | reach c₀ =>
        by_cases hhit : q ∈ R₀ ∧ c₀.1 = 0
        · have hq0 : q ∈ (M.pre^[c₀.1]) R₀ := by simpa [hhit.2] using hhit.1
          simp only [norm, hhit, and_self, ↓reduceIte]
          exact hstep1 (.wait c₀) ⟨hq0, hm.2⟩
        · simp only [norm, hhit, ↓reduceIte]
          exact hstep1 (.reach c₀) ⟨hm.1, hm.2, hhit⟩
      | wait c₀ => exact hstep1 (.wait c₀) hm
      | count rem => exact hstep1 (.count rem) hm
      | cycle rem => exact hstep1 (.cycle rem) hm
    have hInv : ∀ m ρ, ρ ∈ (M.historyDist d₀ σ m).support → Inv m ρ.last (modeOf ρ) := by
      intro m
      induction m with
      | zero =>
        intro ρ hρ
        rw [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ
        rcases hρ with ⟨q, hq, rfl⟩
        have hqAS : (q, t₀) ∈ N₀.almostSureReachSet (R₀ ×ˢ {z₀}) :=
          hsupp_AS (by rw [distTrack_eq_map, PMF.mem_support_map_iff]; exact ⟨q, hq, rfl⟩)
        rw [hmode_start]
        exact hnorm_inv 0 q (.reach t₀) ⟨hqAS, by simp [Nat.mod_eq_of_lt t₀.2]⟩
      | succ m ih =>
        intro ρ hρ
        rw [MDP.historyDist_succ, PMF.mem_support_bind_iff] at hρ
        rcases hρ with ⟨ρ₀, hρ₀, hρ⟩
        rw [PMF.mem_support_bind_iff] at hρ
        rcases hρ with ⟨a, ha, hρ⟩
        rw [PMF.mem_support_map_iff] at hρ
        rcases hρ with ⟨q', hq', rfl⟩
        have hlen := M.len_eq_of_mem_support_historyDist d₀ σ hρ₀
        have hI0 := ih ρ₀ hρ₀
        rw [hmode_step ρ₀ a q', hlen]
        refine hnorm_inv (m + 1) q' _ ?_
        cases hmod : modeOf ρ₀ with
        | reach c₀ =>
          rw [hmod] at hI0
          have ha_eq : a = actR (ρ₀.last, c₀) := by
            simpa [σ, hmod, PMF.mem_support_pure_iff] using ha
          rw [ha_eq] at hq'
          have hnotT : (ρ₀.last, c₀) ∉ R₀ ×ˢ {z₀} := by
            rintro ⟨h1, h2⟩
            exact hI0.2.2 ⟨h1, congrArg Fin.val (Set.mem_singleton_iff.mp h2)⟩
          have hsupp_N : (q', decFin r₀ c₀) ∈
              (N₀.delta (ρ₀.last, c₀) (actR (ρ₀.last, c₀))).support := by
            rw [MDP.trackCounter_delta, PMF.mem_support_map_iff]
            exact ⟨q', hq', rfl⟩
          exact ⟨hactR_stay _ hI0.1 hnotT hsupp_N, by rw [decFin_add_mod, hI0.2.1]⟩
        | wait c₀ =>
          rw [hmod] at hI0
          have ha_eq : a = actCyc c₀ ρ₀.last := by
            simpa [σ, hmod, PMF.mem_support_pure_iff] using ha
          rw [ha_eq] at hq'
          exact ⟨hactCyc c₀ ρ₀.last hI0.1 hq', by rw [decFin_add_mod, hI0.2.1]⟩
        | count rem =>
          rw [hmod] at hI0
          have ha_eq : a = actCnt (rem - 1) ρ₀.last := by
            simpa [σ, hmod, PMF.mem_support_pure_iff] using ha
          rw [ha_eq] at hq'
          have hpre_eq : rem = (rem - 1) + 1 := (Nat.sub_add_cancel hI0.1).symm
          refine ⟨Nat.le_trans (Nat.sub_le rem 1) hI0.2.1,
            hactCnt (rem - 1) ρ₀.last (hpre_eq ▸ hI0.2.2.1) hq', ?_⟩
          have : m + 1 + (rem - 1) = m + rem := by omega
          rw [this, hI0.2.2.2]
        | cycle rem =>
          rw [hmod] at hI0
          have ha_eq : a = actCnt (rem - 1) ρ₀.last := by
            simpa [σ, hmod, PMF.mem_support_pure_iff] using ha
          rw [ha_eq] at hq'
          have hpre_eq : rem = (rem - 1) + 1 := (Nat.sub_add_cancel hI0.1).symm
          refine ⟨by omega, hactCnt (rem - 1) ρ₀.last (hpre_eq ▸ hI0.2.2.2.1) hq', ?_⟩
          have : m + 1 + (rem - 1) = m + rem := by omega
          rw [this, hI0.2.2.2.2]
    let ctr0 : History Q A → Option (Fin r₀) := fun ρ =>
      match modeOf ρ with
      | .reach c₀ => some c₀
      | _ => none
    have hctr0_step : ∀ ρ a q' c, ctr0 (.step ρ a q') = some c →
        ∃ c', c = decFin r₀ c' ∧ ctr0 ρ = some c' ∧
          σ ρ = PMF.pure (actR (ρ.last, c')) ∧ (q', c) ∉ R₀ ×ˢ {z₀} := by
      intro ρ a q' c hc
      cases hmod : modeOf ρ with
      | reach c' =>
        by_cases hhit : q' ∈ R₀ ∧ (decFin r₀ c').1 = 0
        · exfalso
          simp only [ctr0, hmode_step, hmod, stepRaw, norm, hhit, and_self, ↓reduceIte] at hc
          split_ifs at hc
          · cases k₀ <;> simp at hc
        · simp only [ctr0, hmode_step, hmod, stepRaw, norm, hhit, ↓reduceIte] at hc
          cases Option.some.inj hc
          refine ⟨c', rfl, by simp [ctr0, hmod], by simp [σ, hmod], ?_⟩
          rintro ⟨h1, h2⟩
          exact hhit ⟨h1, congrArg Fin.val (Set.mem_singleton_iff.mp h2)⟩
      | wait c' =>
        exfalso; simp only [ctr0, hmode_step, hmod, stepRaw, norm] at hc
        split_ifs at hc
        cases k₀ <;> simp at hc
      | count rem =>
        exfalso; simp only [ctr0, hmode_step, hmod, stepRaw, norm] at hc
        rcases h : rem - 1 with _ | _ <;> simp [h] at hc
      | cycle rem =>
        exfalso; simp only [ctr0, hmode_step, hmod, stepRaw, norm] at hc
        rcases h : rem - 1 with _ | _ <;> simp [h] at hc
    let eta : ℕ → SureLoopMode r₀ → ℕ
      | _, .reach _ => P + k₀ + 1
      | s, .wait _ => (t₀.1 + P - s % P) % P + k₀
      | _, .count rem => rem
      | _, .cycle _ => 0
    have heta_step : ∀ ρ a q', (ctr0 ρ).isNone → Inv ρ.len ρ.last (modeOf ρ) →
        (ctr0 (.step ρ a q')).isNone ∧
        eta (ρ.len + 1) (modeOf (.step ρ a q')) ≤ eta ρ.len (modeOf ρ) - 1 := by
      intro ρ a q' hnone hI
      cases hmod : modeOf ρ with
      | reach _ => simp [ctr0, hmod] at hnone
      | wait c₀ =>
        rw [hmod] at hI
        simp only [ctr0, hmode_step, hmod, stepRaw, norm, eta]
        by_cases hmodP : (ρ.len + 1) % P = t₀.1
        · simp only [hmodP, ↓reduceIte]
          have hdist := modDist_succ hPpos ht₀_lt_P hI.2.2
          have h0 : (t₀.1 + P - (ρ.len + 1) % P) % P = 0 := by
            rw [hmodP, Nat.add_sub_cancel_left, Nat.mod_self]
          rw [h0, zero_add] at hdist
          cases hk₀ : k₀ with
          | zero => simp
          | succ k' => simp; omega
        · simp only [hmodP, ↓reduceIte, Option.isNone_none, true_and]
          have hdist := modDist_succ hPpos ht₀_lt_P hI.2.2
          omega
      | count rem =>
        rw [hmod] at hI
        simp only [ctr0, hmode_step, hmod, stepRaw, norm, eta]
        cases hrem : rem - 1 with
        | zero => simp
        | succ rem' => simp
      | cycle rem =>
        simp only [ctr0, hmode_step, hmod, stepRaw, norm, eta]
        cases rem - 1 <;> simp
    have heta_iter_supp : ∀ m₁ d ρ₁, ρ₁ ∈ (M.historyDist d₀ σ m₁).support → (ctr0 ρ₁).isNone →
        ∀ ρ₂ ∈ (M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) d).support,
          (ctr0 (ρ₁.append ρ₂)).isNone ∧
          eta (m₁ + d) (modeOf (ρ₁.append ρ₂)) ≤ eta m₁ (modeOf ρ₁) - d := by
      intro m₁ d ρ₁ hρ₁ hnone
      have hlen₁ := M.len_eq_of_mem_support_historyDist d₀ σ hρ₁
      induction d with
      | zero =>
        intro ρ₂ hρ₂
        rw [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ₂
        rcases hρ₂ with ⟨q', hq', rfl⟩
        simp [History.append_start, hnone]
      | succ d ih =>
        intro ρ₂ hρ₂
        rw [MDP.historyDist_succ, PMF.mem_support_bind_iff] at hρ₂
        rcases hρ₂ with ⟨ρ₀, hρ₀, hρ₂⟩
        rw [PMF.mem_support_bind_iff] at hρ₂
        rcases hρ₂ with ⟨a, ha, hρ₂⟩
        rw [PMF.mem_support_map_iff] at hρ₂
        rcases hρ₂ with ⟨q', hq', rfl⟩
        obtain ⟨hnone0, heta0⟩ := ih ρ₀ hρ₀
        have hlen₀ := M.len_eq_of_mem_support_historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁) hρ₀
        have hlen_app : (ρ₁.append ρ₀).len = m₁ + d := by rw [history_len_append, hlen₁, hlen₀]
        have hsupp_app : ρ₁.append ρ₀ ∈ (M.historyDist d₀ σ (m₁ + d)).support := by
          rw [historyDist_add, PMF.mem_support_bind_iff]
          exact ⟨ρ₁, hρ₁, by rw [PMF.mem_support_map_iff]; exact ⟨ρ₀, hρ₀, rfl⟩⟩
        have hI0 := hInv (m₁ + d) (ρ₁.append ρ₀) hsupp_app
        rw [← hlen_app] at hI0
        obtain ⟨hnone1, heta1⟩ := heta_step (ρ₁.append ρ₀) a q' hnone0 hI0
        rw [hlen_app] at heta1
        refine ⟨by simpa [History.append_step] using hnone1, ?_⟩
        simp only [History.append_step, ← Nat.add_assoc]
        omega
    have hc_nn : 0 ≤ 1 - N₀.minPosProb ^ (Fintype.card Q * r₀) := by
      have hp := pow_le_one₀ (le_of_lt N₀.minPosProb_pos) N₀.minPosProb_le_one
        (n := Fintype.card Q * r₀)
      linarith
    have hc_lt : 1 - N₀.minPosProb ^ (Fintype.card Q * r₀) < 1 := by
      linarith [pow_pos N₀.minPosProb_pos (Fintype.card Q * r₀)]
    have hdecay_0 : ∀ L : ℕ,
        probMass (M.historyDist d₀ σ (L * (Fintype.card Q * r₀))) {ρ | (ctr0 ρ).isSome} ≤
          (1 - N₀.minPosProb ^ (Fintype.card Q * r₀)) ^ L := by
      intro L
      have h0 := probMass_bind_decay_bound M d₀ σ 0 (L * (Fintype.card Q * r₀))
        (fun ρ => (ctr0 ρ).isSome) (fun _ => True)
        ((1 - N₀.minPosProb ^ (Fintype.card Q * r₀)) ^ L) (pow_nonneg hc_nn L)
        (fun ρ₁ hρ₁ _ => by
          cases hctr : ctr0 ρ₁ with
          | none =>
            have hzero : probMass (M.historyDist (PMF.pure ρ₁.last) (σ.shift ρ₁)
                (L * (Fintype.card Q * r₀))) {ρ₂ | (ctr0 (ρ₁.append ρ₂)).isSome} = 0 := by
              rw [probMass_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
              rintro ρ₂ ⟨hρ₂, hsome⟩
              have hnone1 := (heta_iter_supp 0 (L * (Fintype.card Q * r₀)) ρ₁ hρ₁
                (by simp [hctr]) ρ₂ hρ₂).1
              cases hc : ctr0 (ρ₁.append ρ₂) <;> simp [hc] at hsome hnone1
            rw [hzero]
            exact pow_nonneg hc_nn L
          | some c₁ =>
            have hI1 := hInv 0 ρ₁ hρ₁
            have hmod1 : modeOf ρ₁ = .reach c₁ := by
              cases hm : modeOf ρ₁ with
              | reach c' =>
                simp only [ctr0, hm, Option.some.injEq] at hctr
                rw [hctr]
              | wait _ => simp [ctr0, hm] at hctr
              | count _ => simp [ctr0, hm] at hctr
              | cycle _ => simp [ctr0, hm] at hctr
            rw [hmod1] at hI1
            have hnotR1 : (ρ₁.last, c₁) ∉ R₀ ×ˢ {z₀} := by
              rintro ⟨h1, h2⟩
              exact hI1.2.2 ⟨h1, congrArg Fin.val (Set.mem_singleton_iff.mp h2)⟩
            have hdec' : ∀ L', ∀ p ∈ N₀.almostSureReachSet (R₀ ×ˢ {z₀}),
                probMass (N₀.historyDist (PMF.pure p)
                  (Strategy.ofMemoryless fun x => PMF.pure (actR x)) (L' * (Fintype.card Q * r₀)))
                  {ρ | ρ.allStatesIn (R₀ ×ˢ {z₀})ᶜ} ≤
                  (1 - N₀.minPosProb ^ (Fintype.card Q * r₀)) ^ L' := by
              intro L' p hp
              simpa [Fintype.card_prod, Fintype.card_fin] using hactR_decay L' p hp
            exact probMass_suffix_stay_reach_le M σ R₀ actR ctr0 ρ₁ c₁
              (fun ρ₀ a q' c hc => hctr0_step (ρ₁.append ρ₀) a q' c hc) hctr hI1.1
              hnotR1 hdec' L)
      simpa using h0
    rw [M.mem_winRegion_almost_iff]
    refine ⟨σ, fun ε hε => isSyncSeq_weakly_iff.mpr fun N => ?_⟩
    obtain ⟨L, hL⟩ := exists_pow_le hc_nn hc_lt hε
    let m₁ := L * (Fintype.card Q * r₀)
    let base := max (m₁ + P + k₀) N
    let tgt := t₀.1 + k₀ + (base + 1) * r₁
    have htgt_ge_N : N ≤ tgt := by
      have : base + 1 ≤ (base + 1) * r₁ := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have htgt_ge_m₁ : m₁ + (P + k₀) ≤ tgt := by
      have : base + 1 ≤ (base + 1) * r₁ := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have htransfer : probMass (M.historyDist d₀ σ m₁) {ρ | (ctr0 ρ).isNone} ≤
        probMass (M.historyDist d₀ σ tgt) {ρ | ρ.last ∈ T'} := by
      have heq : tgt = m₁ + (tgt - m₁) := (Nat.add_sub_cancel' (by omega)).symm
      rw [heq]
      refine probMass_step_transfer M d₀ σ m₁ (tgt - m₁) _ _ fun ρ₁ hρ₁ hnone ρ₂ hρ₂ => ?_
      have hsupp_tgt : ρ₁.append ρ₂ ∈ (M.historyDist d₀ σ (m₁ + (tgt - m₁))).support := by
        rw [historyDist_add, PMF.mem_support_bind_iff]
        exact ⟨ρ₁, hρ₁, by rw [PMF.mem_support_map_iff]; exact ⟨ρ₂, hρ₂, rfl⟩⟩
      have hI_tgt := hInv (m₁ + (tgt - m₁)) (ρ₁.append ρ₂) hsupp_tgt
      have hI₁ := hInv m₁ ρ₁ hρ₁
      obtain ⟨hnone2, heta2⟩ := heta_iter_supp m₁ (tgt - m₁) ρ₁ hρ₁ hnone ρ₂ hρ₂
      have heta_le : eta m₁ (modeOf ρ₁) ≤ P + k₀ := by
        cases hmod : modeOf ρ₁ with
        | reach _ => simp [ctr0, hmod] at hnone
        | wait _ =>
          simp only [eta]
          have : (t₀.1 + P - m₁ % P) % P < P := Nat.mod_lt _ hPpos
          omega
        | count rem => rw [hmod] at hI₁; simp only [eta]; omega
        | cycle _ => simp [eta]
      have heta0 : eta (m₁ + (tgt - m₁)) (modeOf (ρ₁.append ρ₂)) = 0 := by omega
      cases hmod2 : modeOf (ρ₁.append ρ₂) with
      | reach _ => simp [ctr0, hmod2] at hnone2
      | wait _ =>
        rw [hmod2] at heta0 hI_tgt
        simp only [eta] at heta0
        have h0 : (t₀.1 + P - (m₁ + (tgt - m₁)) % P) % P = 0 := by omega
        have hlt : (m₁ + (tgt - m₁)) % P < P := Nat.mod_lt _ hPpos
        have heq_mod : (m₁ + (tgt - m₁)) % P = t₀.1 := by
          by_cases hle : (m₁ + (tgt - m₁)) % P ≤ t₀.1
          · have : (t₀.1 + P - (m₁ + (tgt - m₁)) % P) % P = t₀.1 - (m₁ + (tgt - m₁)) % P := by
              have h1 : t₀.1 + P - (m₁ + (tgt - m₁)) % P =
                  (t₀.1 - (m₁ + (tgt - m₁)) % P) + P := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have : (t₀.1 + P - (m₁ + (tgt - m₁)) % P) % P =
                t₀.1 + P - (m₁ + (tgt - m₁)) % P := Nat.mod_eq_of_lt (by omega)
            omega
        exact absurd heq_mod hI_tgt.2.2
      | count rem => rw [hmod2] at heta0 hI_tgt; simp only [eta] at heta0; omega
      | cycle rem =>
        rw [hmod2] at hI_tgt
        have hmod_tgt : (m₁ + (tgt - m₁)) % r₁ = (t₀.1 + k₀) % r₁ := by
          rw [← heq]; simp [tgt, Nat.add_mul_mod_self_right]
        have hrem_mod : rem % r₁ = 0 := by
          have h1 := hI_tgt.2.2.2.2
          rw [Nat.add_mod, hmod_tgt] at h1
          have hlt1 : (t₀.1 + k₀) % r₁ < r₁ := Nat.mod_lt _ (by omega)
          have hlt2 : rem % r₁ < r₁ := Nat.mod_lt _ (by omega)
          by_contra hne
          have hpos : 0 < rem % r₁ := Nat.pos_of_ne_zero hne
          by_cases hs : (t₀.1 + k₀) % r₁ + rem % r₁ < r₁
          · rw [Nat.mod_eq_of_lt hs] at h1; omega
          · have : ((t₀.1 + k₀) % r₁ + rem % r₁) % r₁ =
                (t₀.1 + k₀) % r₁ + rem % r₁ - r₁ := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        have hrem_eq : rem = r₁ := by
          by_contra hne
          have hlt : rem < r₁ := lt_of_le_of_ne hI_tgt.2.1 hne
          rw [Nat.mod_eq_of_lt hlt] at hrem_mod
          omega
        exact hI_tgt.2.2.1 hrem_eq
    have hcompl_none :
        probMass (M.historyDist d₀ σ m₁) {ρ | (ctr0 ρ).isNone} =
          1 - probMass (M.historyDist d₀ σ m₁) {ρ | (ctr0 ρ).isSome} := by
      have hset : {ρ : History Q A | (ctr0 ρ).isNone} = {ρ | (ctr0 ρ).isSome}ᶜ := by
        ext ρ; simp
      rw [hset, probMass_compl]
    refine ⟨tgt, htgt_ge_N, isPSynchronized_iff.mpr ?_⟩
    rw [MDP.dist_eq_map_last, probMass_map]
    have h1 := hdecay_0 L
    have h2 : 1 - ε ≤ probMass (M.historyDist d₀ σ m₁) {ρ | (ctr0 ρ).isNone} := by linarith
    have hsub_mass : probMass (M.historyDist d₀ σ tgt) {ρ | ρ.last ∈ T'} ≤
        probMass (M.historyDist d₀ σ tgt) (History.last ⁻¹' T) :=
      probMass_mono _ fun _ h => hsub h
    exact (h2.trans htransfer).trans hsub_mass

end SureLoopCase

end Papers.arxiv_2204_12814
