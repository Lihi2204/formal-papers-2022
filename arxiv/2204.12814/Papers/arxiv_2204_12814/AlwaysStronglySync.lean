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

public import Papers.arxiv_2204_12814.AlwaysSync

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strongly Synchronizing Markov Decision Processes and Theorem 3

This module completes Section 5 of Doyen and van den Bogaard (`arXiv:2204.12814`):

* Sure reachability fixed point `M.sureReachSet S` (`μ X. S ∪ Pre(X)`) and `[DMS19, Lemma 27 &
  Corollary 28]`: characterization of sure and almost-sure/limit-sure strongly synchronizing
  winning regions via sure and almost-sure reachability of `M.safeSet T`.
* **Theorem 3** (`theo:epsilon-always-strongly`), bullets 2 and 3: `1`-sync gaps `i_{j+1} - i_j ≤ n`
  for non-sure strongly synchronizing MDPs, and quantitative bounds `ε_s = α₀ · α^(2n) / n^2` for
  non-almost-sure strongly synchronizing MDPs (non-strict `≤` for all `n ≥ 1` and strict `<` for
  all `n ≥ 2`), plus the compiling `n = 1, T = ∅` disproof `theo3_strict_counterexample_card_one`.

## Main definitions

* `MDP.sureReachIter`, `MDP.sureReachSet`: least fixed point `μ X. S ∪ Pre(X)` (sure winning
  region for reachability `◇ S`).

## Main results

* `MDP.mem_winRegion_strongly_sure_iff`, `MDP.mem_winRegion_strongly_almost_iff`,
  `MDP.winRegion_strongly_limit_eq_almost`: `[DMS19, Lemma 27 & Corollary 28]`.
* `MDP.not_sure_strongly_gaps`, `MDP.not_almost_strongly_bound_le`,
  `MDP.not_almost_strongly_bound_lt`: **Theorem 3** (`theo:epsilon-always-strongly`), bullets 2 & 3.
* `theo3_strict_counterexample_card_one`: compiling `n = 1, T = ∅` disproof of the literal strict
  `< 1 - ε_a` and `< 1 - ε_s` inequalities in Theorem 3 bullets 1 and 3.
-/

open Filter
open scoped ENNReal

public section

namespace Papers.arxiv_2204_12814

section StronglySync

variable {Q A : Type*}

/-- Iterated sure reachability operator `R_0 = S`, `R_{k+1} = S ∪ Pre(R_k)`. -/
def MDP.sureReachIter (M : MDP Q A) (S : Set Q) : ℕ → Set Q
  | 0 => S
  | k + 1 => S ∪ M.pre (M.sureReachIter S k)

/-- Unfolding `M.sureReachIter S 0`. -/
@[simp] theorem MDP.sureReachIter_zero (M : MDP Q A) (S : Set Q) : M.sureReachIter S 0 = S := by rfl

/-- Unfolding `M.sureReachIter S (k + 1)`. -/
@[simp] theorem MDP.sureReachIter_succ (M : MDP Q A) (S : Set Q) (k : ℕ) :
    M.sureReachIter S (k + 1) = S ∪ M.pre (M.sureReachIter S k) := by rfl

/-- Least fixed point `μ X. S ∪ Pre(X)`: the sure-winning region for reachability `◇ S`. -/
def MDP.sureReachSet (M : MDP Q A) (S : Set Q) : Set Q :=
  ⋃ k : ℕ, M.sureReachIter S k

/-- Membership characterization for `M.sureReachSet S`. -/
theorem MDP.mem_sureReachSet_iff (M : MDP Q A) (S : Set Q) (q : Q) :
    q ∈ M.sureReachSet S ↔ ∃ k : ℕ, q ∈ M.sureReachIter S k := by
  simp [MDP.sureReachSet]

/-- `M.sureReachIter S` is monotone. -/
theorem MDP.sureReachIter_monotone (M : MDP Q A) (S : Set Q) : Monotone (M.sureReachIter S) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact Set.subset_union_left
  | succ k ih => exact Set.union_subset_union_right S (M.pre_mono ih)

/-- On a finite state space, `M.sureReachIter S` stabilizes by step `|Q|`. -/
theorem MDP.sureReachSet_eq_iter [Fintype Q] (M : MDP Q A) (S : Set Q) :
    M.sureReachSet S = M.sureReachIter S (Fintype.card Q) := by
  classical
  have hconst : ∀ m, M.sureReachIter S (m + 1) = M.sureReachIter S m →
      ∀ j ≥ m, M.sureReachIter S j = M.sureReachIter S m := by
    intro m hm j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc, MDP.sureReachIter_succ, ih (Nat.le_add_right m d),
        ← MDP.sureReachIter_succ, hm]
  have hstab : M.sureReachIter S (Fintype.card Q + 1) = M.sureReachIter S (Fintype.card Q) := by
    by_cases hex : ∃ k ≤ Fintype.card Q, M.sureReachIter S (k + 1) = M.sureReachIter S k
    · rcases hex with ⟨k, hle, heq⟩
      rw [hconst k heq (Fintype.card Q + 1) (by omega), hconst k heq (Fintype.card Q) hle]
    · exfalso
      push Not at hex
      have hgrow : ∀ k ≤ Fintype.card Q + 1,
          k ≤ (Finset.univ.filter (· ∈ M.sureReachIter S k)).card := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hsub := M.sureReachIter_monotone S (Nat.le_succ k)
          have hne := hex k (by omega)
          have hss : Finset.univ.filter (· ∈ M.sureReachIter S k) ⊂
              Finset.univ.filter (· ∈ M.sureReachIter S (k + 1)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact hsub hx, fun heqF => hne ?_⟩
            ext x
            have := Finset.ext_iff.mp heqF x
            simpa using this.symm
          have hlt := Finset.card_lt_card hss
          have := ih (Nat.le_of_succ_le hk)
          omega
      have hcard := hgrow (Fintype.card Q + 1) le_rfl
      have hle := Finset.card_le_univ
        (Finset.univ.filter (· ∈ M.sureReachIter S (Fintype.card Q + 1)))
      omega
  ext q
  rw [M.mem_sureReachSet_iff]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hle : k ≤ Fintype.card Q
    · exact M.sureReachIter_monotone S hle hk
    · rwa [hconst (Fintype.card Q) hstab k (by omega)] at hk
  · intro h; exact ⟨Fintype.card Q, h⟩

/-- Fixed-point equation `M.sureReachSet S = S ∪ Pre(M.sureReachSet S)`. -/
theorem MDP.sureReachSet_eq_union_pre [Finite Q] (M : MDP Q A) (S : Set Q) :
    M.sureReachSet S = S ∪ M.pre (M.sureReachSet S) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  have h0 := M.sureReachSet_eq_iter S
  have h1 : M.sureReachIter S (Fintype.card Q + 1) ⊆ M.sureReachSet S :=
    fun _ h => (M.mem_sureReachSet_iff S _).mpr ⟨_, h⟩
  have h2 : M.sureReachSet S ⊆ M.sureReachIter S (Fintype.card Q + 1) := by
    rw [h0]; exact M.sureReachIter_monotone S (Nat.le_succ _)
  have heq : M.sureReachSet S = M.sureReachIter S (Fintype.card Q + 1) := Set.Subset.antisymm h2 h1
  conv_lhs => rw [heq, MDP.sureReachIter_succ, ← h0]

/-- Sure reachability event characterization via `M.sureReachSet S`. -/
theorem MDP.isSureWinningEvent_reachEvent_iff [Finite Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (S : Set Q) :
    M.IsSureWinningEvent d₀ (reachEvent S) ↔ d₀.support ⊆ M.sureReachSet S := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  rw [M.isSureWinningEvent_iff]
  constructor
  · rintro ⟨σ, hσ⟩ q₀ hq₀supp
    by_contra hnot
    have hstep : ∀ q ∉ M.sureReachSet S, ∀ a : A,
        ∃ q' ∈ (M.delta q a).support, q' ∉ M.sureReachSet S := by
      intro q hq a
      have hnotpre : q ∉ M.pre (M.sureReachSet S) := fun hp =>
        hq ((M.sureReachSet_eq_union_pre S).symm ▸ Or.inr hp)
      rw [M.mem_pre_iff] at hnotpre
      push Not at hnotpre
      exact Set.not_subset.mp (hnotpre a)
    let nextHist : {ρ : History Q A // ρ.last ∉ M.sureReachSet S} →
        {ρ : History Q A // ρ.last ∉ M.sureReachSet S} := fun ⟨ρ, hρnot⟩ =>
      let a := Classical.choose (σ ρ).support_nonempty
      let q' := Classical.choose (hstep ρ.last hρnot a)
      ⟨.step ρ a q', (Classical.choose_spec (hstep ρ.last hρnot a)).2⟩
    let hist : ℕ → {ρ : History Q A // ρ.last ∉ M.sureReachSet S} :=
      Nat.rec ⟨.start q₀, hnot⟩ (fun _ prev => nextHist prev)
    let act : ℕ → A := fun k => Classical.choose (σ (hist k).1).support_nonempty
    let π : ℕ → Q × A := fun k => ((hist k).1.last, act k)
    have hofPath : ∀ k, History.ofPath π k = (hist k).1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change History.step (History.ofPath π k) (π k).2 (π (k + 1)).1 = (nextHist (hist k)).1
        rw [ih]; rfl
    have hcomp : M.IsCompatiblePath d₀ σ π := by
      rw [isCompatiblePath_iff_support]
      refine ⟨hq₀supp, fun k => ?_⟩
      rw [hofPath k]
      refine ⟨Classical.choose_spec (σ (hist k).1).support_nonempty, ?_⟩
      exact (Classical.choose_spec (hstep (hist k).1.last (hist k).2 (act k))).1
    have hreach := hσ π hcomp
    rw [mem_reachEvent_iff] at hreach
    rcases hreach with ⟨i, hi⟩
    have hmem : (π i).1 ∈ M.sureReachSet S := (M.mem_sureReachSet_iff S _).mpr ⟨0, hi⟩
    exact (hist i).2 hmem
  · intro hsub
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hex_act : ∀ q ∈ M.sureReachSet S, q ∉ S →
        ∃ (r : ℕ) (a : A), q ∈ M.sureReachIter S (r + 1) ∧
          (∀ j < r + 1, q ∉ M.sureReachIter S j) ∧
          (M.delta q a).support ⊆ M.sureReachIter S r := by
      intro q hq hqS
      have hex : ∃ k, q ∈ M.sureReachIter S k := (M.mem_sureReachSet_iff S q).mp hq
      let k := Nat.find hex
      have hk : q ∈ M.sureReachIter S k := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, MDP.sureReachIter_zero] at hk
        exact hqS hk
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      rw [hk_eq, MDP.sureReachIter_succ] at hk
      rcases hk with hS | hpre
      · exact absurd hS hqS
      · obtain ⟨a, ha⟩ := M.mem_pre_iff.mp hpre
        refine ⟨k - 1, a, ?_, ?_, ha⟩
        · rw [← hk_eq]; exact Nat.find_spec hex
        · intro j hj; rw [← hk_eq] at hj; exact Nat.find_min hex hj
    let act : Q → A := fun q =>
      if h : q ∈ M.sureReachSet S ∧ q ∉ S then
        Classical.choose (Classical.choose_spec (hex_act q h.1 h.2))
      else a₀
    let σ : Strategy Q A := Strategy.ofMemoryless fun q => PMF.pure (act q)
    refine ⟨σ, fun π hπ => ?_⟩
    rw [isCompatiblePath_iff_support] at hπ
    have hreach_from : ∀ (r : ℕ) (k : ℕ), (π k).1 ∈ M.sureReachIter S r →
        ∃ i ≤ r, (π (k + i)).1 ∈ S := by
      intro r
      induction r with
      | zero => intro k hk; exact ⟨0, le_rfl, by simpa using hk⟩
      | succ r ih =>
        intro k hk
        by_cases hS : (π k).1 ∈ S
        · exact ⟨0, Nat.zero_le _, by simpa using hS⟩
        · have hmem : (π k).1 ∈ M.sureReachSet S := (M.mem_sureReachSet_iff S _).mpr ⟨r + 1, hk⟩
          have hspec := Classical.choose_spec (Classical.choose_spec (hex_act (π k).1 hmem hS))
          set r' := Classical.choose (hex_act (π k).1 hmem hS)
          have hr'_le : r' ≤ r := by
            by_contra hgt
            exact hspec.2.1 (r + 1) (by omega) hk
          have hstep := hπ.2 k
          have ha_eq : (π k).2 = act (π k).1 := by
            have := hstep.1
            simp only [σ, Strategy.ofMemoryless_apply, PMF.mem_support_pure_iff] at this
            have hlast : (History.ofPath π k).last = (π k).1 := by cases k <;> rfl
            rwa [hlast] at this
          rw [ha_eq] at hstep
          have hact_eq : act (π k).1 =
              Classical.choose (Classical.choose_spec (hex_act (π k).1 hmem hS)) := by
            simp [act, hmem, hS]
          rw [hact_eq] at hstep
          have hnext : (π (k + 1)).1 ∈ M.sureReachIter S r :=
            M.sureReachIter_monotone S hr'_le (hspec.2.2 hstep.2)
          obtain ⟨i, hi, hit⟩ := ih (k + 1) hnext
          exact ⟨i + 1, Nat.succ_le_succ hi, by rwa [show k + (i + 1) = k + 1 + i by omega]⟩
    have h0 : (π 0).1 ∈ M.sureReachIter S (Fintype.card Q) := by
      rw [← M.sureReachSet_eq_iter]; exact hsub hπ.1
    obtain ⟨i, _, hi⟩ := hreach_from (Fintype.card Q) 0 h0
    exact mem_reachEvent_iff.mpr ⟨i, by simpa using hi⟩

/-- `[DMS19, Lemma 27]` (sure): `d₀` is sure strongly synchronizing in `T` iff `d₀` is sure
winning for reachability `◇ (M.safeSet T)`. -/
theorem MDP.mem_winRegion_strongly_sure_iff [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .strongly .sure T ↔ M.IsSureWinningEvent d₀ (reachEvent (M.safeSet T)) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  set S := M.safeSet T
  rw [M.isSureWinningEvent_reachEvent_iff d₀ S]
  constructor
  · intro hwin
    rw [M.mem_winRegion_sure_iff] at hwin
    rcases hwin with ⟨σ, hσ⟩
    rw [isSyncSeq_strongly_iff] at hσ
    rcases hσ with ⟨N, hN⟩
    have hsuppN : (M.dist d₀ σ N).support ⊆ S := by
      intro q hq
      by_contra hnot
      obtain ⟨σ', hσ'⟩ := M.exists_strategy_dist_shift d₀ σ N
      obtain ⟨j, _, hj⟩ := escape_safeSet_exists_le M T hnot σ'
      have hge := probMass_dist_ge_single M (M.dist d₀ σ N) σ' j Tᶜ q
      rw [hσ'] at hge
      have hpos : 0 < (M.dist d₀ σ N q).toReal *
          (M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ)) :=
        mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hq) (pmf_apply_ne_top _ _))
          (div_pos (pow_pos M.minPosProb_pos _) (by exact_mod_cast Fintype.card_pos (α := Q)))
      have hsync := isPSynchronized_iff.mp (hN (N + j) (Nat.le_add_right N j))
      have hcompl := probMass_add_compl (M.dist d₀ σ (N + j)) T
      have hle : (M.dist d₀ σ N q).toReal *
          (M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ)) ≤
          probMass (M.dist d₀ σ (N + j)) Tᶜ :=
        (mul_le_mul_of_nonneg_left hj ENNReal.toReal_nonneg).trans hge
      linarith
    apply (M.isSureWinningEvent_reachEvent_iff d₀ S).mp
    rw [M.isSureWinningEvent_iff]
    refine ⟨σ, fun π hπ => mem_reachEvent_iff.mpr ⟨N, ?_⟩⟩
    apply hsuppN
    rw [MDP.dist_eq_map_last, PMF.mem_support_map_iff]
    refine ⟨History.ofPath π N, ofPath_mem_support_historyDist_of_compatible M d₀ σ π hπ N, ?_⟩
    cases N <;> rfl
  · intro hsub
    obtain ⟨actSafe, hactSafe⟩ := M.exists_memoryless_safe T
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hex_act : ∀ q ∈ M.sureReachSet S, q ∉ S →
        ∃ (r : ℕ) (a : A), q ∈ M.sureReachIter S (r + 1) ∧
          (∀ j < r + 1, q ∉ M.sureReachIter S j) ∧
          (M.delta q a).support ⊆ M.sureReachIter S r := by
      intro q hq hqS
      have hex : ∃ k, q ∈ M.sureReachIter S k := (M.mem_sureReachSet_iff S q).mp hq
      let k := Nat.find hex
      have hk : q ∈ M.sureReachIter S k := Nat.find_spec hex
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, MDP.sureReachIter_zero] at hk
        exact hqS hk
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      rw [hk_eq, MDP.sureReachIter_succ] at hk
      rcases hk with hS | hpre
      · exact absurd hS hqS
      · obtain ⟨a, ha⟩ := M.mem_pre_iff.mp hpre
        refine ⟨k - 1, a, ?_, ?_, ha⟩
        · rw [← hk_eq]; exact Nat.find_spec hex
        · intro j hj; rw [← hk_eq] at hj; exact Nat.find_min hex hj
    let act : Q → A := fun q =>
      if hS : q ∈ S then actSafe q
      else if hR : q ∈ M.sureReachSet S then
        Classical.choose (Classical.choose_spec (hex_act q hR hS))
      else a₀
    let σ : Strategy Q A := Strategy.ofMemoryless fun q => PMF.pure (act q)
    have hstep_iter : ∀ r q, q ∈ M.sureReachIter S (r + 1) →
        (M.delta q (act q)).support ⊆ M.sureReachIter S r := by
      intro r q hq
      by_cases hS : q ∈ S
      · simp only [act, hS, ↓reduceDIte]
        exact (hactSafe q hS).trans (M.sureReachIter_monotone S (Nat.zero_le r))
      · have hR : q ∈ M.sureReachSet S := (M.mem_sureReachSet_iff S q).mpr ⟨r + 1, hq⟩
        simp only [act, hS, ↓reduceDIte, hR]
        have hspec := Classical.choose_spec (Classical.choose_spec (hex_act q hR hS))
        have hr'_le : Classical.choose (hex_act q hR hS) ≤ r := by
          by_contra hgt; exact hspec.2.1 (r + 1) (by omega) hq
        exact hspec.2.2.trans (M.sureReachIter_monotone S hr'_le)
    have hdist_sub : ∀ i, (M.dist d₀ σ i).support ⊆ M.sureReachIter S (Fintype.card Q - i) := by
      intro i
      induction i with
      | zero => simpa [M.sureReachSet_eq_iter] using hsub
      | succ i ih =>
        intro q' hq'
        rw [dist_ofMemoryless_succ, PMF.mem_support_bind_iff] at hq'
        rcases hq' with ⟨q, hq, hq'⟩
        rw [PMF.mem_support_bind_iff] at hq'
        rcases hq' with ⟨a, ha, hq'⟩
        rw [PMF.mem_support_pure_iff] at ha
        subst ha
        have hqiter := ih hq
        by_cases hle : Fintype.card Q ≤ i
        · have h0 : Fintype.card Q - i = 0 := Nat.sub_eq_zero_of_le hle
          have h0' : Fintype.card Q - (i + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
          rw [h0, MDP.sureReachIter_zero] at hqiter
          rw [h0', MDP.sureReachIter_zero]
          simp only [act, hqiter, ↓reduceDIte] at hq'
          exact hactSafe q hqiter hq'
        · have heq : Fintype.card Q - i = (Fintype.card Q - (i + 1)) + 1 := by omega
          rw [heq] at hqiter
          exact hstep_iter (Fintype.card Q - (i + 1)) q hqiter hq'
    rw [M.mem_winRegion_sure_iff]
    refine ⟨σ, isSyncSeq_strongly_iff.mpr ⟨Fintype.card Q, fun i hi => isPSynchronized_iff.mpr ?_⟩⟩
    have h0 : Fintype.card Q - i = 0 := Nat.sub_eq_zero_of_le hi
    have hsupp := hdist_sub i
    rw [h0, MDP.sureReachIter_zero] at hsupp
    rw [(probMass_eq_one_iff _ _).mpr (hsupp.trans (M.safeSet_subset T))]

/-- **Theorem 3 (`theo:epsilon-always-strongly`), bullet 2**: If `d₀ ∉ ⟨⟨1⟩⟩_sure^strongly(T)`,
then for every strategy `σ`, there exist infinitely many positions `i_0 < i_1 < ...` with
`i_0 ≤ n` and `i_{j+1} - i_j ≤ n` for all `j ≥ 0` such that `M_{i_j}^σ` is not `1`-synchronized
in `T`. -/
theorem MDP.not_sure_strongly_gaps [Fintype Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (hnot : d₀ ∉ M.winRegion .strongly .sure T)
    (σ : Strategy Q A) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ idx 0 ≤ Fintype.card Q ∧
      (∀ j, idx (j + 1) - idx j ≤ Fintype.card Q) ∧
      (∀ j, ¬ IsPSynchronized 1 T (M.dist d₀ σ (idx j))) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  set S := M.safeSet T
  rw [M.mem_winRegion_strongly_sure_iff, M.isSureWinningEvent_reachEvent_iff, Set.not_subset]
    at hnot
  rcases hnot with ⟨q₀, hq₀supp, hq₀not⟩
  have hstep_out : ∀ i : ℕ, ∃ q ∈ (M.dist d₀ σ i).support, q ∉ M.sureReachSet S := by
    intro i
    induction i with
    | zero => exact ⟨q₀, by simpa using hq₀supp, hq₀not⟩
    | succ i ih =>
      rcases ih with ⟨q, hqsupp, hqnot⟩
      rw [MDP.dist_eq_map_last, PMF.mem_support_map_iff] at hqsupp
      rcases hqsupp with ⟨ρ, hρsupp, rfl⟩
      obtain ⟨a, ha⟩ := (σ ρ).support_nonempty
      have hnotpre : ρ.last ∉ M.pre (M.sureReachSet S) := fun hp =>
        hqnot ((M.sureReachSet_eq_union_pre S).symm ▸ Or.inr hp)
      rw [M.mem_pre_iff] at hnotpre
      push Not at hnotpre
      obtain ⟨q', hq'supp, hq'not⟩ := Set.not_subset.mp (hnotpre a)
      refine ⟨q', ?_, hq'not⟩
      rw [MDP.dist_eq_map_last, PMF.mem_support_map_iff]
      refine ⟨.step ρ a q', ?_, rfl⟩
      rw [MDP.historyDist_succ, PMF.mem_support_bind_iff]
      refine ⟨ρ, hρsupp, ?_⟩
      rw [PMF.mem_support_bind_iff]
      refine ⟨a, ha, ?_⟩
      rw [PMF.mem_support_map_iff]
      exact ⟨q', hq'supp, rfl⟩
  have hex_gap : ∀ i : ℕ, ∃ ℓ < Fintype.card Q, ¬ IsPSynchronized 1 T (M.dist d₀ σ (i + ℓ)) := by
    intro i
    obtain ⟨q, hqsupp, hqnotR⟩ := hstep_out i
    have hqnotS : q ∉ S := fun hS => hqnotR ((M.mem_sureReachSet_iff S q).mpr ⟨0, hS⟩)
    obtain ⟨σ', hσ'⟩ := M.exists_strategy_dist_shift d₀ σ i
    obtain ⟨ℓ, hℓlt, hℓ⟩ := escape_safeSet_exists_le M T hqnotS σ'
    refine ⟨ℓ, hℓlt, ?_⟩
    rw [isPSynchronized_iff, not_le]
    have hge := probMass_dist_ge_single M (M.dist d₀ σ i) σ' ℓ Tᶜ q
    rw [hσ'] at hge
    have hpos : 0 < (M.dist d₀ σ i q).toReal *
        (M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ)) :=
      mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hqsupp) (pmf_apply_ne_top _ _))
        (div_pos (pow_pos M.minPosProb_pos _) (by exact_mod_cast Fintype.card_pos (α := Q)))
    have hle : (M.dist d₀ σ i q).toReal *
        (M.minPosProb ^ (Fintype.card Q - 1) / (Fintype.card Q : ℝ)) ≤
        probMass (M.dist d₀ σ (i + ℓ)) Tᶜ :=
      (mul_le_mul_of_nonneg_left hℓ ENNReal.toReal_nonneg).trans hge
    linarith [probMass_add_compl (M.dist d₀ σ (i + ℓ)) T]
  let gap : ℕ → ℕ := fun i => Classical.choose (hex_gap i)
  have hgap_lt : ∀ i, gap i < Fintype.card Q := fun i => (Classical.choose_spec (hex_gap i)).1
  have hgap_sync : ∀ i, ¬ IsPSynchronized 1 T (M.dist d₀ σ (i + gap i)) := fun i =>
    (Classical.choose_spec (hex_gap i)).2
  let idx : ℕ → ℕ := Nat.rec (gap 0) (fun _ prev => (prev + 1) + gap (prev + 1))
  refine ⟨idx, ?_, ?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun j => ?_
    change idx j < (idx j + 1) + gap (idx j + 1)
    omega
  · exact le_of_lt (hgap_lt 0)
  · intro j
    change (idx j + 1) + gap (idx j + 1) - idx j ≤ Fintype.card Q
    have := hgap_lt (idx j + 1)
    omega
  · intro j
    cases j with
    | zero => simpa [idx] using hgap_sync 0
    | succ j => exact hgap_sync (idx j + 1)

private theorem not_almostSureReach_safeSet_bound_le [Fintype Q] [Nonempty Q]
    [Fintype A] [Nonempty A] (M : MDP Q A) (d₀ : PMF Q) (T : Set Q)
    (hnot : ¬ M.IsAlmostSureWinningEvent d₀ (reachEvent (M.safeSet T))) (σ : Strategy Q A) :
    let n := Fintype.card Q
    let εs := minPosDistProb d₀ * M.minPosProb ^ (2 * n) / (n : ℝ) ^ 2
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ idx 0 ≤ n ∧ (∀ j, idx (j + 1) - idx j ≤ n) ∧
      (∀ j, probMass (M.dist d₀ σ (idx j)) T ≤ 1 - εs) := by
  classical
  set n := Fintype.card Q
  set S := M.safeSet T
  set εs := minPosDistProb d₀ * M.minPosProb ^ (2 * n) / (n : ℝ) ^ 2
  have hn_pos : 0 < n := Fintype.card_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hex_gap : ∀ i : ℕ, ∃ ℓ < n, probMass (M.dist d₀ σ (i + ℓ)) T ≤ 1 - εs := by
    intro i
    have hlem1 := M.not_almostSureReach_probMass_le d₀ S hnot σ i
    have hcomplS : minPosDistProb d₀ * M.minPosProb ^ n ≤ probMass (M.dist d₀ σ i) Sᶜ := by
      linarith [probMass_add_compl (M.dist d₀ σ i) S]
    have hex_q : ∃ q ∈ Sᶜ, minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ) ≤
        (M.dist d₀ σ i q).toReal := by
      by_contra hall
      push Not at hall
      rw [probMass_eq_sum] at hcomplS
      have hlt : ∑ q : Q, (if q ∈ Sᶜ then (M.dist d₀ σ i q).toReal else 0) <
          ∑ _q : Q, minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ => ?_
        split_ifs with hq
        · exact hall q hq
        · exact div_pos (mul_pos (minPosDistProb_pos d₀) (pow_pos M.minPosProb_pos n)) hnR_pos
      have hconst : ∑ _q : Q, minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ) =
          minPosDistProb d₀ * M.minPosProb ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (n : ℝ) * (minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ)) = _
        field_simp [ne_of_gt hnR_pos]
      linarith
    rcases hex_q with ⟨q, hqnotS, hqmass⟩
    obtain ⟨σ', hσ'⟩ := M.exists_strategy_dist_shift d₀ σ i
    obtain ⟨ℓ, hℓlt, hℓ⟩ := escape_safeSet_exists_le M T hqnotS σ'
    refine ⟨ℓ, hℓlt, ?_⟩
    have hge := probMass_dist_ge_single M (M.dist d₀ σ i) σ' ℓ Tᶜ q
    rw [hσ'] at hge
    have hpow : M.minPosProb ^ n ≤ M.minPosProb ^ (n - 1) :=
      pow_le_pow_of_le_one (le_of_lt M.minPosProb_pos) M.minPosProb_le_one (Nat.sub_le n 1)
    have hle : εs ≤ probMass (M.dist d₀ σ (i + ℓ)) Tᶜ := by
      calc εs
          = (minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ)) * (M.minPosProb ^ n / (n : ℝ)) := by
            simp only [εs, two_mul, pow_add, sq]; ring
        _ ≤ (M.dist d₀ σ i q).toReal * (M.minPosProb ^ (n - 1) / (n : ℝ)) :=
            mul_le_mul hqmass (div_le_div_of_nonneg_right hpow (le_of_lt hnR_pos))
              (div_nonneg (pow_nonneg (le_of_lt M.minPosProb_pos) _) (le_of_lt hnR_pos))
              ENNReal.toReal_nonneg
        _ ≤ (M.dist d₀ σ i q).toReal * probMass (M.dist (PMF.pure q) σ' ℓ) Tᶜ :=
            mul_le_mul_of_nonneg_left hℓ ENNReal.toReal_nonneg
        _ ≤ probMass (M.dist d₀ σ (i + ℓ)) Tᶜ := hge
    linarith [probMass_add_compl (M.dist d₀ σ (i + ℓ)) T]
  let gap : ℕ → ℕ := fun i => Classical.choose (hex_gap i)
  have hgap_lt : ∀ i, gap i < n := fun i => (Classical.choose_spec (hex_gap i)).1
  have hgap_bd : ∀ i, probMass (M.dist d₀ σ (i + gap i)) T ≤ 1 - εs := fun i =>
    (Classical.choose_spec (hex_gap i)).2
  let idx : ℕ → ℕ := Nat.rec (gap 0) (fun _ prev => (prev + 1) + gap (prev + 1))
  refine ⟨idx, strictMono_nat_of_lt_succ fun j => by
      change idx j < (idx j + 1) + gap (idx j + 1); omega,
    le_of_lt (hgap_lt 0), fun j => by
      change (idx j + 1) + gap (idx j + 1) - idx j ≤ n; have := hgap_lt (idx j + 1); omega,
    fun j => by
      cases j with | zero => simpa [idx] using hgap_bd 0 | succ j => exact hgap_bd (idx j + 1)⟩

private theorem winAlmost_strongly_of_almostSureReach
    [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q)
    (hAS : M.IsAlmostSureWinningEvent d₀ (reachEvent (M.safeSet T))) :
    d₀ ∈ M.winRegion .strongly .almost T := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  set S := M.safeSet T
  have hsupp := (M.isAlmostSureWinning_reachEvent_iff d₀ S).mp hAS
  obtain ⟨actR, _, hactR_decay⟩ := M.exists_memoryless_almostSureReach_uniform S
  obtain ⟨actSafe, hactSafe⟩ := M.exists_memoryless_safe T
  let act : Q → A := fun q => if q ∈ S then actSafe q else actR q
  let σ : Strategy Q A := Strategy.ofMemoryless fun q => PMF.pure (act q)
  let σR : Strategy Q A := Strategy.ofMemoryless fun q => PMF.pure (actR q)
  have hcouple : ∀ m ρ, ρ.allStatesIn Sᶜ → M.historyDist d₀ σ m ρ = M.historyDist d₀ σR m ρ := by
    intro m
    induction m with
    | zero => intro ρ _; simp [MDP.historyDist_zero]
    | succ m ih =>
      intro ρ hall
      cases ρ with
      | start _ => rw [historyDist_succ_start, historyDist_succ_start]
      | step ρ₀ a q' =>
        rw [History.allStatesIn_step] at hall
        rw [historyDist_step_apply, historyDist_step_apply, ih ρ₀ hall.1]
        have hlast_not : ρ₀.last ∉ S := by
          cases ρ₀ with
          | start q => exact (History.allStatesIn_start Sᶜ q).mp hall.1
          | step _ _ q => exact ((History.allStatesIn_step Sᶜ _ _ _).mp hall.1).2
        simp [σ, σR, Strategy.ofMemoryless_apply, act, hlast_not]
  have hstay_S : ∀ m ρ, ρ ∈ (M.historyDist d₀ σ m).support → ρ.last ∉ S → ρ.allStatesIn Sᶜ := by
    intro m
    induction m with
    | zero =>
      intro ρ hρ hnot
      rw [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ
      rcases hρ with ⟨q, _, rfl⟩
      exact (History.allStatesIn_start Sᶜ q).mpr hnot
    | succ m ih =>
      intro ρ hρ hnot
      rw [MDP.historyDist_succ, PMF.mem_support_bind_iff] at hρ
      rcases hρ with ⟨ρ₀, hρ₀, hρ⟩
      rw [PMF.mem_support_bind_iff] at hρ
      rcases hρ with ⟨a, ha, hρ⟩
      rw [PMF.mem_support_map_iff] at hρ
      rcases hρ with ⟨q', hq', rfl⟩
      rw [History.allStatesIn_step]
      refine ⟨ih ρ₀ hρ₀ fun hS => ?_, hnot⟩
      simp only [σ, Strategy.ofMemoryless_apply, PMF.mem_support_pure_iff, act, hS,
        ↓reduceIte] at ha
      subst ha
      exact hnot (hactSafe ρ₀.last hS hq')
  have hdecay : ∀ L : ℕ,
      probMass (M.dist d₀ σ (L * Fintype.card Q)) Sᶜ ≤ (1 - M.minPosProb ^ Fintype.card Q) ^ L := by
    intro L
    have hle_all : probMass (M.dist d₀ σ (L * Fintype.card Q)) Sᶜ ≤
        probMass (M.historyDist d₀ σR (L * Fintype.card Q)) {ρ | ρ.allStatesIn Sᶜ} := by
      rw [MDP.dist_eq_map_last, probMass_map]
      have h1 := probMass_le_of_history_implication M d₀ σ (L * Fintype.card Q)
        (fun ρ => ρ.last ∈ Sᶜ) (fun ρ => ρ.allStatesIn Sᶜ) (fun ρ hρ hnot => hstay_S _ ρ hρ hnot)
      refine h1.trans (le_of_eq ?_)
      rw [probMass_eq_toOuterMeasure, probMass_eq_toOuterMeasure]
      congr 1
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun ρ => ?_
      by_cases hall : ρ.allStatesIn Sᶜ
      · rw [Set.indicator_of_mem hall, Set.indicator_of_mem hall, hcouple _ ρ hall]
      · rw [Set.indicator_of_notMem hall, Set.indicator_of_notMem hall]
    refine hle_all.trans ?_
    rw [historyDist_eq_bind_pure, probMass_bind]
    calc ∑ q : Q, (d₀ q).toReal *
            probMass (M.historyDist (PMF.pure q) σR (L * Fintype.card Q)) {ρ | ρ.allStatesIn Sᶜ}
        ≤ ∑ q : Q, (d₀ q).toReal * (1 - M.minPosProb ^ Fintype.card Q) ^ L := by
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hq : q ∈ d₀.support
          · exact mul_le_mul_of_nonneg_left (hactR_decay L q (hsupp hq)) ENNReal.toReal_nonneg
          · rw [PMF.mem_support_iff, not_not] at hq; simp [hq]
      _ = (∑ q : Q, (d₀ q).toReal) * (1 - M.minPosProb ^ Fintype.card Q) ^ L :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - M.minPosProb ^ Fintype.card Q) ^ L := by
          have h1 : ∑ q : Q, (d₀ q).toReal = 1 := by
            have := probMass_univ d₀; rw [probMass_eq_sum] at this; simpa using this
          rw [h1, one_mul]
  have hmono_S : Monotone fun i => probMass (M.dist d₀ σ i) S :=
    monotone_nat_of_le_succ fun i => by
      rw [dist_ofMemoryless_succ, probMass_bind, probMass_eq_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      split_ifs with hqS
      · have h1 : probMass ((PMF.pure (act q)).bind fun a => M.delta q a) S = 1 := by
          rw [PMF.pure_bind, probMass_eq_one_iff]
          simpa [act, hqS] using hactSafe q hqS
        rw [h1, mul_one]
      · exact mul_nonneg ENNReal.toReal_nonneg (probMass_nonneg _ _)
  rw [M.mem_winRegion_almost_iff]
  refine ⟨σ, fun ε hε => isSyncSeq_strongly_iff.mpr ?_⟩
  have hc_nn : 0 ≤ 1 - M.minPosProb ^ Fintype.card Q := by
    linarith [pow_le_one₀ (le_of_lt M.minPosProb_pos) M.minPosProb_le_one (n := Fintype.card Q)]
  have hc_lt : 1 - M.minPosProb ^ Fintype.card Q < 1 := by
    linarith [pow_pos M.minPosProb_pos (Fintype.card Q)]
  obtain ⟨L, hL⟩ := exists_pow_le hc_nn hc_lt hε
  refine ⟨L * Fintype.card Q, fun i hi => isPSynchronized_iff.mpr ?_⟩
  have h1 := hdecay L
  have h2 : 1 - ε ≤ probMass (M.dist d₀ σ (L * Fintype.card Q)) S := by
    linarith [probMass_add_compl (M.dist d₀ σ (L * Fintype.card Q)) S]
  exact (h2.trans (hmono_S hi)).trans (probMass_mono _ (M.safeSet_subset T))

/-- `[DMS19, Lemma 27 & Corollary 28]`: Limit-sure strongly synchronizing coincides with
almost-sure reachability of `M.safeSet T`. -/
theorem MDP.mem_winRegion_strongly_limit_iff [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .strongly .limit T ↔
      M.IsAlmostSureWinningEvent d₀ (reachEvent (M.safeSet T)) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  constructor
  · intro hlim
    by_contra hnot
    let n := Fintype.card Q
    let εs := minPosDistProb d₀ * M.minPosProb ^ (2 * n) / (n : ℝ) ^ 2
    have hεs_pos : 0 < εs := div_pos
      (mul_pos (minPosDistProb_pos d₀) (pow_pos M.minPosProb_pos _))
      (pow_pos (by exact_mod_cast Fintype.card_pos (α := Q)) 2)
    rw [M.mem_winRegion_limit_iff] at hlim
    obtain ⟨σ, hσ⟩ := hlim (εs / 2) (by linarith)
    rw [isSyncSeq_strongly_iff] at hσ
    rcases hσ with ⟨N, hN⟩
    obtain ⟨idx, hstrict, _, _, hbd⟩ := not_almostSureReach_safeSet_bound_le M d₀ T hnot σ
    have hidx_ge : N ≤ idx N := hstrict.id_le N
    have hsync := isPSynchronized_iff.mp (hN (idx N) hidx_ge)
    have hle := hbd N
    linarith
  · intro hAS
    exact M.winRegion_almost_subset_limit .strongly T
      (winAlmost_strongly_of_almostSureReach M d₀ T hAS)

/-- `[DMS19, Corollary 28]`: The limit-sure and almost-sure strongly synchronizing winning regions
coincide: `⟨⟨1⟩⟩_limit^strongly(T) = ⟨⟨1⟩⟩_almost^strongly(T)`. -/
theorem MDP.winRegion_strongly_limit_eq_almost [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    M.winRegion .strongly .limit T = M.winRegion .strongly .almost T :=
  Set.Subset.antisymm
    (fun d₀ hd₀ =>
      winAlmost_strongly_of_almostSureReach M d₀ T
        ((M.mem_winRegion_strongly_limit_iff d₀ T).mp hd₀))
    (M.winRegion_almost_subset_limit .strongly T)

/-- `[DMS19, Lemma 27]` (almost-sure): `d₀` is almost-sure strongly synchronizing in `T` iff `d₀`
is almost-sure winning for reachability `◇ (M.safeSet T)`. -/
theorem MDP.mem_winRegion_strongly_almost_iff [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .strongly .almost T ↔
      M.IsAlmostSureWinningEvent d₀ (reachEvent (M.safeSet T)) := by
  rw [← M.winRegion_strongly_limit_eq_almost T]
  exact M.mem_winRegion_strongly_limit_iff d₀ T

/-- **Theorem 3 (`theo:epsilon-always-strongly`), bullet 3 (non-strict `≤`, all `n ≥ 1`)**:
If `d₀ ∉ ⟨⟨1⟩⟩_almost^strongly(T)`, then for every strategy `σ`, there exist infinitely many
positions `i_0 < i_1 < ...` with `i_0 ≤ n` and `i_{j+1} - i_j ≤ n` for all `j ≥ 0` such that
`M_{i_j}^σ(T) ≤ 1 - ε_s` where `ε_s = α₀ · α^(2n) / n^2` (matching `main.tex` L1558). -/
theorem MDP.not_almost_strongly_bound_le [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (hnot : d₀ ∉ M.winRegion .strongly .almost T)
    (σ : Strategy Q A) :
    let n := Fintype.card Q
    let εs := minPosDistProb d₀ * M.minPosProb ^ (2 * n) / (n : ℝ) ^ 2
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ idx 0 ≤ n ∧ (∀ j, idx (j + 1) - idx j ≤ n) ∧
      (∀ j, probMass (M.dist d₀ σ (idx j)) T ≤ 1 - εs) := by
  rw [M.mem_winRegion_strongly_almost_iff] at hnot
  exact not_almostSureReach_safeSet_bound_le M d₀ T hnot σ

/-- **Theorem 3 (`theo:epsilon-always-strongly`), bullet 3 (strict `<`, all `n ≥ 2`)**:
If `|Q| ≥ 2` and `d₀ ∉ ⟨⟨1⟩⟩_almost^strongly(T)`, then for every strategy `σ`, there exist
infinitely many positions `i_0 < i_1 < ...` with `i_0 ≤ n` and `i_{j+1} - i_j ≤ n` for all `j ≥ 0`
such that `M_{i_j}^σ` is not `(1 - ε_s)`-synchronized in `T`, i.e. `M_{i_j}^σ(T) < 1 - ε_s`. -/
theorem MDP.not_almost_strongly_bound_lt [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (hn2 : 2 ≤ Fintype.card Q)
    (hnot : d₀ ∉ M.winRegion .strongly .almost T) (σ : Strategy Q A) :
    let n := Fintype.card Q
    let εs := minPosDistProb d₀ * M.minPosProb ^ (2 * n) / (n : ℝ) ^ 2
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ idx 0 ≤ n ∧ (∀ j, idx (j + 1) - idx j ≤ n) ∧
      (∀ j, ¬ IsPSynchronized (1 - εs) T (M.dist d₀ σ (idx j))) := by
  classical
  rw [M.mem_winRegion_strongly_almost_iff] at hnot
  set n := Fintype.card Q
  set S := M.safeSet T
  set εs := minPosDistProb d₀ * M.minPosProb ^ (2 * n) / (n : ℝ) ^ 2
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hex_gap : ∀ i : ℕ, ∃ ℓ < n, ¬ IsPSynchronized (1 - εs) T (M.dist d₀ σ (i + ℓ)) := by
    intro i
    have hlem1 := M.not_almostSureReach_probMass_le d₀ S hnot σ i
    have hcomplS : minPosDistProb d₀ * M.minPosProb ^ n ≤ probMass (M.dist d₀ σ i) Sᶜ := by
      linarith [probMass_add_compl (M.dist d₀ σ i) S]
    have hbase_pos : 0 < minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ) :=
      div_pos (mul_pos (minPosDistProb_pos d₀) (pow_pos M.minPosProb_pos n)) hnR_pos
    have hex_q : ∃ q ∈ Sᶜ, minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ) ≤
        (M.dist d₀ σ i q).toReal := by
      by_contra hall
      push Not at hall
      rw [probMass_eq_sum] at hcomplS
      have hlt : ∑ q : Q, (if q ∈ Sᶜ then (M.dist d₀ σ i q).toReal else 0) <
          ∑ _q : Q, minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ => ?_
        split_ifs with hq
        · exact hall q hq
        · exact hbase_pos
      have hconst : ∑ _q : Q, minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ) =
          minPosDistProb d₀ * M.minPosProb ^ n := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (n : ℝ) * (minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ)) = _
        field_simp [ne_of_gt hnR_pos]
      linarith
    rcases hex_q with ⟨q, hqnotS, hqmass⟩
    have hqpos : 0 < (M.dist d₀ σ i q).toReal := lt_of_lt_of_le hbase_pos hqmass
    obtain ⟨σ', hσ'⟩ := M.exists_strategy_dist_shift d₀ σ i
    obtain ⟨ℓ, hℓlt, hℓ⟩ := escape_safeSet_exists_lt M T hn2 hqnotS σ'
    refine ⟨ℓ, hℓlt, ?_⟩
    rw [isPSynchronized_iff, not_le]
    have hge := probMass_dist_ge_single M (M.dist d₀ σ i) σ' ℓ Tᶜ q
    rw [hσ'] at hge
    have hlt : εs < probMass (M.dist d₀ σ (i + ℓ)) Tᶜ := by
      calc εs
          = (minPosDistProb d₀ * M.minPosProb ^ n / (n : ℝ)) * (M.minPosProb ^ n / (n : ℝ)) := by
            simp only [εs, two_mul, pow_add, sq]; ring
        _ ≤ (M.dist d₀ σ i q).toReal * (M.minPosProb ^ n / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hqmass
              (div_nonneg (pow_nonneg (le_of_lt M.minPosProb_pos) _) (le_of_lt hnR_pos))
        _ < (M.dist d₀ σ i q).toReal * probMass (M.dist (PMF.pure q) σ' ℓ) Tᶜ :=
            mul_lt_mul_of_pos_left hℓ hqpos
        _ ≤ probMass (M.dist d₀ σ (i + ℓ)) Tᶜ := hge
    linarith [probMass_add_compl (M.dist d₀ σ (i + ℓ)) T]
  let gap : ℕ → ℕ := fun i => Classical.choose (hex_gap i)
  have hgap_lt : ∀ i, gap i < n := fun i => (Classical.choose_spec (hex_gap i)).1
  have hgap_bd : ∀ i, ¬ IsPSynchronized (1 - εs) T (M.dist d₀ σ (i + gap i)) := fun i =>
    (Classical.choose_spec (hex_gap i)).2
  let idx : ℕ → ℕ := Nat.rec (gap 0) (fun _ prev => (prev + 1) + gap (prev + 1))
  refine ⟨idx, strictMono_nat_of_lt_succ fun j => by
      change idx j < (idx j + 1) + gap (idx j + 1); omega,
    le_of_lt (hgap_lt 0), fun j => by
      change (idx j + 1) + gap (idx j + 1) - idx j ≤ n; have := hgap_lt (idx j + 1); omega,
    fun j => by
      cases j with | zero => simpa [idx] using hgap_bd 0 | succ j => exact hgap_bd (idx j + 1)⟩

end StronglySync

section Theorem3Counterexample

/-- **Disproof of the literal strict `<` reading of Theorem 3 (`theo:epsilon-always-strongly`,
bullets 1 & 3) at `n = 1`**: on the 1-state MDP `Q = Unit`, `A = Unit`, `d₀ = PMF.pure ()`,
`T = ∅`, we have `d₀ ∉ ⟨⟨1⟩⟩_sure^always(∅)` and `d₀ ∉ ⟨⟨1⟩⟩_almost^strongly(∅)`, yet
`ε_a = ε_s = 1`, so `1 - ε_a = 1 - ε_s = 0` and every distribution `M_i^σ` is trivially
`0`-synchronized in `∅`. Thus the literal strict `<` conclusion fails when `n = 1` (while the
non-strict `≤` bound holds for all `n ≥ 1` and the strict `<` bound holds for all `n ≥ 2`). -/
theorem theo3_strict_counterexample_card_one :
    ∃ (M : MDP Unit Unit) (d₀ : PMF Unit) (T : Set Unit) (σ : Strategy Unit Unit),
      d₀ ∉ M.winRegion .always .sure T ∧
      d₀ ∉ M.winRegion .strongly .almost T ∧
      (∀ i : ℕ, IsPSynchronized
        (1 - minPosDistProb d₀ * M.minPosProb ^ Fintype.card Unit / (Fintype.card Unit : ℝ))
        T (M.dist d₀ σ i)) ∧
      (∀ i : ℕ, IsPSynchronized
        (1 - minPosDistProb d₀ * M.minPosProb ^ (2 * Fintype.card Unit) /
          (Fintype.card Unit : ℝ) ^ 2)
        T (M.dist d₀ σ i)) := by
  let M : MDP Unit Unit := ⟨fun _ _ => PMF.pure ()⟩
  let d₀ : PMF Unit := PMF.pure ()
  let T : Set Unit := ∅
  let σ : Strategy Unit Unit := Strategy.ofPure fun _ => ()
  have hα : M.minPosProb = 1 := by
    apply le_antisymm M.minPosProb_le_one
    refine M.le_minPosProb fun _ _ q' _ => ?_
    obtain rfl : q' = () := Subsingleton.elim q' ()
    simp [M]
  have hα₀ : minPosDistProb d₀ = 1 := by
    apply le_antisymm (minPosDistProb_le_one d₀)
    refine le_minPosDistProb d₀ fun q _ => ?_
    obtain rfl : q = () := Subsingleton.elim q ()
    simp [d₀]
  have hnot_alw : d₀ ∉ M.winRegion .always .sure T := by
    rw [M.mem_winRegion_always_sure_iff]
    intro hsub
    have h0 := M.safeSet_subset T (hsub (show () ∈ d₀.support by simp [d₀]))
    exact h0
  have hnot_str : d₀ ∉ M.winRegion .strongly .almost T := by
    rw [M.mem_winRegion_almost_iff]
    rintro ⟨τ, hτ⟩
    have h1 := isSyncSeq_strongly_iff.mp (hτ (1 / 2) (by norm_num))
    rcases h1 with ⟨N, hN⟩
    have hsync := isPSynchronized_iff.mp (hN N le_rfl)
    simp [T] at hsync
    linarith
  refine ⟨M, d₀, T, σ, hnot_alw, hnot_str, fun i => ?_, fun i => ?_⟩
  · rw [isPSynchronized_iff, hα, hα₀]
    simp [T]
  · rw [isPSynchronized_iff, hα, hα₀]
    simp [T]

end Theorem3Counterexample

end Papers.arxiv_2204_12814

