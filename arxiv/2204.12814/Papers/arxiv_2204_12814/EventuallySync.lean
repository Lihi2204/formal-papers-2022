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

public import Papers.arxiv_2204_12814.ReachabilityAndEC

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Eventually Synchronizing Markov Decision Processes

This module formalizes Section 3 of Doyen and van den Bogaard (`arXiv:2204.12814`):

* Sure eventually synchronizing characterization (`[DMS19, Lemma 7]`), **Lemma 3**
  (`lem:sure-eventually`), and **Remark 1** (`rem:sure-eventually-support`).
* Limit-sure eventually synchronizing characterizations (`[DMS19, Lemma 11]` and
  `[DMS19, Lemma 12]`), **Theorem 1** (`theo:epsilon-eventually`), and **Remark 2**
  (`rem:epsilon-eventually-support`).
* Almost-sure eventually synchronizing decomposition
  `⟨⟨1⟩⟩_almost^event = ⟨⟨1⟩⟩_sure^event ∪ ⟨⟨1⟩⟩_almost^weakly` (Section 3.3).

## Main results

* `MDP.mem_winRegion_event_sure_iff`: `d₀ ∈ ⟨⟨1⟩⟩_sure^event(T) ↔ ∃ k, Supp(d₀) ⊆ Pre^k(T)`.
* `MDP.not_sure_event_bound` (**Lemma 3**): `d₀ ∉ ⟨⟨1⟩⟩_sure^event(T) → M_i^σ(T) ≤ 1 - α₀ · α^i`.
* `MDP.not_sure_event_bound_of_state` (**Remark 1**): single-state variant with `α'₀ = d₀(q₀)`.
* `MDP.winRegion_event_limit_eq_union_pre` (`[DMS19, Lemma 11]`):
  `⟨⟨1⟩⟩_limit^event(T) = ⟨⟨1⟩⟩_sure^event(T) ∪ ⟨⟨1⟩⟩_limit^event(Pre^k(T))`.
* `MDP.mem_winRegion_event_limit_iff_trackCounter` (`[DMS19, Lemma 12]`): tracking-counter
  reduction for `R = Pre^r(R)`.
* `MDP.not_limit_event_bound` (**Theorem 1**):
  `d₀ ∉ ⟨⟨1⟩⟩_limit^event(T) → M_i^σ(T) ≤ 1 - ε_e`.
* `MDP.not_limit_event_bound_of_subset` (**Remark 2**): subset-support variant of Theorem 1.
* `MDP.winRegion_event_almost_eq`:
  `⟨⟨1⟩⟩_almost^event(T) = ⟨⟨1⟩⟩_sure^event(T) ∪ ⟨⟨1⟩⟩_almost^weakly(T)`.
-/

open Filter
open scoped ENNReal

public section

namespace Papers.arxiv_2204_12814

section PreEscapeAndCountdown

variable {Q A : Type*}

private theorem probMass_dist_one_compl_pre_ge [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d : PMF Q) (σ : Strategy Q A) (U : Set Q) :
    probMass d (M.pre U)ᶜ * M.minPosProb ≤ probMass (M.dist d σ 1) Uᶜ := by
  classical
  have hdist1 : M.dist d σ 1 = d.bind fun q => (σ (.start q)).bind fun a => M.delta q a := by
    rw [MDP.dist_eq_map_last, MDP.historyDist_succ, MDP.historyDist_zero, PMF.bind_map,
      PMF.map_bind]
    congr 1
    funext q
    dsimp only [Function.comp_apply]
    rw [PMF.map_bind]
    congr 1
    funext a
    rw [PMF.map_comp]
    exact PMF.map_id (M.delta q a)
  rw [hdist1, probMass_bind, probMass_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  by_cases hq : q ∈ (M.pre U)ᶜ
  · simp only [hq, ↓reduceIte]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [probMass_bind]
    have hsum1 : ∑ a : A, (σ (.start q) a).toReal = 1 := by
      have := probMass_univ (σ (.start q))
      rw [probMass_eq_sum] at this
      simpa using this
    calc M.minPosProb = ∑ a : A, (σ (.start q) a).toReal * M.minPosProb := by
          rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ a : A, (σ (.start q) a).toReal * probMass (M.delta q a) Uᶜ := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hnot : ¬ (M.delta q a).support ⊆ U := fun hsub =>
            hq (M.mem_pre_iff.mpr ⟨a, hsub⟩)
          rw [Set.not_subset] at hnot
          rcases hnot with ⟨q', hq'supp, hq'notU⟩
          calc M.minPosProb ≤ (M.delta q a q').toReal := M.minPosProb_le_of_mem_support hq'supp
            _ = probMass (M.delta q a) {q'} := (probMass_singleton _ _).symm
            _ ≤ probMass (M.delta q a) Uᶜ :=
                probMass_mono _ (Set.singleton_subset_iff.mpr hq'notU)
  · simp only [hq, ↓reduceIte, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (probMass_nonneg _ _)

/-- Across `k` steps, probability mass outside `Pre^k(T)` leaves at least `α^k` of its mass outside
`T` under every strategy. -/
theorem MDP.probMass_compl_pre_iter_le [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d : PMF Q) (σ : Strategy Q A) (T : Set Q) (k : ℕ) :
    probMass d ((M.pre^[k]) T)ᶜ * M.minPosProb ^ k ≤ probMass (M.dist d σ k) Tᶜ := by
  induction k generalizing d σ with
  | zero => simp
  | succ k ih =>
    obtain ⟨σ', hσ'⟩ := M.exists_strategy_dist_shift d σ 1
    have hstep1 : M.dist (M.dist d σ 1) σ' k = M.dist d σ (k + 1) := by
      simpa [Nat.add_comm] using hσ' k
    rw [← hstep1, Function.iterate_succ_apply']
    have h1 := probMass_dist_one_compl_pre_ge M d σ ((M.pre^[k]) T)
    have h2 := ih (M.dist d σ 1) σ'
    calc probMass d (M.pre ((M.pre^[k]) T))ᶜ * M.minPosProb ^ (k + 1)
        = (probMass d (M.pre ((M.pre^[k]) T))ᶜ * M.minPosProb) * M.minPosProb ^ k := by
          rw [pow_succ']; ring
      _ ≤ probMass (M.dist d σ 1) ((M.pre^[k]) T)ᶜ * M.minPosProb ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt M.minPosProb_pos) k)
      _ ≤ probMass (M.dist (M.dist d σ 1) σ' k) Tᶜ := h2

/-- Shifted version of `probMass_compl_pre_iter_le`: mass outside `Pre^k(T)` at step `i` forces
mass at least `α^k` times as large outside `T` at step `i + k`. -/
theorem MDP.probMass_dist_add_compl_ge [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (σ : Strategy Q A) (T : Set Q) (i k : ℕ) :
    probMass (M.dist d₀ σ i) ((M.pre^[k]) T)ᶜ * M.minPosProb ^ k ≤
      probMass (M.dist d₀ σ (i + k)) Tᶜ := by
  obtain ⟨σ', hσ'⟩ := M.exists_strategy_dist_shift d₀ σ i
  rw [← hσ' k]
  exact M.probMass_compl_pre_iter_le (M.dist d₀ σ i) σ' T k

/-- Deterministic `k`-step `Pre`-countdown Markov strategy: preserves any mass starting in
`Pre^k(T)` into `T` after `k` steps. -/
theorem MDP.exists_markov_pre_countdown [Nonempty A]
    (M : MDP Q A) (T : Set Q) (k : ℕ) :
    ∃ f : ℕ → Q → PMF A, ∀ d : PMF Q,
      probMass d ((M.pre^[k]) T) ≤ probMass (M.dist d (Strategy.ofMarkov f) k) T := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let stepAct : ℕ → Q → A := fun j q =>
    if hq : q ∈ M.pre ((M.pre^[j]) T) then Classical.choose (M.mem_pre_iff.mp hq) else a₀
  have hstepAct : ∀ j q, q ∈ M.pre ((M.pre^[j]) T) →
      (M.delta q (stepAct j q)).support ⊆ (M.pre^[j]) T := by
    intro j q hq
    simpa [stepAct, hq] using Classical.choose_spec (M.mem_pre_iff.mp hq)
  let f : ℕ → Q → PMF A := fun t q => PMF.pure (stepAct (k - 1 - t) q)
  refine ⟨f, fun d => ?_⟩
  have haux : ∀ m ≤ k,
      probMass d ((M.pre^[k]) T) ≤
        probMass (M.dist d (Strategy.ofMarkov f) m) ((M.pre^[k - m]) T) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hsub_eq : k - m = (k - (m + 1)) + 1 := by omega
      have hsub_eq2 : k - 1 - m = k - (m + 1) := by omega
      have hle_prev := ihm hm_le
      rw [M.dist_ofMarkov_succ]
      have hstep : probMass (M.dist d (Strategy.ofMarkov f) m) ((M.pre^[k - m]) T) ≤
          probMass ((M.dist d (Strategy.ofMarkov f) m).bind fun q =>
            (f m q).bind fun a => M.delta q a) ((M.pre^[k - (m + 1)]) T) := by
        rw [probMass_eq_toOuterMeasure, probMass_eq_toOuterMeasure]
        refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) ?_
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_bind_apply]
        refine tsum_le_tsum fun q => ?_
        by_cases hq : q ∈ (M.pre^[k - m]) T
        · rw [Set.indicator_of_mem hq]
          have hq' : q ∈ M.pre ((M.pre^[k - (m + 1)]) T) := by
            rwa [hsub_eq, Function.iterate_succ_apply'] at hq
          have hsupp : (M.delta q (stepAct (k - 1 - m) q)).support ⊆ (M.pre^[k - (m + 1)]) T := by
            rw [hsub_eq2]
            exact hstepAct (k - (m + 1)) q hq'
          have h1 : ((f m q).bind fun a => M.delta q a).toOuterMeasure ((M.pre^[k - (m + 1)]) T) =
              1 := by
            have hpm : probMass ((f m q).bind fun a => M.delta q a) ((M.pre^[k - (m + 1)]) T) =
                1 := by
              rw [probMass_eq_one_iff]
              simpa [f, PMF.pure_bind] using hsupp
            rw [probMass_eq_toOuterMeasure] at hpm
            exact (ENNReal.toReal_eq_one_iff _).mp hpm
          rw [h1, mul_one]
        · rw [Set.indicator_of_notMem hq]
          exact zero_le
      exact hle_prev.trans hstep
  simpa using haux k le_rfl

/-- `[DMS19, Lemma 7]`: Characterization of sure eventually synchronizing via `Pre^k(T)`. -/
theorem MDP.mem_winRegion_event_sure_iff [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) :
    d₀ ∈ M.winRegion .event .sure T ↔ ∃ k : ℕ, d₀.support ⊆ (M.pre^[k]) T := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  rw [M.mem_winRegion_sure_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [isSyncSeq_event_iff] at hσ
    rcases hσ with ⟨k, hk⟩
    rw [isPSynchronized_iff] at hk
    have h1 : probMass (M.dist d₀ σ k) T = 1 := le_antisymm (probMass_le_one _ _) hk
    have h0 : probMass (M.dist d₀ σ k) Tᶜ = 0 := by linarith [probMass_add_compl (M.dist d₀ σ k) T]
    have hle := M.probMass_compl_pre_iter_le d₀ σ T k
    rw [h0] at hle
    have hpos : 0 < M.minPosProb ^ k := pow_pos M.minPosProb_pos k
    have hc0 : probMass d₀ ((M.pre^[k]) T)ᶜ = 0 := by
      nlinarith [probMass_nonneg d₀ ((M.pre^[k]) T)ᶜ]
    have h1d : probMass d₀ ((M.pre^[k]) T) = 1 := by
      linarith [probMass_add_compl d₀ ((M.pre^[k]) T)]
    exact ⟨k, (probMass_eq_one_iff d₀ ((M.pre^[k]) T)).mp h1d⟩
  · rintro ⟨k, hsub⟩
    obtain ⟨f, hf⟩ := M.exists_markov_pre_countdown T k
    refine ⟨Strategy.ofMarkov f, isSyncSeq_event_iff.mpr ⟨k, isPSynchronized_iff.mpr ?_⟩⟩
    have h1 : probMass d₀ ((M.pre^[k]) T) = 1 := (probMass_eq_one_iff d₀ _).mpr hsub
    linarith [hf d₀]

/-- **Lemma 3 (`lem:sure-eventually`)**: If `d₀` is not sure eventually synchronizing in `T`, then
for every strategy `σ` and step `i ≥ 0`, `M_i^σ(T) ≤ 1 - α₀ · α^i`. -/
theorem MDP.not_sure_event_bound [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (hnot : d₀ ∉ M.winRegion .event .sure T)
    (σ : Strategy Q A) (i : ℕ) :
    probMass (M.dist d₀ σ i) T ≤ 1 - minPosDistProb d₀ * M.minPosProb ^ i := by
  rw [M.mem_winRegion_event_sure_iff] at hnot
  push Not at hnot
  have hns : ¬ d₀.support ⊆ (M.pre^[i]) T := hnot i
  rw [Set.not_subset] at hns
  rcases hns with ⟨q, hqsupp, hqnot⟩
  have hcompl_d : minPosDistProb d₀ ≤ probMass d₀ ((M.pre^[i]) T)ᶜ := by
    calc minPosDistProb d₀ ≤ (d₀ q).toReal := minPosDistProb_le_of_mem_support d₀ hqsupp
      _ = probMass d₀ {q} := (probMass_singleton d₀ q).symm
      _ ≤ probMass d₀ ((M.pre^[i]) T)ᶜ := probMass_mono d₀ (Set.singleton_subset_iff.mpr hqnot)
  have hle := M.probMass_compl_pre_iter_le d₀ σ T i
  have hge : minPosDistProb d₀ * M.minPosProb ^ i ≤ probMass (M.dist d₀ σ i) Tᶜ :=
    (mul_le_mul_of_nonneg_right hcompl_d (pow_nonneg (le_of_lt M.minPosProb_pos) i)).trans hle
  linarith [probMass_add_compl (M.dist d₀ σ i) T]

/-- **Remark 1 (`rem:sure-eventually-support`)**: If `{q₀}` is not sure eventually synchronizing in
`T`, then from any initial distribution `d₀`, for every strategy `σ` and step `i ≥ 0`,
`M_i^σ(T) ≤ 1 - d₀(q₀) · α^i`. -/
theorem MDP.not_sure_event_bound_of_state [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (q₀ : Q) (T : Set Q)
    (hnot : PMF.pure q₀ ∉ M.winRegion .event .sure T) (σ : Strategy Q A) (i : ℕ) :
    probMass (M.dist d₀ σ i) T ≤ 1 - (d₀ q₀).toReal * M.minPosProb ^ i := by
  rw [M.mem_winRegion_event_sure_iff] at hnot
  push Not at hnot
  have hqnot : q₀ ∉ (M.pre^[i]) T := fun hmem =>
    hnot i (by simpa [PMF.support_pure] using hmem)
  have hcompl_d : (d₀ q₀).toReal ≤ probMass d₀ ((M.pre^[i]) T)ᶜ := by
    rw [← probMass_singleton d₀ q₀]
    exact probMass_mono d₀ (Set.singleton_subset_iff.mpr hqnot)
  have hle := M.probMass_compl_pre_iter_le d₀ σ T i
  have hge : (d₀ q₀).toReal * M.minPosProb ^ i ≤ probMass (M.dist d₀ σ i) Tᶜ :=
    (mul_le_mul_of_nonneg_right hcompl_d (pow_nonneg (le_of_lt M.minPosProb_pos) i)).trans hle
  linarith [probMass_add_compl (M.dist d₀ σ i) T]

end PreEscapeAndCountdown

section LimitSureEventually

variable {Q A : Type*}

private def decCounter (r : ℕ) [NeZero r] (j : Fin r) : Fin r :=
  ⟨(j.1 + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩

private theorem decCounter_val_zero (r : ℕ) [NeZero r] (j : Fin r) (hj : j.1 = 0) :
    (decCounter r j).1 = r - 1 := by
  have hr : 0 < r := NeZero.pos r
  simp only [decCounter, hj, zero_add]
  exact Nat.mod_eq_of_lt (Nat.sub_lt hr zero_lt_one)

private theorem decCounter_val_pos (r : ℕ) [NeZero r] (j : Fin r) (hj : 0 < j.1) :
    (decCounter r j).1 = j.1 - 1 := by
  simp only [decCounter]
  have heq : j.1 + r - 1 = (j.1 - 1) + r := by omega
  rw [heq, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem minPosProb_trackCounter [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (r : ℕ) [NeZero r] :
    (M.trackCounter r).minPosProb = M.minPosProb := by
  let N := M.trackCounter r
  apply le_antisymm
  · refine M.le_minPosProb fun q a q' hq' => ?_
    let t₀ : Fin r := ⟨0, NeZero.pos r⟩
    let t₁ : Fin r := decCounter r t₀
    have hsupp : (q', t₁) ∈ (N.delta (q, t₀) a).support := by
      rw [MDP.trackCounter_delta, PMF.mem_support_map_iff]
      exact ⟨q', hq', rfl⟩
    have hval : N.delta (q, t₀) a (q', t₁) = M.delta q a q' := by
      rw [MDP.trackCounter_delta, PMF.map_apply, tsum_eq_single q']
      · simp [t₁, decCounter]
      · intro x hx; simp [hx.symm]
    have hmin := N.minPosProb_le_of_mem_support hsupp
    rwa [hval] at hmin
  · refine N.le_minPosProb fun p a p' hsupp => ?_
    rcases p with ⟨q, t⟩
    rw [MDP.trackCounter_delta, PMF.mem_support_map_iff] at hsupp
    rcases hsupp with ⟨x, hx, rfl⟩
    have hval : N.delta (q, t) a (x, decCounter r t) = M.delta q a x := by
      rw [MDP.trackCounter_delta, PMF.map_apply, tsum_eq_single x]
      · simp [decCounter]
      · intro y hy; simp [hy.symm]
    change M.minPosProb ≤ (N.delta (q, t) a (x, decCounter r t)).toReal
    rw [hval]
    exact M.minPosProb_le_of_mem_support hx

/-- `[DMS19, Lemma 11]`: For every `k ≥ 0`,
`⟨⟨1⟩⟩_limit^event(T) = ⟨⟨1⟩⟩_sure^event(T) ∪ ⟨⟨1⟩⟩_limit^event(Pre^k(T))`. -/
theorem MDP.winRegion_event_limit_eq_union_pre [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) (k : ℕ) :
    M.winRegion .event .limit T =
      M.winRegion .event .sure T ∪ M.winRegion .event .limit ((M.pre^[k]) T) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  ext d₀
  simp only [Set.mem_union]
  constructor
  · intro hlim
    by_cases hsure : d₀ ∈ M.winRegion .event .sure T
    · exact Or.inl hsure
    · right
      rw [M.mem_winRegion_limit_iff] at hlim ⊢
      intro ε hε
      set δ := min (ε * M.minPosProb ^ k) (minPosDistProb d₀ * M.minPosProb ^ k / 2)
      have hδpos : 0 < δ := lt_min (mul_pos hε (pow_pos M.minPosProb_pos k))
        (by positivity [minPosDistProb_pos d₀, pow_pos M.minPosProb_pos k])
      obtain ⟨σ, hσ⟩ := hlim δ hδpos
      rw [isSyncSeq_event_iff] at hσ
      rcases hσ with ⟨i, hi⟩
      rw [isPSynchronized_iff] at hi
      have hge : k ≤ i := by
        by_contra hlt
        have hlt' : i < k := lt_of_not_ge hlt
        have hbd := M.not_sure_event_bound d₀ T hsure σ i
        have hpow : M.minPosProb ^ k ≤ M.minPosProb ^ i :=
          pow_le_pow_of_le_one (le_of_lt M.minPosProb_pos) M.minPosProb_le_one (le_of_lt hlt')
        have hδle : δ ≤ minPosDistProb d₀ * M.minPosProb ^ k / 2 := min_le_right _ _
        have hposk : 0 < minPosDistProb d₀ * M.minPosProb ^ k :=
          mul_pos (minPosDistProb_pos d₀) (pow_pos M.minPosProb_pos k)
        nlinarith [minPosDistProb_pos d₀]
      have hcompl := M.probMass_dist_add_compl_ge d₀ σ T (i - k) k
      rw [Nat.sub_add_cancel hge] at hcompl
      have hcompl_le : probMass (M.dist d₀ σ i) Tᶜ ≤ ε * M.minPosProb ^ k := by
        have hδle : δ ≤ ε * M.minPosProb ^ k := min_le_left _ _
        linarith [probMass_add_compl (M.dist d₀ σ i) T]
      have hpk_pos : 0 < M.minPosProb ^ k := pow_pos M.minPosProb_pos k
      have hpre_compl : probMass (M.dist d₀ σ (i - k)) ((M.pre^[k]) T)ᶜ ≤ ε := by
        nlinarith
      refine ⟨σ, isSyncSeq_event_iff.mpr ⟨i - k, isPSynchronized_iff.mpr ?_⟩⟩
      linarith [probMass_add_compl (M.dist d₀ σ (i - k)) ((M.pre^[k]) T)]
  · rintro (hsure | hpre)
    · rw [M.mem_winRegion_sure_iff] at hsure
      rw [M.mem_winRegion_limit_iff]
      rcases hsure with ⟨σ, hσ⟩
      intro ε hε
      refine ⟨σ, hσ.mono fun _ h => ?_⟩
      rw [isPSynchronized_iff] at h ⊢
      linarith
    · rw [M.mem_winRegion_limit_iff] at hpre ⊢
      intro ε hε
      obtain ⟨σ₁, hσ₁⟩ := hpre ε hε
      rw [isSyncSeq_event_iff] at hσ₁
      rcases hσ₁ with ⟨i, hi⟩
      rw [isPSynchronized_iff] at hi
      obtain ⟨f₁, hf₁⟩ := M.exists_markovStrategy_dist_eq d₀ σ₁
      obtain ⟨f₂, hf₂⟩ := M.exists_markov_pre_countdown T k
      let f : ℕ → Q → PMF A := fun t q => if t < i then f₁ t q else f₂ (t - i) q
      have hprefix : ∀ j ≤ i, M.dist d₀ (Strategy.ofMarkov f) j = M.dist d₀ σ₁ j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [M.dist_ofMarkov_succ, ih (Nat.le_of_succ_le hj), ← hf₁ (j + 1),
            M.dist_ofMarkov_succ, hf₁ j]
          have hlt : j < i := Nat.lt_of_succ_le hj
          simp [f, hlt]
      have hsuffix : ∀ j,
          M.dist d₀ (Strategy.ofMarkov f) (i + j) =
            M.dist (M.dist d₀ σ₁ i) (Strategy.ofMarkov f₂) j := by
        intro j
        induction j with
        | zero => simpa using hprefix i le_rfl
        | succ j ih =>
          rw [← Nat.add_assoc, M.dist_ofMarkov_succ, ih, M.dist_ofMarkov_succ]
          have hnotlt : ¬ i + j < i := by omega
          simp [f, hnotlt]
      refine ⟨Strategy.ofMarkov f, isSyncSeq_event_iff.mpr ⟨i + k, isPSynchronized_iff.mpr ?_⟩⟩
      rw [hsuffix k]
      exact hi.trans (hf₂ (M.dist d₀ σ₁ i))

private theorem counterAfter_add_mul (r : ℕ) [NeZero r] (t : Fin r) (c : ℕ) :
    counterAfter r t (t.1 + c * r) = ⟨0, NeZero.pos r⟩ := by
  have hmod : (t.1 + c * r) % r = t.1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2]
  have h := counterAfter_mod_eq_zero r (t.1 + c * r)
  simpa [hmod] using h

/-- `[DMS19, Lemma 12]`: When `R = Pre^r(R)` with `r ≥ 1`, `d₀` is limit-sure eventually
synchronizing in `R` iff for some initial counter value `t : Fin r`, `d₀ × {t}` is almost-sure
winning for `◇ (R × {0})` in the tracking-counter MDP `M × [r]`. -/
theorem MDP.mem_winRegion_event_limit_iff_trackCounter
    [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) {R : Set Q} {r : ℕ} [NeZero r] (hR : (M.pre^[r]) R = R) (d₀ : PMF Q) :
    d₀ ∈ M.winRegion .event .limit R ↔
      ∃ t : Fin r, (M.trackCounter r).IsAlmostSureWinningEvent (distTrack d₀ t)
        (reachEvent (R ×ˢ {⟨0, NeZero.pos r⟩})) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  let N := M.trackCounter r
  let z0 : Fin r := ⟨0, NeZero.pos r⟩
  constructor
  · intro hlim
    by_contra hall
    push Not at hall
    rw [M.mem_winRegion_limit_iff] at hlim
    set ε := minPosDistProb d₀ * M.minPosProb ^ (Fintype.card Q * r)
    have hεpos : 0 < ε := mul_pos (minPosDistProb_pos d₀) (pow_pos M.minPosProb_pos _)
    obtain ⟨σ, hσ⟩ := hlim (ε / 2) (by linarith)
    rw [isSyncSeq_event_iff] at hσ
    rcases hσ with ⟨i, hi⟩
    rw [isPSynchronized_iff] at hi
    let t : Fin r := ⟨i % r, Nat.mod_lt i (NeZero.pos r)⟩
    have hbd := N.not_almostSureReach_probMass_le (distTrack d₀ t) (R ×ˢ {z0}) (hall t)
      σ.liftTrack i
    rw [M.probMass_trackCounter_zero r d₀ σ R i, minPosDistProb_distTrack,
      minPosProb_trackCounter, Fintype.card_prod, Fintype.card_fin] at hbd
    linarith
  · rintro ⟨t, hAS⟩
    rw [N.isAlmostSureWinningEvent_iff] at hAS
    rcases hAS with ⟨σt, hσt⟩
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have hpre_r : ∀ j : Fin r, ∀ q ∈ (M.pre^[j.1]) R,
        ∃ a : A, (M.delta q a).support ⊆ (M.pre^[(decCounter r j).1]) R := by
      intro j q hq
      by_cases hj0 : j.1 = 0
      · have hqR : q ∈ R := by simpa [hj0] using hq
        have hqPre : q ∈ (M.pre^[r]) R := hR.symm ▸ hqR
        have hr_pos : 0 < r := NeZero.pos r
        rw [decCounter_val_zero r j hj0]
        have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
        rw [hr_eq, Function.iterate_succ_apply'] at hqPre
        exact M.mem_pre_iff.mp hqPre
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        rw [decCounter_val_pos r j hjpos]
        have hj_eq : j.1 = (j.1 - 1) + 1 := (Nat.sub_add_cancel hjpos).symm
        rw [hj_eq, Function.iterate_succ_apply'] at hq
        exact M.mem_pre_iff.mp hq
    let cycAct : Fin r → Q → A := fun j q =>
      if hq : q ∈ (M.pre^[j.1]) R then Classical.choose (hpre_r j q hq) else a₀
    have hcycAct : ∀ j q, q ∈ (M.pre^[j.1]) R →
        (M.delta q (cycAct j q)).support ⊆ (M.pre^[(decCounter r j).1]) R := by
      intro j q hq
      simpa [cycAct, hq] using Classical.choose_spec (hpre_r j q hq)
    let target : Set (Q × Fin r) := R ×ˢ {z0}
    let σ' : Strategy (Q × Fin r) A := fun ρ =>
      if ρ.anyStateIn target then PMF.pure (cycAct ρ.last.2 ρ.last.1) else σt ρ
    have hagree : ∀ m (ρ : History (Q × Fin r) A), ρ.allStatesIn targetᶜ →
        N.historyDist (distTrack d₀ t) σ' m ρ = N.historyDist (distTrack d₀ t) σt m ρ := by
      intro m
      induction m with
      | zero => intro _ _; simp only [MDP.historyDist_zero]
      | succ m ih =>
        intro ρ hall
        cases ρ with
        | start q =>
          simp [MDP.historyDist_succ, PMF.bind_apply, PMF.map_apply]
        | step ρ₀ a q' =>
          have hall' := (History.allStatesIn_step targetᶜ ρ₀ a q').mp hall
          have hnot_any : ¬ ρ₀.anyStateIn target :=
            (History.allStatesIn_compl_iff ρ₀ target).mp hall'.1
          have hσ'_eq : σ' ρ₀ = σt ρ₀ := by simp [σ', hnot_any]
          have hval (τ : Strategy (Q × Fin r) A) :
              N.historyDist (distTrack d₀ t) τ (m + 1) (.step ρ₀ a q') =
                N.historyDist (distTrack d₀ t) τ m ρ₀ * (τ ρ₀ a * N.delta ρ₀.last a q') := by
            simp only [MDP.historyDist_succ, PMF.bind_apply, PMF.map_apply]
            rw [tsum_eq_single ρ₀]
            · congr 1
              rw [tsum_eq_single a]
              · congr 1
                rw [tsum_eq_single q']
                · simp
                · intro x hx; simp [hx.symm]
              · intro a' ha'; simp [ha'.symm]
            · intro ρ₁ hρ₁; simp [hρ₁.symm]
          rw [hval σ', hval σt, ih ρ₀ hall'.1, hσ'_eq]
    have hprob_any : ∀ m,
        probMass (N.historyDist (distTrack d₀ t) σ' m) {ρ | ρ.anyStateIn target} =
          probMass (N.historyDist (distTrack d₀ t) σt m) {ρ | ρ.anyStateIn target} := by
      intro m
      have hset : {ρ : History (Q × Fin r) A | ρ.allStatesIn targetᶜ} =
          {ρ | ρ.anyStateIn target}ᶜ := by
        ext ρ; exact History.allStatesIn_compl_iff ρ target
      have hcompl_eq :
          probMass (N.historyDist (distTrack d₀ t) σ' m) {ρ | ρ.allStatesIn targetᶜ} =
            probMass (N.historyDist (distTrack d₀ t) σt m) {ρ | ρ.allStatesIn targetᶜ} := by
        rw [probMass_eq_toOuterMeasure, probMass_eq_toOuterMeasure]
        congr 1
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun ρ => ?_
        by_cases h : ρ.allStatesIn targetᶜ
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hagree m ρ h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      rw [hset, probMass_compl, probMass_compl] at hcompl_eq
      linarith
    have hgood : ∀ m (ρ : History (Q × Fin r) A),
        ρ ∈ (N.historyDist (distTrack d₀ t) σ' m).support →
        ρ.anyStateIn target → ρ.last.1 ∈ (M.pre^[ρ.last.2.1]) R := by
      intro m
      induction m with
      | zero =>
        intro ρ hρ hany
        cases ρ with
        | start p =>
          have hp : p ∈ target := (History.anyStateIn_start target p).mp hany
          rcases hp with ⟨hp1, hp2⟩
          simp only [Set.mem_singleton_iff] at hp2
          simpa [hp2, z0] using hp1
        | step ρ₀ a p =>
          exfalso
          rw [MDP.historyDist_zero, PMF.mem_support_map_iff] at hρ
          rcases hρ with ⟨_, _, heq⟩
          cases heq
      | succ m ih =>
        intro ρ hρ hany
        rw [MDP.historyDist_succ, PMF.mem_support_bind_iff] at hρ
        rcases hρ with ⟨ρ₀, hρ₀, hρ⟩
        rw [PMF.mem_support_bind_iff] at hρ
        rcases hρ with ⟨a, ha, hρ⟩
        rw [PMF.mem_support_map_iff] at hρ
        rcases hρ with ⟨p', hp', rfl⟩
        rcases (History.anyStateIn_step target ρ₀ a p').mp hany with hany₀ | hp'T
        · have hgood₀ := ih ρ₀ hρ₀ hany₀
          have ha_eq : a = cycAct ρ₀.last.2 ρ₀.last.1 := by
            simpa [σ', hany₀, PMF.mem_support_pure_iff] using ha
          rw [ha_eq, MDP.trackCounter_delta, PMF.mem_support_map_iff] at hp'
          rcases hp' with ⟨q', hq', rfl⟩
          exact hcycAct ρ₀.last.2 ρ₀.last.1 hgood₀ hq'
        · rcases hp'T with ⟨hp1, hp2⟩
          simp only [Set.mem_singleton_iff] at hp2
          simpa [hp2, z0] using hp1
    rw [M.mem_winRegion_limit_iff]
    intro ε hε
    have hsup : ⨆ m : ℕ, N.pathProb (distTrack d₀ t) σt {π | ∃ j ≤ m, (π j).1 ∈ target} = 1 := by
      rw [← N.pathProb_reachEvent_eq_iSup, hσt]
    have hlt : 1 - ε < ⨆ m : ℕ, N.pathProb (distTrack d₀ t) σt {π | ∃ j ≤ m, (π j).1 ∈ target} := by
      linarith
    rcases exists_lt_of_lt_ciSup hlt with ⟨m₀, hm₀⟩
    let c := m₀ + 1
    let m := t.1 + c * r
    have hm_ge : m₀ ≤ m := by
      have hr1 : 1 ≤ r := NeZero.pos r
      have hmul : c ≤ c * r := Nat.le_mul_of_pos_right c hr1
      omega
    have hm_reach :
        1 - ε ≤ probMass (N.historyDist (distTrack d₀ t) σ' m) {ρ | ρ.anyStateIn target} := by
      rw [hprob_any m, ← N.pathProb_reachUpTo]
      have hmono : N.pathProb (distTrack d₀ t) σt {π | ∃ j ≤ m₀, (π j).1 ∈ target} ≤
          N.pathProb (distTrack d₀ t) σt {π | ∃ j ≤ m, (π j).1 ∈ target} :=
        N.pathProb_mono _ _ fun π ⟨j, hj, hT⟩ => ⟨j, hj.trans hm_ge, hT⟩
      linarith
    have hproj_ge :
        probMass (N.historyDist (distTrack d₀ t) σ' m) {ρ | ρ.anyStateIn target} ≤
          probMass (M.dist d₀ (σ'.projTrack r t) m) R := by
      have hdist_eq : probMass (M.dist d₀ (σ'.projTrack r t) m) R =
          probMass (N.dist (distTrack d₀ t) σ' m) target := by
        rw [M.dist_trackCounter_eq_projTrack r d₀ t σ' m, counterAfter_add_mul,
          distTrack_eq_map, probMass_map]
        congr 1; ext q; simp [target, z0]
      rw [hdist_eq, MDP.dist_eq_map_last, probMass_map]
      rw [probMass_eq_toOuterMeasure, probMass_eq_toOuterMeasure]
      refine ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _) ?_
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun ρ => ?_
      by_cases hsupp : ρ ∈ (N.historyDist (distTrack d₀ t) σ' m).support
      · by_cases hany : ρ.anyStateIn target
        · have hlast_mem : ρ.last ∈ (N.dist (distTrack d₀ t) σ' m).support := by
            rw [MDP.dist_eq_map_last, PMF.mem_support_map_iff]
            exact ⟨ρ, hsupp, rfl⟩
          rw [M.dist_trackCounter_eq_projTrack r d₀ t σ' m, counterAfter_add_mul,
            distTrack_eq_map, PMF.mem_support_map_iff] at hlast_mem
          rcases hlast_mem with ⟨q', _, hq'eq⟩
          have h2 : ρ.last.2 = z0 := by rw [← hq'eq]
          have h1 : ρ.last.1 ∈ R := by
            have hg := hgood m ρ hsupp hany
            simpa [h2, z0] using hg
          have hlastT : ρ ∈ History.last ⁻¹' target := ⟨h1, h2⟩
          rw [Set.indicator_of_mem hany, Set.indicator_of_mem hlastT]
        · rw [Set.indicator_of_notMem hany]
          exact zero_le
      · rw [PMF.mem_support_iff, not_not] at hsupp
        simp [Set.indicator, hsupp]
    refine ⟨σ'.projTrack r t, isSyncSeq_event_iff.mpr ⟨m, isPSynchronized_iff.mpr ?_⟩⟩
    exact hm_reach.trans hproj_ge

/-- **Theorem 1 (`theo:epsilon-eventually`)**: If `d₀` is not limit-sure eventually synchronizing
in `T`, then for every strategy `σ` and every step `i ≥ 0`,
`M_i^σ(T) ≤ 1 - α₀ · α^((n + 1) · 2^n)`. -/
theorem MDP.not_limit_event_bound [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) (T : Set Q) (hnot : d₀ ∉ M.winRegion .event .limit T)
    (σ : Strategy Q A) (i : ℕ) :
    probMass (M.dist d₀ σ i) T ≤
      1 - minPosDistProb d₀ * M.minPosProb ^ ((Fintype.card Q + 1) * 2 ^ Fintype.card Q) := by
  set n := Fintype.card Q
  obtain ⟨k, r, hklt, hrpos, hrlt, hper⟩ := M.pre_eventually_periodic T
  change k < 2 ^ n at hklt
  change r < 2 ^ n at hrlt
  let _ : NeZero r := ⟨Nat.ne_of_gt hrpos⟩
  set R := (M.pre^[k]) T
  have hR_per : (M.pre^[r]) R = R := by
    change (M.pre^[r]) ((M.pre^[k]) T) = (M.pre^[k]) T
    rw [← Function.iterate_add_apply, Nat.add_comm r k]
    exact hper.symm
  rw [M.winRegion_event_limit_eq_union_pre T k, Set.mem_union, not_or] at hnot
  rcases hnot with ⟨hnot_sure, hnot_lim_R⟩
  by_cases hi : i ≤ 2 ^ n
  · have h3 := M.not_sure_event_bound d₀ T hnot_sure σ i
    have hpow : M.minPosProb ^ ((n + 1) * 2 ^ n) ≤ M.minPosProb ^ i := by
      refine pow_le_pow_of_le_one (le_of_lt M.minPosProb_pos) M.minPosProb_le_one ?_
      have h1 : 2 ^ n ≤ (n + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
      omega
    have hmul : minPosDistProb d₀ * M.minPosProb ^ ((n + 1) * 2 ^ n) ≤
        minPosDistProb d₀ * M.minPosProb ^ i :=
      mul_le_mul_of_nonneg_left hpow (le_of_lt (minPosDistProb_pos d₀))
    linarith
  · have hi_ge : k ≤ i := by omega
    rw [M.mem_winRegion_event_limit_iff_trackCounter hR_per d₀] at hnot_lim_R
    push Not at hnot_lim_R
    let j := i - k
    let t : Fin r := ⟨j % r, Nat.mod_lt j hrpos⟩
    have hbdR := (M.trackCounter r).not_almostSureReach_probMass_le (distTrack d₀ t)
      (R ×ˢ {⟨0, hrpos⟩}) (hnot_lim_R t) σ.liftTrack j
    rw [M.probMass_trackCounter_zero r d₀ σ R j, minPosDistProb_distTrack,
      minPosProb_trackCounter, Fintype.card_prod, Fintype.card_fin] at hbdR
    have hRcompl : minPosDistProb d₀ * M.minPosProb ^ (n * r) ≤ probMass (M.dist d₀ σ j) Rᶜ := by
      linarith [probMass_add_compl (M.dist d₀ σ j) R]
    have hTcompl := M.probMass_dist_add_compl_ge d₀ σ T j k
    rw [Nat.sub_add_cancel hi_ge] at hTcompl
    have hexp_le : n * r + k ≤ (n + 1) * 2 ^ n := by
      have h1 : n * r ≤ n * 2 ^ n := Nat.mul_le_mul_left n (le_of_lt hrlt)
      calc n * r + k ≤ n * 2 ^ n + 2 ^ n := by omega
        _ = (n + 1) * 2 ^ n := by ring
    have hpow : M.minPosProb ^ ((n + 1) * 2 ^ n) ≤ M.minPosProb ^ (n * r) * M.minPosProb ^ k := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one (le_of_lt M.minPosProb_pos) M.minPosProb_le_one hexp_le
    have hge : minPosDistProb d₀ * M.minPosProb ^ ((n + 1) * 2 ^ n) ≤
        probMass (M.dist d₀ σ i) Tᶜ := by
      calc minPosDistProb d₀ * M.minPosProb ^ ((n + 1) * 2 ^ n)
          ≤ minPosDistProb d₀ * (M.minPosProb ^ (n * r) * M.minPosProb ^ k) :=
            mul_le_mul_of_nonneg_left hpow (le_of_lt (minPosDistProb_pos d₀))
        _ = (minPosDistProb d₀ * M.minPosProb ^ (n * r)) * M.minPosProb ^ k := by ring
        _ ≤ probMass (M.dist d₀ σ j) Rᶜ * M.minPosProb ^ k :=
            mul_le_mul_of_nonneg_right hRcompl (pow_nonneg (le_of_lt M.minPosProb_pos) k)
        _ ≤ probMass (M.dist d₀ σ i) Tᶜ := hTcompl
    linarith [probMass_add_compl (M.dist d₀ σ i) T]

/-- **Remark 2 (`rem:epsilon-eventually-support`)**: If a nonempty subset `S₀ ⊆ Supp(d₀)` is not
limit-sure eventually synchronizing in `T`, and `β ≤ d₀(q)` for all `q ∈ S₀`, then for every
strategy `σ` and step `i ≥ 0`, `M_i^σ(T) ≤ 1 - β · α^((n + 1) · 2^n)`. -/
theorem MDP.not_limit_event_bound_of_subset [Fintype Q] [Nonempty Q] [Fintype A] [Nonempty A]
    (M : MDP Q A) (d₀ : PMF Q) {S₀ : Set Q} (hSne : S₀.Nonempty) (hSsub : S₀ ⊆ d₀.support)
    (T : Set Q) (hnot : ¬ M.winSet .event .limit T S₀) {β : ℝ}
    (hβ : ∀ q ∈ S₀, β ≤ (d₀ q).toReal) (σ : Strategy Q A) (i : ℕ) :
    probMass (M.dist d₀ σ i) T ≤
      1 - β * M.minPosProb ^ ((Fintype.card Q + 1) * 2 ^ Fintype.card Q) := by
  classical
  let w : Q → ℝ≥0∞ := fun q => if q ∈ S₀ then d₀ q else 0
  have hw_ne0 : ∑ q : Q, w q ≠ 0 := by
    rcases hSne with ⟨q₀, hq₀⟩
    intro h0
    have hq0 := (Finset.sum_eq_zero_iff.mp h0) q₀ (Finset.mem_univ q₀)
    simp only [w, hq₀, ↓reduceIte] at hq0
    exact (PMF.mem_support_iff d₀ q₀).mp (hSsub hq₀) hq0
  have hw_nt : ∑ q : Q, w q ≠ ⊤ := by
    refine ENNReal.sum_ne_top.mpr fun q _ => ?_
    by_cases hq : q ∈ S₀
    · simpa [w, hq] using pmf_apply_ne_top d₀ q
    · simp [w, hq]
  let Ssum : ℝ≥0∞ := ∑ q : Q, w q
  have hts : HasSum (fun q : Q => w q / Ssum) 1 := by
    convert hasSum_fintype (fun q : Q => w q / Ssum)
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, ENNReal.div_self hw_ne0 hw_nt]
  let d' : PMF Q := ⟨fun q => w q / Ssum, hts⟩
  have hd'_supp : d'.support = S₀ := by
    ext q
    rw [PMF.mem_support_iff]
    change w q / Ssum ≠ 0 ↔ q ∈ S₀
    by_cases hq : q ∈ S₀
    · simp only [hq, iff_true, w, ↓reduceIte]
      exact ENNReal.div_ne_zero.mpr ⟨(PMF.mem_support_iff d₀ q).mp (hSsub hq), hw_nt⟩
    · simp [w, hq]
  have hd'_not : d' ∉ M.winRegion .event .limit T := fun hmem =>
    hnot ((M.winSet_iff .event .limit T S₀).mpr ⟨d', hd'_supp, hmem⟩)
  have hp_pos : 0 < Ssum.toReal := ENNReal.toReal_pos hw_ne0 hw_nt
  have hmin_ge : β / Ssum.toReal ≤ minPosDistProb d' := by
    refine le_minPosDistProb d' fun q hq => ?_
    rw [hd'_supp] at hq
    change β / Ssum.toReal ≤ (w q / Ssum).toReal
    simp only [w, hq, ↓reduceIte, ENNReal.toReal_div]
    exact div_le_div_of_nonneg_right (hβ q hq) (le_of_lt hp_pos)
  have hbd' := M.not_limit_event_bound d' T hd'_not σ i
  have hcompl' : (β / Ssum.toReal) * M.minPosProb ^ ((Fintype.card Q + 1) * 2 ^ Fintype.card Q) ≤
      probMass (M.dist d' σ i) Tᶜ := by
    have h1 : minPosDistProb d' * M.minPosProb ^ ((Fintype.card Q + 1) * 2 ^ Fintype.card Q) ≤
        probMass (M.dist d' σ i) Tᶜ := by
      linarith [probMass_add_compl (M.dist d' σ i) T]
    exact (mul_le_mul_of_nonneg_right hmin_ge (pow_nonneg (le_of_lt M.minPosProb_pos) _)).trans h1
  have hlin : Ssum.toReal * probMass (M.dist d' σ i) Tᶜ ≤ probMass (M.dist d₀ σ i) Tᶜ := by
    rw [M.dist_bind_init d' σ i, M.dist_bind_init d₀ σ i, probMass_bind, probMass_bind,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hq : q ∈ S₀
    · have hmul : Ssum.toReal * (d' q).toReal = (d₀ q).toReal := by
        change Ssum.toReal * (w q / Ssum).toReal = (d₀ q).toReal
        simp only [w, hq, ↓reduceIte, ENNReal.toReal_div]
        field_simp [ne_of_gt hp_pos]
      rw [← mul_assoc, hmul]
    · have h0 : (d' q).toReal = 0 := by
        change (w q / Ssum).toReal = 0
        simp [w, hq]
      rw [h0, zero_mul, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (probMass_nonneg _ _)
  have hcancel : β * M.minPosProb ^ ((Fintype.card Q + 1) * 2 ^ Fintype.card Q) ≤
      probMass (M.dist d₀ σ i) Tᶜ := by
    calc β * M.minPosProb ^ ((Fintype.card Q + 1) * 2 ^ Fintype.card Q)
        = Ssum.toReal * ((β / Ssum.toReal) *
            M.minPosProb ^ ((Fintype.card Q + 1) * 2 ^ Fintype.card Q)) := by
          field_simp [ne_of_gt hp_pos]
      _ ≤ Ssum.toReal * probMass (M.dist d' σ i) Tᶜ :=
          mul_le_mul_of_nonneg_left hcompl' (le_of_lt hp_pos)
      _ ≤ probMass (M.dist d₀ σ i) Tᶜ := hlin
  linarith [probMass_add_compl (M.dist d₀ σ i) T]

/-- **Section 3.3 (`[Shi14, Section 5.1.2]`)**: Almost-sure eventually synchronizing equals the
union of sure eventually synchronizing and almost-sure weakly synchronizing. -/
theorem MDP.winRegion_event_almost_eq [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    (M : MDP Q A) (T : Set Q) :
    M.winRegion .event .almost T =
      M.winRegion .event .sure T ∪ M.winRegion .weakly .almost T := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype A := Fintype.ofFinite A
  ext d₀
  simp only [Set.mem_union]
  constructor
  · intro halm
    by_cases hsure : d₀ ∈ M.winRegion .event .sure T
    · exact Or.inl hsure
    · right
      rw [M.mem_winRegion_almost_iff] at halm ⊢
      rcases halm with ⟨σ, hσ⟩
      refine ⟨σ, fun ε hε => isSyncSeq_weakly_iff.mpr fun N => ?_⟩
      set δ := min ε (minPosDistProb d₀ * M.minPosProb ^ N / 2)
      have hδpos : 0 < δ := lt_min hε
        (by positivity [minPosDistProb_pos d₀, pow_pos M.minPosProb_pos N])
      have hev := isSyncSeq_event_iff.mp (hσ δ hδpos)
      rcases hev with ⟨i, hi⟩
      rw [isPSynchronized_iff] at hi
      have hge : N ≤ i := by
        by_contra hlt
        have hlt' : i < N := lt_of_not_ge hlt
        have hbd := M.not_sure_event_bound d₀ T hsure σ i
        have hpow : M.minPosProb ^ N ≤ M.minPosProb ^ i :=
          pow_le_pow_of_le_one (le_of_lt M.minPosProb_pos) M.minPosProb_le_one (le_of_lt hlt')
        have hδle : δ ≤ minPosDistProb d₀ * M.minPosProb ^ N / 2 := min_le_right _ _
        have hposN : 0 < minPosDistProb d₀ * M.minPosProb ^ N :=
          mul_pos (minPosDistProb_pos d₀) (pow_pos M.minPosProb_pos N)
        nlinarith [minPosDistProb_pos d₀]
      refine ⟨i, hge, isPSynchronized_iff.mpr ?_⟩
      have hδle : δ ≤ ε := min_le_left _ _
      linarith
  · rintro (hsure | hweak)
    · rw [M.mem_winRegion_sure_iff] at hsure
      rw [M.mem_winRegion_almost_iff]
      rcases hsure with ⟨σ, hσ⟩
      refine ⟨σ, fun ε hε => hσ.mono fun _ h => ?_⟩
      rw [isPSynchronized_iff] at h ⊢
      linarith
    · rw [M.mem_winRegion_almost_iff] at hweak ⊢
      rcases hweak with ⟨σ, hσ⟩
      refine ⟨σ, fun ε hε => ?_⟩
      rcases (isSyncSeq_weakly_iff.mp (hσ ε hε)) 0 with ⟨i, _, hi⟩
      exact isSyncSeq_event_iff.mpr ⟨i, hi⟩

end LimitSureEventually

end Papers.arxiv_2204_12814
