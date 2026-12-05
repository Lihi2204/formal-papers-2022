module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v1), https://arxiv.org/abs/2209.13423v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_13423.ProductSchedule
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Lower Bound Preliminaries: Scheduled Transmissions, Independent Events, and Pair Jamming

This module establishes the foundational combinatorial and probabilistic lemmas of Section 3
(`\section{Lower bound for unknown contention size}`) of De Marco, Kowalski,
and Stachowiak (`arXiv:2209.13423v1`), under standard Lean axioms:

1. **Minimum scheduled transmissions per station**: every station must be
   assigned at least `k` scheduled transmissions within its first `L` local rounds whenever a
   schedule solves contention resolution for contention size `k ≤ N` within latency `L`, even with
   acknowledgments (`scheduledTransmissionCount_ge_of_isContentionResolutionAck`,
   `scheduledTransmissionCount_ge_of_isContentionResolutionNoAck`).
2. **Upper bound on at most one independent event occurring**: both in
   closed form (`probAtMostOne`, `probAtMostOne_le_mul_exp`) and directly on the finite
   product-Bernoulli probability space `prodProb`
   (`prodProb_card_filter_le_one_eq_probAtMostOne`, `prodProb_card_filter_le_one_le_mul_exp`),
   establishing the `(s + 1) * exp (1 - s)` upper bound when the probability sum is at least
   `s ≥ 1`.
3. **Uniform wake-up single-round transmission probability sum**: lower bound
   `a * |X| * log (b * k) / (c * k * b^2)` on the transmission probability sum when wake-up times
   are distributed uniformly across `[1, L_b]` (`uniformWakeupTxProb`,
   `sum_uniformWakeup_prob_ge`, `sum_uniformWakeup_prob_ge_of_isContentionResolutionAck`).
4. **Initial deterministic pair-jamming**: aligning the first transmissions of `2 * m` stations in
   pairs after a maximum-delay station `v` forces collisions throughout `[1, firstTxIn S v L + m)`
   in both the `no-ack` and `ack` models (`exists_initial_pair_jamming`,
   `exists_initial_jammed_wakeUpPattern`).

## Main declarations

* `Papers.arxiv_2209_13423.firstTxIn`: first local round in `[1, L]` at which a station is
  scheduled to transmit (defaulting to `1` when none exists).
* `Papers.arxiv_2209_13423.exists_wakeUpPattern_not_succeedsWithin_of_lt`,
  `Papers.arxiv_2209_13423.scheduledTransmissionCount_ge_of_isContentionResolutionAck`,
  `Papers.arxiv_2209_13423.scheduledTransmissionCount_ge_of_isContentionResolutionNoAck`:
  minimum scheduled transmission count lower bound `k ≤ scheduledTransmissionCount S v L`.
* `Papers.arxiv_2209_13423.probAtMostOne`,
  `Papers.arxiv_2209_13423.prodProb_card_filter_le_one_eq_probAtMostOne`,
  `Papers.arxiv_2209_13423.probAtMostOne_le_mul_exp`,
  `Papers.arxiv_2209_13423.prodProb_card_filter_le_one_le_mul_exp`: probability that at most one
  independent Bernoulli event occurs and its `(s + 1) * exp (1 - s)` upper bound.
* `Papers.arxiv_2209_13423.uniformWakeupTxProb`,
  `Papers.arxiv_2209_13423.uniformWakeupTxProb_ge_of_scheduledTransmissionCount`,
  `Papers.arxiv_2209_13423.sum_uniformWakeup_prob_ge`,
  `Papers.arxiv_2209_13423.sum_uniformWakeup_prob_ge_of_isContentionResolutionAck`: uniform
  wake-up transmission probability and single-round probability sum lower bounds.
* `Papers.arxiv_2209_13423.not_succeedsAtAck_of_forall_not_succeedsAtNoAck`,
  `Papers.arxiv_2209_13423.exists_initial_pair_jamming`,
  `Papers.arxiv_2209_13423.exists_initial_jammed_wakeUpPattern`: deterministic pair-jamming of
  the initial round interval.

## Source correspondence

* `\label{bound:sk}` (Lemma 3.1): `exists_wakeUpPattern_not_succeedsWithin_of_lt`,
  `scheduledTransmissionCount_ge_of_isContentionResolutionAck`,
  `scheduledTransmissionCount_ge_of_isContentionResolutionNoAck`.
* `\label{bound:prob}` (Lemma 3.2): `probAtMostOne`,
  `prodProb_card_filter_le_one_eq_probAtMostOne`, `mul_exp_one_sub_antitone`,
  `probAtMostOne_le_mul_exp`, `prodProb_card_filter_le_one_le_mul_exp`.
* `\label{interval}` (Lemma 3.3): `uniformWakeupTxProb`,
  `uniformWakeupTxProb_ge_of_scheduledTransmissionCount`, `sum_uniformWakeup_prob_ge`,
  `sum_uniformWakeup_prob_ge_of_isContentionResolutionAck`.
* Initial pair-jamming in the proof of `\label{lem:lb-final}` (`DetCR.tex`, lines 1709–1748):
  `exists_initial_pair_jamming`, `exists_initial_jammed_wakeUpPattern`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Minimum scheduled transmissions per station -/

/-- The first local round in `[1, L]` at which schedule `S` instructs station `u` to transmit,
defaulting to `1` if `u` has no scheduled transmissions in `[1, L]`. -/
def firstTxIn {N : ℕ} (S : Schedule N) (u : Fin N) (L : ℕ) : ℕ :=
  if h : ((Finset.Icc 1 L).filter fun r ↦ S u r = true).Nonempty then
    ((Finset.Icc 1 L).filter fun r ↦ S u r = true).min' h
  else 1

theorem firstTxIn_def {N : ℕ} (S : Schedule N) (u : Fin N) (L : ℕ) :
    firstTxIn S u L =
      if h : ((Finset.Icc 1 L).filter fun r ↦ S u r = true).Nonempty then
        ((Finset.Icc 1 L).filter fun r ↦ S u r = true).min' h
      else 1 := by rfl

/-- When `u` has at least one scheduled transmission in `[1, L]`, `firstTxIn S u L` belongs to
the filtered set of scheduled transmission rounds in `[1, L]`. -/
theorem firstTxIn_mem_of_pos {N : ℕ} {S : Schedule N} {u : Fin N} {L : ℕ}
    (hpos : 0 < scheduledTransmissionCount S u L) :
    firstTxIn S u L ∈ (Finset.Icc 1 L).filter fun r ↦ S u r = true := by
  rw [scheduledTransmissionCount_def, Finset.card_pos] at hpos
  rw [firstTxIn_def]; simp only [hpos, ↓reduceDIte]; exact Finset.min'_mem _ hpos

/-- `firstTxIn S u L` is always at least `1`. -/
theorem one_le_firstTxIn {N : ℕ} (S : Schedule N) (u : Fin N) (L : ℕ) :
    1 ≤ firstTxIn S u L := by
  rw [firstTxIn_def]; split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · exact le_rfl

/-- When `u` has at least one scheduled transmission in `[1, L]`, `firstTxIn S u L ≤ L`. -/
theorem firstTxIn_le_of_pos {N : ℕ} {S : Schedule N} {u : Fin N} {L : ℕ}
    (hpos : 0 < scheduledTransmissionCount S u L) :
    firstTxIn S u L ≤ L :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (firstTxIn_mem_of_pos hpos)).1).2

/-- Schedule `S` instructs station `u` to transmit at `firstTxIn S u L` whenever `u` has at least
one scheduled transmission in `[1, L]`. -/
theorem schedule_firstTxIn_of_pos {N : ℕ} {S : Schedule N} {u : Fin N} {L : ℕ}
    (hpos : 0 < scheduledTransmissionCount S u L) :
    S u (firstTxIn S u L) = true :=
  (Finset.mem_filter.mp (firstTxIn_mem_of_pos hpos)).2

/-- Station `u` has no scheduled transmission in any local round `1 ≤ r < firstTxIn S u L`
whenever `0 < scheduledTransmissionCount S u L`. -/
theorem schedule_eq_false_of_lt_firstTxIn {N : ℕ} {S : Schedule N} {u : Fin N} {L r : ℕ}
    (hpos : 0 < scheduledTransmissionCount S u L) (hr1 : 1 ≤ r) (hr : r < firstTxIn S u L) :
    S u r = false := by
  have hle : firstTxIn S u L ≤ L := firstTxIn_le_of_pos hpos
  have hne : ((Finset.Icc 1 L).filter fun r' ↦ S u r' = true).Nonempty := by
    rwa [scheduledTransmissionCount_def, Finset.card_pos] at hpos
  by_contra htrue
  have hmem : r ∈ (Finset.Icc 1 L).filter fun r' ↦ S u r' = true :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩,
      Bool.eq_true_of_not_eq_false htrue⟩
  have hmin : firstTxIn S u L ≤ r := by
    rw [firstTxIn_def]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ r hmem
  omega

/-- If every station in `Fin N` has at least one scheduled transmission in `[1, L]` and station
`v` has `s = scheduledTransmissionCount S v L < N` scheduled transmissions in `[1, L]`, then
there exists a wake-up pattern `W` of `s + 1` active stations (including `v`) on which `v` fails
to succeed within `L` local rounds of its activation in both the `no-ack` and `ack` models. -/
theorem exists_wakeUpPattern_not_succeedsWithin_of_lt {N L : ℕ} {S : Schedule N}
    (hpos : ∀ u : Fin N, 0 < scheduledTransmissionCount S u L) (v : Fin N)
    (hlt : scheduledTransmissionCount S v L < N) :
    ∃ W : WakeUpPattern N,
      v ∈ W.active ∧
      W.active.card = scheduledTransmissionCount S v L + 1 ∧
      ¬ succeedsWithinNoAck S W v L ∧
      ¬ succeedsWithinAck S W v L := by
  classical
  let Rv : Finset ℕ := (Finset.Icc 1 L).filter fun r ↦ S v r = true
  have hRv_card : Rv.card = scheduledTransmissionCount S v L :=
    (scheduledTransmissionCount_def S v L).symm
  have hle_erase : Rv.card ≤ ((Finset.univ : Finset (Fin N)).erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
      hRv_card]
    omega
  rcases Finset.exists_subset_card_eq hle_erase with ⟨U, hU_sub, hU_card⟩
  have hv_notMem_U : v ∉ U := fun hvU ↦ Finset.notMem_erase v Finset.univ (hU_sub hvU)
  let e : Rv ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hU_card])
  let τv : ℕ := L + 1
  let W : WakeUpPattern N :=
    { active := insert v U
      wakeTime := fun u ↦
        if hu : u ∈ U then τv + (e.symm ⟨u, hu⟩).1 - firstTxIn S u L else τv }
  have hv_act : v ∈ W.active := Finset.mem_insert_self v U
  have hW_card : W.active.card = scheduledTransmissionCount S v L + 1 := by
    change (insert v U).card = _
    rw [Finset.card_insert_of_notMem hv_notMem_U, hU_card, hRv_card]
  have hwt_v : W.wakeTime v = τv := by
    change (if hu : v ∈ U then _ else τv) = τv; simp [hv_notMem_U]
  have hu_no_tx_before : ∀ (u : Fin N) (hu : u ∈ U) (t : ℕ),
      t < τv + (e.symm ⟨u, hu⟩).1 - 1 → ¬ transmitsNoAck S W u t := by
    intro u hu t ht htx
    rcases (transmitsNoAck_iff S W u t).mp htx with ⟨⟨_, hwt_le⟩, hSu⟩
    have hwt_u : W.wakeTime u = τv + (e.symm ⟨u, hu⟩).1 - firstTxIn S u L := by
      change (if hu' : u ∈ U then _ else τv) = _; simp [hu]
    have hf_le := firstTxIn_le_of_pos (hpos u)
    have hf_ge := one_le_firstTxIn S u L
    have hr_ge : 1 ≤ (e.symm ⟨u, hu⟩).1 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (e.symm ⟨u, hu⟩).2).1).1
    have hlr_lt : W.localRound u t < firstTxIn S u L := by
      rw [WakeUpPattern.localRound_def, hwt_u]; omega
    have hfalse :=
      schedule_eq_false_of_lt_firstTxIn (hpos u) (WakeUpPattern.localRound_pos W u t) hlr_lt
    exact Bool.false_ne_true (hfalse ▸ hSu)
  have hu_tx_at : ∀ (r : ℕ) (hr : r ∈ Rv),
      let u : U := e ⟨r, hr⟩
      u.1 ≠ v ∧ transmitsNoAck S W u.1 (τv + r - 1) ∧ transmitsAck S W u.1 (τv + r - 1) := by
    intro r hr
    let u : U := e ⟨r, hr⟩
    have hu_mem : u.1 ∈ U := u.2
    have hesymm : (e.symm ⟨u.1, hu_mem⟩).1 = r :=
      congrArg Subtype.val (e.symm_apply_apply ⟨r, hr⟩)
    have hwt_u : W.wakeTime u.1 = τv + r - firstTxIn S u.1 L := by
      change (if hu' : u.1 ∈ U then _ else τv) = _; simp [hu_mem, hesymm]
    have hf_le := firstTxIn_le_of_pos (hpos u.1)
    have hf_ge := one_le_firstTxIn S u.1 L
    have hr_ge : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hwt_le : W.wakeTime u.1 ≤ τv + r - 1 := by rw [hwt_u]; omega
    have hlr_eq : W.localRound u.1 (τv + r - 1) = firstTxIn S u.1 L := by
      rw [WakeUpPattern.localRound_def, hwt_u]; omega
    have hSu : S u.1 (W.localRound u.1 (τv + r - 1)) = true :=
      hlr_eq ▸ schedule_firstTxIn_of_pos (hpos u.1)
    have hu_act : u.1 ∈ W.active := Finset.mem_insert_of_mem hu_mem
    have hnot : u.1 ∉ succeededBeforeAck S W (τv + r - 1) := by
      rw [mem_succeededBeforeAck_iff]; rintro ⟨t', ht', hs⟩
      exact hu_no_tx_before u.1 hu_mem t' (by simpa [hesymm] using ht')
        (transmitsNoAck_of_transmitsAck ((succeedsAtAck_iff S W u.1 t').mp hs).1)
    exact ⟨fun h ↦ hv_notMem_U (h ▸ hu_mem),
      (transmitsNoAck_iff S W u.1 _).mpr ⟨⟨hu_act, hwt_le⟩, hSu⟩,
      (transmitsAck_iff S W u.1 _).mpr ⟨⟨hu_act, hwt_le, hnot⟩, hSu⟩⟩
  refine ⟨W, hv_act, hW_card, ?_, ?_⟩
  · rw [succeedsWithinNoAck_iff]
    rintro ⟨t, hwt, hlr, hs⟩
    rcases (succeedsAtNoAck_iff S W v t).mp hs with ⟨htxv, hother⟩
    have hr_mem : W.localRound v t ∈ Rv := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨WakeUpPattern.localRound_pos W v t, hlr⟩,
        ((transmitsNoAck_iff S W v t).mp htxv).2⟩
    have ht_eq : t = τv + W.localRound v t - 1 := by
      rw [WakeUpPattern.localRound_def, hwt_v]; rw [hwt_v] at hwt; omega
    rcases hu_tx_at (W.localRound v t) hr_mem with ⟨hne, htx_u, _⟩
    rw [← ht_eq] at htx_u; exact hother _ hne htx_u
  · rw [succeedsWithinAck_iff]
    rintro ⟨t, hwt, hlr, hs⟩
    rcases (succeedsAtAck_iff S W v t).mp hs with ⟨htxv, hother⟩
    have hr_mem : W.localRound v t ∈ Rv := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨WakeUpPattern.localRound_pos W v t, hlr⟩,
        ((transmitsAck_iff S W v t).mp htxv).2⟩
    have ht_eq : t = τv + W.localRound v t - 1 := by
      rw [WakeUpPattern.localRound_def, hwt_v]; rw [hwt_v] at hwt; omega
    rcases hu_tx_at (W.localRound v t) hr_mem with ⟨hne, _, htx_u⟩
    rw [← ht_eq] at htx_u; exact hother _ hne htx_u

/-- If schedule `S` solves contention resolution with acknowledgments for `k ≥ 1` within latency
`L`, then every station has at least one scheduled transmission in `[1, L]`. -/
theorem scheduledTransmissionCount_pos_of_isContentionResolutionAck {N k L : ℕ} {S : Schedule N}
    (hk : 1 ≤ k) (hCR : IsContentionResolutionAck S k L) (u : Fin N) :
    0 < scheduledTransmissionCount S u L := by
  let W : WakeUpPattern N := ⟨{u}, fun _ ↦ 0⟩
  have hres := (isContentionResolutionAck_iff S k L).mp hCR W
    (by change ({u} : Finset (Fin N)).card ≤ k; simpa using hk)
  have hsucc := (resolvesWithinAck_iff S W L).mp hres u (Finset.mem_singleton_self u)
  rcases (succeedsWithinAck_iff S W u L).mp hsucc with ⟨t, _, hlr, hs⟩
  have hSu := ((transmitsAck_iff S W u t).mp ((succeedsAtAck_iff S W u t).mp hs).1).2
  rw [scheduledTransmissionCount_def, Finset.card_pos]
  exact ⟨W.localRound u t,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨WakeUpPattern.localRound_pos W u t, hlr⟩, hSu⟩⟩

/-- If schedule `S` solves contention resolution without acknowledgments for `k ≥ 1` within
latency `L`, then every station has at least one scheduled transmission in `[1, L]`. -/
theorem scheduledTransmissionCount_pos_of_isContentionResolutionNoAck {N k L : ℕ} {S : Schedule N}
    (hk : 1 ≤ k) (hCR : IsContentionResolutionNoAck S k L) (u : Fin N) :
    0 < scheduledTransmissionCount S u L :=
  scheduledTransmissionCount_pos_of_isContentionResolutionAck hk hCR.isContentionResolutionAck u

/-- If schedule `S` solves contention resolution with acknowledgments for contention size `k ≤ N`
within latency `L`, then every station `v : Fin N` is assigned at least `k` scheduled
transmissions within its first `L` local rounds. -/
theorem scheduledTransmissionCount_ge_of_isContentionResolutionAck {N k L : ℕ} {S : Schedule N}
    (hkN : k ≤ N) (hCR : IsContentionResolutionAck S k L) (v : Fin N) :
    k ≤ scheduledTransmissionCount S v L := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · by_contra hlt; push Not at hlt
    rcases exists_wakeUpPattern_not_succeedsWithin_of_lt
      (scheduledTransmissionCount_pos_of_isContentionResolutionAck hk hCR) v
      (lt_of_lt_of_le hlt hkN) with ⟨W, hv, hcard, _, hnot_ack⟩
    have hres := (isContentionResolutionAck_iff S k L).mp hCR W (by omega)
    exact hnot_ack ((resolvesWithinAck_iff S W L).mp hres v hv)

/-- If schedule `S` solves contention resolution without acknowledgments for contention size
`k ≤ N` within latency `L`, then every station `v : Fin N` is assigned at least `k` scheduled
transmissions within its first `L` local rounds. -/
theorem scheduledTransmissionCount_ge_of_isContentionResolutionNoAck {N k L : ℕ} {S : Schedule N}
    (hkN : k ≤ N) (hCR : IsContentionResolutionNoAck S k L) (v : Fin N) :
    k ≤ scheduledTransmissionCount S v L :=
  scheduledTransmissionCount_ge_of_isContentionResolutionAck hkN hCR.isContentionResolutionAck v

/-! ### Probability that at most one independent event occurs -/

/-- The probability that at most one of a finite family `I` of mutually independent Bernoulli
events with success probabilities `p : ι → ℝ` occurs:
`∏_{j ∈ I} (1 - p_j) + ∑_{j ∈ I} p_j ∏_{i ∈ I \ {j}} (1 - p_i)`. -/
def probAtMostOne {ι : Type*} [DecidableEq ι] (I : Finset ι) (p : ι → ℝ) : ℝ :=
  (∏ j ∈ I, (1 - p j)) + ∑ j ∈ I, p j * ∏ i ∈ I.erase j, (1 - p i)

theorem probAtMostOne_def {ι : Type*} [DecidableEq ι] (I : Finset ι) (p : ι → ℝ) :
    probAtMostOne I p =
      (∏ j ∈ I, (1 - p j)) + ∑ j ∈ I, p j * ∏ i ∈ I.erase j, (1 - p i) := by rfl

@[simp, grind =]
theorem probAtMostOne_empty {ι : Type*} [DecidableEq ι] (p : ι → ℝ) :
    probAtMostOne (∅ : Finset ι) p = 1 := by simp [probAtMostOne]

/-- Decomposition of `probAtMostOne I p` into the zero-occurrence product plus
`totalRoundSuccessProb I p`. -/
theorem probAtMostOne_eq_prod_add_totalRoundSuccessProb {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (p : ι → ℝ) :
    probAtMostOne I p = (∏ j ∈ I, (1 - p j)) + totalRoundSuccessProb I p := by
  rw [probAtMostOne_def, totalRoundSuccessProb_def]
  congr 1; exact Finset.sum_congr rfl fun j hj ↦ (stationRoundSuccessProb_of_mem p hj).symm

private lemma prodProb_forall_eq_false {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (p : ι → ℝ) :
    prodProb p (fun ω ↦ ∀ j ∈ I, ω j = false) = ∏ j ∈ I, (1 - p j) := by
  rw [prodProb_def]
  let g : ι → Bool → ℝ := fun x b ↦
    if x ∈ I then (if b then 0 else 1 - p x) else (if b then p x else 1 - p x)
  have hterm : ∀ ω : ι → Bool,
      (if ∀ j ∈ I, ω j = false then prodBernoulliWeight p ω else 0) = ∏ x : ι, g x (ω x) := by
    intro ω
    split_ifs with h0
    · rw [prodBernoulliWeight_def]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ I
      · simp [g, hx, h0 x hx]
      · simp [g, hx]
    · push Not at h0
      rcases h0 with ⟨j, hjI, hj_ne⟩
      have hj_true : ω j = true := Bool.eq_true_of_not_eq_false hj_ne
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hjI, hj_true])
  calc
    (∑ ω : ι → Bool, if ∀ j ∈ I, ω j = false then prodBernoulliWeight p ω else 0)
        = ∑ ω : ι → Bool, ∏ x : ι, g x (ω x) := Finset.sum_congr rfl fun ω _ ↦ hterm ω
    _ = ∏ x : ι, ∑ b : Bool, g x b := (Fintype.prod_sum g).symm
    _ = ∏ x : ι, (if x ∈ I then 1 - p x else 1) := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          by_cases hx : x ∈ I <;> simp [g, hx]
    _ = ∏ j ∈ I, (1 - p j) := by
          rw [Finset.prod_ite_mem]
          have huniv : (Finset.univ : Finset ι) ∩ I = I := Finset.univ_inter I
          rw [huniv]

/-- Under the finite product-Bernoulli distribution `prodProb p` on `ι → Bool`, the probability
that at most one coordinate in `I` takes the value `true` equals `probAtMostOne I p`. -/
theorem prodProb_card_filter_le_one_eq_probAtMostOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (p : ι → ℝ) :
    prodProb p (fun ω ↦ (I.filter fun j ↦ ω j = true).card ≤ 1) = probAtMostOne I p := by
  let E₀ : (ι → Bool) → Prop := fun ω ↦ ∀ j ∈ I, ω j = false
  let E₁ : (ι → Bool) → Prop := fun ω ↦
    ∃ v ∈ I, ω v = true ∧ ∀ w ∈ I.erase v, ω w = false
  have hiff : ∀ ω : ι → Bool,
      ((I.filter fun j ↦ ω j = true).card ≤ 1 ↔ E₀ ω ∨ E₁ ω) ∧ ¬ (E₀ ω ∧ E₁ ω) := by
    intro ω
    refine ⟨?_, ?_⟩
    · rw [Nat.le_one_iff_eq_zero_or_eq_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.card_eq_one]
      refine or_congr ?_ ?_
      · exact forall_congr' fun j ↦ imp_congr_right fun _ ↦ (Bool.not_eq_true (ω j)).to_iff
      · constructor
        · rintro ⟨v, hv_eq⟩
          have hv_mem : v ∈ I.filter fun j ↦ ω j = true := by
            rw [hv_eq]; exact Finset.mem_singleton_self v
          rcases Finset.mem_filter.mp hv_mem with ⟨hvI, hv_true⟩
          refine ⟨v, hvI, hv_true, fun w hw ↦ ?_⟩
          rcases Finset.mem_erase.mp hw with ⟨hwv, hwI⟩
          by_contra hw_ne
          have hw_mem : w ∈ I.filter fun j ↦ ω j = true :=
            Finset.mem_filter.mpr ⟨hwI, Bool.eq_true_of_not_eq_false hw_ne⟩
          rw [hv_eq, Finset.mem_singleton] at hw_mem
          exact hwv hw_mem
        · rintro ⟨v, hvI, hv_true, hrest⟩
          refine ⟨v, ?_⟩
          ext u
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨huI, hu_true⟩
            by_contra huv
            have hfalse := hrest u (Finset.mem_erase.mpr ⟨huv, huI⟩)
            exact Bool.false_ne_true (hfalse ▸ hu_true)
          · rintro rfl
            exact ⟨hvI, hv_true⟩
    · rintro ⟨h0, v, hvI, hv_true, _⟩
      exact Bool.false_ne_true (h0 v hvI ▸ hv_true)
  have hsplit : prodProb p (fun ω ↦ (I.filter fun j ↦ ω j = true).card ≤ 1) =
      prodProb p E₀ + prodProb p E₁ := by
    rw [prodProb_def, prodProb_def, prodProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rcases hiff ω with ⟨heq, hdisj⟩
    by_cases hE₀ : E₀ ω
    · have hnotE₁ : ¬ E₁ ω := fun hE₁ ↦ hdisj ⟨hE₀, hE₁⟩
      have hcard : (I.filter fun j ↦ ω j = true).card ≤ 1 := heq.mpr (Or.inl hE₀)
      simp [hcard, hE₀, hnotE₁]
    · by_cases hE₁ : E₁ ω
      · have hcard : (I.filter fun j ↦ ω j = true).card ≤ 1 := heq.mpr (Or.inr hE₁)
        simp [hcard, hE₀, hE₁]
      · have hnot_card : ¬ (I.filter fun j ↦ ω j = true).card ≤ 1 := by
          rw [heq]; push Not; exact ⟨hE₀, hE₁⟩
        simp [hnot_card, hE₀, hE₁]
  have hE₁_eq : prodProb p E₁ = totalRoundSuccessProb I p := by
    rw [prodProb_eq_prodExpect, ← prodExpect_avgCoords p (Finset.univ : Finset ι)]
    have havg : ∀ ω : ι → Bool,
        avgCoords p (Finset.univ : Finset ι) (fun σ ↦ if E₁ σ then 1 else 0) ω =
          totalRoundSuccessProb I p := fun ω ↦
      avgCoords_ite_totalSuccess_eq p (C := Finset.univ) (V := I) (coord := fun x ↦ x)
        (fun _ _ _ _ h ↦ h) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Iff.rfl)
    rw [prodExpect_congr p havg, prodExpect_def, ← Finset.sum_mul, sum_prodBernoulliWeight_eq_one,
      one_mul]
  rw [hsplit, prodProb_forall_eq_false, hE₁_eq, probAtMostOne_eq_prod_add_totalRoundSuccessProb]

private lemma prod_one_sub_le_exp_neg_sum {ι : Type*} (A : Finset ι) (p : ι → ℝ)
    (hp1 : ∀ i ∈ A, p i ≤ 1) :
    ∏ i ∈ A, (1 - p i) ≤ Real.exp (-∑ i ∈ A, p i) := by
  have hle : ∏ i ∈ A, (1 - p i) ≤ ∏ i ∈ A, Real.exp (-p i) := by
    gcongr with i hi
    · intro j hj; linarith [hp1 j hj]
    · linarith [Real.add_one_le_exp (-p i)]
  rwa [← Real.exp_sum, Finset.sum_neg_distrib] at hle

/-- For `1 ≤ s ≤ S`, the function `x ↦ x * exp (1 - x)` satisfies
`S * exp (1 - S) ≤ s * exp (1 - s)`. -/
theorem mul_exp_one_sub_antitone {s S : ℝ} (hs1 : 1 ≤ s) (hsS : s ≤ S) :
    S * Real.exp (1 - S) ≤ s * Real.exp (1 - s) := by
  have hS_le : S ≤ s * (1 + (S - s)) := by nlinarith
  have hexp_d : 1 + (S - s) ≤ Real.exp (S - s) := by linarith [Real.add_one_le_exp (S - s)]
  have hS_exp : S ≤ s * Real.exp (S - s) :=
    hS_le.trans (mul_le_mul_of_nonneg_left hexp_d (by linarith))
  calc
    S * Real.exp (1 - S) ≤ s * Real.exp (S - s) * Real.exp (1 - S) :=
      mul_le_mul_of_nonneg_right hS_exp (Real.exp_nonneg _)
    _ = s * (Real.exp (S - s) * Real.exp (1 - S)) := by ring
    _ = s * Real.exp (1 - s) := by rw [← Real.exp_add]; ring_nf

/-- If a finite family `I` of mutually independent Bernoulli events has probabilities
`p j ∈ [0, 1]` whose sum is at least `s ≥ 1`, then `probAtMostOne I p ≤ (s + 1) * exp (1 - s)`. -/
theorem probAtMostOne_le_mul_exp {ι : Type*} [DecidableEq ι] {I : Finset ι} {p : ι → ℝ} {s : ℝ}
    (hp0 : ∀ j ∈ I, 0 ≤ p j) (hp1 : ∀ j ∈ I, p j ≤ 1) (hs1 : 1 ≤ s)
    (hs : s ≤ ∑ j ∈ I, p j) :
    probAtMostOne I p ≤ (s + 1) * Real.exp (1 - s) := by
  let S : ℝ := ∑ j ∈ I, p j
  have hterm1 : ∏ j ∈ I, (1 - p j) ≤ Real.exp (-s) :=
    (prod_one_sub_le_exp_neg_sum I p hp1).trans (Real.exp_le_exp.mpr (by linarith))
  have hterm2 : ∑ j ∈ I, p j * ∏ i ∈ I.erase j, (1 - p i) ≤ S * Real.exp (1 - S) := by
    rw [Finset.sum_mul I p (Real.exp (1 - S))]
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (hp0 j hj)
    have herase := prod_one_sub_le_exp_neg_sum (I.erase j) p
      (fun i hi ↦ hp1 i (Finset.mem_of_mem_erase hi))
    rw [Finset.sum_erase_eq_sub hj] at herase
    exact herase.trans (Real.exp_le_exp.mpr (by linarith [hp1 j hj]))
  have hterm2' := mul_exp_one_sub_antitone hs1 hs
  have hexp_le : Real.exp (-s) ≤ Real.exp (1 - s) := Real.exp_le_exp.mpr (by linarith)
  rw [probAtMostOne_def]; linarith

/-- Under `prodProb p` on `ι → Bool`, if `p j ∈ [0, 1]` for all `j ∈ I` and
`1 ≤ s ≤ ∑ j ∈ I, p j`, then the probability that at most one coordinate in `I` equals `true` is
at most `(s + 1) * exp (1 - s)`. -/
theorem prodProb_card_filter_le_one_le_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Finset ι} {p : ι → ℝ} {s : ℝ}
    (hp0 : ∀ j ∈ I, 0 ≤ p j) (hp1 : ∀ j ∈ I, p j ≤ 1) (hs1 : 1 ≤ s)
    (hs : s ≤ ∑ j ∈ I, p j) :
    prodProb p (fun ω ↦ (I.filter fun j ↦ ω j = true).card ≤ 1) ≤ (s + 1) * Real.exp (1 - s) := by
  rw [prodProb_card_filter_le_one_eq_probAtMostOne]
  exact probAtMostOne_le_mul_exp hp0 hp1 hs1 hs

/-! ### Uniform wake-up transmission probability bounds -/

/-- The probability that station `v` transmits at global round `t` (in the no-switch-off model)
when its wake-up time `τ` is chosen uniformly from `Finset.Icc 1 W_max`. -/
noncomputable def uniformWakeupTxProb {N : ℕ} (S : Schedule N) (v : Fin N) (W_max t : ℕ) : ℝ :=
  (((Finset.Icc 1 W_max).filter fun τ ↦ τ ≤ t ∧ S v (t - τ + 1) = true).card : ℝ) / (W_max : ℝ)

theorem uniformWakeupTxProb_def {N : ℕ} (S : Schedule N) (v : Fin N) (W_max t : ℕ) :
    uniformWakeupTxProb S v W_max t =
      (((Finset.Icc 1 W_max).filter fun τ ↦ τ ≤ t ∧ S v (t - τ + 1) = true).card : ℝ) /
        (W_max : ℝ) := by rfl

/-- Nonnegativity of `uniformWakeupTxProb`. -/
theorem uniformWakeupTxProb_nonneg {N : ℕ} (S : Schedule N) (v : Fin N) (W_max t : ℕ) :
    0 ≤ uniformWakeupTxProb S v W_max t := by rw [uniformWakeupTxProb_def]; positivity

/-- Upper bound `uniformWakeupTxProb S v W_max t ≤ 1`. -/
theorem uniformWakeupTxProb_le_one {N : ℕ} (S : Schedule N) (v : Fin N) (W_max t : ℕ) :
    uniformWakeupTxProb S v W_max t ≤ 1 := by
  rw [uniformWakeupTxProb_def]
  rcases Nat.eq_zero_or_pos W_max with rfl | hW
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hW)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- For any global round `t` with `L_a ≤ t ≤ W_max`, the uniform wake-up transmission probability
of station `v` at round `t` is at least `scheduledTransmissionCount S v L_a / W_max`. -/
theorem uniformWakeupTxProb_ge_of_scheduledTransmissionCount {N : ℕ} (S : Schedule N) (v : Fin N)
    {L_a W_max t : ℕ} (hLa : L_a ≤ t) (ht : t ≤ W_max) :
    (scheduledTransmissionCount S v L_a : ℝ) / (W_max : ℝ) ≤ uniformWakeupTxProb S v W_max t := by
  rw [uniformWakeupTxProb_def, scheduledTransmissionCount_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg W_max)
  have hcard :
      ((Finset.Icc 1 L_a).filter fun r ↦ S v r = true).card ≤
        ((Finset.Icc 1 W_max).filter fun τ ↦ τ ≤ t ∧ S v (t - τ + 1) = true).card := by
    refine Finset.card_le_card_of_injOn (fun r ↦ t - r + 1) ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      rcases hr with ⟨⟨hr1, hrLa⟩, hSr⟩
      have hrt : r ≤ t := hrLa.trans hLa
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      rwa [show t - (t - r + 1) + 1 = r by omega]
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂; omega
  exact_mod_cast hcard

/-- If each station `v` in a set `X` of stations has at least `a * k` scheduled transmissions
within its first `L_a` local rounds and its wake-up time is distributed uniformly in
`Finset.Icc 1 L_b` with `0 < L_b ≤ c * k^2 * b^2 / log (b * k)`, then in every round
`t ∈ Finset.Icc L_a L_b` the sum of transmission probabilities over `X` is at least
`a * |X| * log (b * k) / (c * k * b^2)`. -/
theorem sum_uniformWakeup_prob_ge {N k L_a L_b t : ℕ} {S : Schedule N} {X : Finset (Fin N)}
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < (k : ℝ))
    (hlogb : 0 < Real.log (b * (k : ℝ))) (hLb_pos : 0 < L_b)
    (hLb : (L_b : ℝ) ≤ c * (k : ℝ) ^ 2 * b ^ 2 / Real.log (b * (k : ℝ)))
    (hsched : ∀ v ∈ X, a * (k : ℝ) ≤ (scheduledTransmissionCount S v L_a : ℝ))
    (ht : t ∈ Finset.Icc L_a L_b) :
    a * (X.card : ℝ) * Real.log (b * (k : ℝ)) / (c * (k : ℝ) * b ^ 2) ≤
      ∑ v ∈ X, uniformWakeupTxProb S v L_b t := by
  rcases Finset.mem_Icc.mp ht with ⟨hLa_t, ht_Lb⟩
  have hLb_real : 0 < (L_b : ℝ) := Nat.cast_pos.mpr hLb_pos
  have hsingle : ∀ v ∈ X,
      a * Real.log (b * (k : ℝ)) / (c * (k : ℝ) * b ^ 2) ≤ uniformWakeupTxProb S v L_b t := by
    intro v hv
    have h1 : a * (k : ℝ) / (L_b : ℝ) ≤ (scheduledTransmissionCount S v L_a : ℝ) / (L_b : ℝ) :=
      div_le_div_of_nonneg_right (hsched v hv) (le_of_lt hLb_real)
    have h2 : a * (k : ℝ) / (c * (k : ℝ) ^ 2 * b ^ 2 / Real.log (b * (k : ℝ))) ≤
        a * (k : ℝ) / (L_b : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hLb_real hLb
    have h3 : a * (k : ℝ) / (c * (k : ℝ) ^ 2 * b ^ 2 / Real.log (b * (k : ℝ))) =
        a * Real.log (b * (k : ℝ)) / (c * (k : ℝ) * b ^ 2) := by
      have := ne_of_gt hk; have := ne_of_gt hb; have := ne_of_gt hc; have := ne_of_gt hlogb
      field_simp
    rw [← h3]
    exact (h2.trans h1).trans
      (uniformWakeupTxProb_ge_of_scheduledTransmissionCount S v hLa_t ht_Lb)
  calc
    a * (X.card : ℝ) * Real.log (b * (k : ℝ)) / (c * (k : ℝ) * b ^ 2)
        = ∑ _v ∈ X, (a * Real.log (b * (k : ℝ)) / (c * (k : ℝ) * b ^ 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ v ∈ X, uniformWakeupTxProb S v L_b t := Finset.sum_le_sum hsingle

/-- If `S` solves contention resolution with acknowledgments for contention size `⌈a * k⌉₊ ≤ N`
within latency `L_a`, and the wake-up times of `X` are distributed uniformly in `Finset.Icc 1 L_b`
with `0 < L_b ≤ c * k^2 * b^2 / log (b * k)`, then in every round `t ∈ Finset.Icc L_a L_b` the sum
of transmission probabilities over `X` is at least `a * |X| * log (b * k) / (c * k * b^2)`. -/
theorem sum_uniformWakeup_prob_ge_of_isContentionResolutionAck {N k L_a L_b t : ℕ}
    {S : Schedule N} {X : Finset (Fin N)} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < (k : ℝ))
    (hlogb : 0 < Real.log (b * (k : ℝ))) (hLb_pos : 0 < L_b)
    (hLb : (L_b : ℝ) ≤ c * (k : ℝ) ^ 2 * b ^ 2 / Real.log (b * (k : ℝ)))
    (haN : ⌈a * (k : ℝ)⌉₊ ≤ N) (hCR : IsContentionResolutionAck S ⌈a * (k : ℝ)⌉₊ L_a)
    (ht : t ∈ Finset.Icc L_a L_b) :
    a * (X.card : ℝ) * Real.log (b * (k : ℝ)) / (c * (k : ℝ) * b ^ 2) ≤
      ∑ v ∈ X, uniformWakeupTxProb S v L_b t := by
  refine sum_uniformWakeup_prob_ge ha hb hc hk hlogb hLb_pos hLb (fun v _ ↦ ?_) ht
  exact (Nat.le_ceil (a * (k : ℝ))).trans
    (by exact_mod_cast scheduledTransmissionCount_ge_of_isContentionResolutionAck haN hCR v)

/-! ### Initial interval deterministic pair-jamming -/

/-- If no station succeeds at any round `t ≤ T_max` in the `no-ack` model, then by strong
induction no station switches off and hence no station succeeds at any round `t ≤ T_max` in the
`ack` model either. -/
theorem not_succeedsAtAck_of_forall_not_succeedsAtNoAck {N : ℕ} {S : Schedule N}
    {W : WakeUpPattern N} {T_max : ℕ}
    (hno : ∀ t ≤ T_max, ∀ u, ¬ succeedsAtNoAck S W u t) :
    ∀ t ≤ T_max, ∀ u, ¬ succeedsAtAck S W u t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht u
    have hprior : ∀ t' < t, ∀ w, ¬ succeedsAtAck S W w t' :=
      fun t' ht' w ↦ ih t' ht' (le_of_lt (lt_of_lt_of_le ht' ht)) w
    rw [succeedsAtAck_iff_succeedsAtNoAck_of_no_prior_success hprior]
    exact hno t ht u

/-- Given a subset `Y` of `2 * m` stations (`m ≥ 1`) in which every station has a scheduled
transmission in `[1, L]` and station `v ∈ Y` maximizes `firstTxIn S · L` across `Y`, there exists
an assignment `τY : Fin N → ℕ` of wake-up times to `Y` such that `τY v = 1`, `1 ≤ τY u` for all
`u ∈ Y`, no station in `Y` transmits before global round `firstTxIn S v L`, and in every global
round `t ∈ Finset.Ico (firstTxIn S v L) (firstTxIn S v L + m)` at least two distinct stations in
`Y` have their first transmission at round `t`. -/
theorem exists_initial_pair_jamming {N L m : ℕ} {S : Schedule N} {Y : Finset (Fin N)} {v : Fin N}
    (hm : 1 ≤ m) (hvY : v ∈ Y) (hY_card : Y.card = 2 * m)
    (hpos : ∀ u ∈ Y, 0 < scheduledTransmissionCount S u L)
    (hmax : ∀ u ∈ Y, firstTxIn S u L ≤ firstTxIn S v L) :
    ∃ τY : Fin N → ℕ,
      τY v = 1 ∧
      (∀ u ∈ Y, 1 ≤ τY u) ∧
      (∀ (W : WakeUpPattern N), Y ⊆ W.active → (∀ u ∈ Y, W.wakeTime u = τY u) →
        (∀ u ∈ Y, ∀ t < firstTxIn S v L, ¬ transmitsNoAck S W u t) ∧
        (∀ t ∈ Finset.Ico (firstTxIn S v L) (firstTxIn S v L + m),
          ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ transmitsNoAck S W a t ∧ transmitsNoAck S W b t)) := by
  classical
  have hcard_sort : Fintype.card (Y.erase v) = Fintype.card (Fin (2 * m - 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin, Finset.card_erase_of_mem hvY, hY_card]
  let e : (Y.erase v) ≃ Fin (2 * m - 1) := Fintype.equivOfCardEq hcard_sort
  let idx : Fin N → ℕ := fun u ↦ if hu : u ∈ Y.erase v then (e ⟨u, hu⟩).1 + 1 else 0
  let pairIdx : Fin N → ℕ := fun u ↦ idx u / 2
  let τY : Fin N → ℕ := fun u ↦ firstTxIn S v L + pairIdx u + 1 - firstTxIn S u L
  have hidx_v : idx v = 0 := by change (if hu : v ∈ Y.erase v then _ else 0) = 0; simp
  have hpair_v : pairIdx v = 0 := by change idx v / 2 = 0; rw [hidx_v]
  have hτ_v : τY v = 1 := by
    dsimp [τY]; rw [hpair_v]; have := one_le_firstTxIn S v L; omega
  have hτ_ge_one : ∀ u ∈ Y, 1 ≤ τY u := fun u hu ↦ by
    dsimp [τY]; have := hmax u hu; omega
  have hu_no_tx_before : ∀ (W : WakeUpPattern N), (∀ u ∈ Y, W.wakeTime u = τY u) →
      ∀ u ∈ Y, ∀ t < firstTxIn S v L + pairIdx u, ¬ transmitsNoAck S W u t := by
    intro W hW_wt u hu t ht htx
    rcases (transmitsNoAck_iff S W u t).mp htx with ⟨⟨_, hwt_le⟩, hSu⟩
    have hwt_u := hW_wt u hu
    have hfu_ge := one_le_firstTxIn S u L
    have hfu_le := hmax u hu
    have hlr_lt : W.localRound u t < firstTxIn S u L := by
      rw [WakeUpPattern.localRound_def, hwt_u]; rw [hwt_u] at hwt_le
      dsimp [τY] at hwt_le ⊢; omega
    have hfalse := schedule_eq_false_of_lt_firstTxIn (hpos u hu)
      (WakeUpPattern.localRound_pos W u t) hlr_lt
    exact Bool.false_ne_true (hfalse ▸ hSu)
  have hu_tx_at_pair : ∀ (W : WakeUpPattern N), Y ⊆ W.active → (∀ u ∈ Y, W.wakeTime u = τY u) →
      ∀ u ∈ Y, transmitsNoAck S W u (firstTxIn S v L + pairIdx u) := by
    intro W hW_sub hW_wt u hu
    set t_u := firstTxIn S v L + pairIdx u
    have hwt_u := hW_wt u hu
    have hfu_ge := one_le_firstTxIn S u L
    have hfu_le := hmax u hu
    have hwt_le : W.wakeTime u ≤ t_u := by rw [hwt_u]; dsimp [τY, t_u]; omega
    have hlr_eq : W.localRound u t_u = firstTxIn S u L := by
      rw [WakeUpPattern.localRound_def, hwt_u]; dsimp [τY, t_u]; omega
    rw [transmitsNoAck_iff]
    exact ⟨⟨hW_sub hu, hwt_le⟩, hlr_eq ▸ schedule_firstTxIn_of_pos (hpos u hu)⟩
  have hexists_idx : ∀ j < 2 * m, ∃ u ∈ Y, idx u = j := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact ⟨v, hvY, hidx_v⟩
    · let w := e.symm ⟨j - 1, by omega⟩
      refine ⟨w.1, Finset.mem_of_mem_erase w.2, ?_⟩
      change (if hu : w.1 ∈ Y.erase v then (e ⟨w.1, hu⟩).1 + 1 else 0) = j
      have hw_mem : w.1 ∈ Y.erase v := w.2
      simp only [hw_mem, ↓reduceDIte]
      have hew : e ⟨w.1, hw_mem⟩ = ⟨j - 1, by omega⟩ := e.apply_symm_apply _
      rw [hew]; dsimp; omega
  refine ⟨τY, hτ_v, hτ_ge_one, fun W hW_sub hW_wt ↦ ⟨?_, ?_⟩⟩
  · intro u hu t ht; exact hu_no_tx_before W hW_wt u hu t (by omega)
  · intro t ht
    rcases Finset.mem_Ico.mp ht with ⟨ht_ge, ht_lt⟩
    set i := t - firstTxIn S v L
    have ht_eq : t = firstTxIn S v L + i := by omega
    rcases hexists_idx (2 * i) (by omega) with ⟨a, haY, hidx_a⟩
    rcases hexists_idx (2 * i + 1) (by omega) with ⟨b, hbY, hidx_b⟩
    have hpair_a : pairIdx a = i := by change idx a / 2 = i; rw [hidx_a]; omega
    have hpair_b : pairIdx b = i := by change idx b / 2 = i; rw [hidx_b]; omega
    have ha_tx := hu_tx_at_pair W hW_sub hW_wt a haY
    have hb_tx := hu_tx_at_pair W hW_sub hW_wt b hbY
    rw [hpair_a, ← ht_eq] at ha_tx; rw [hpair_b, ← ht_eq] at hb_tx
    exact ⟨a, haY, b, hbY, fun h ↦ by rw [h] at hidx_a; omega, ha_tx, hb_tx⟩

/-- Standalone initial-interval deterministic pair-jamming: for any set `Y` of `2 * m` stations
(`m ≥ 1`) in which every station has a scheduled transmission in `[1, L]` and `v ∈ Y` maximizes
`firstTxIn S · L` across `Y`, there exists a wake-up pattern `W` with `W.active = Y`,
`W.wakeTime v = 1`, and `1 ≤ W.wakeTime u` for all `u ∈ Y` such that no successful transmission
occurs in any round `t < firstTxIn S v L + m` in either the `no-ack` or `ack` model. -/
theorem exists_initial_jammed_wakeUpPattern {N L m : ℕ} {S : Schedule N} {Y : Finset (Fin N)}
    {v : Fin N} (hm : 1 ≤ m) (hvY : v ∈ Y) (hY_card : Y.card = 2 * m)
    (hpos : ∀ u ∈ Y, 0 < scheduledTransmissionCount S u L)
    (hmax : ∀ u ∈ Y, firstTxIn S u L ≤ firstTxIn S v L) :
    ∃ W : WakeUpPattern N,
      W.active = Y ∧
      W.wakeTime v = 1 ∧
      (∀ u ∈ Y, 1 ≤ W.wakeTime u) ∧
      (∀ t < firstTxIn S v L + m, ∀ u, ¬ succeedsAtNoAck S W u t) ∧
      (∀ t < firstTxIn S v L + m, ∀ u, ¬ succeedsAtAck S W u t) := by
  rcases exists_initial_pair_jamming hm hvY hY_card hpos hmax with ⟨τY, hτ_v, hτ_ge, hjam⟩
  let W : WakeUpPattern N := ⟨Y, τY⟩
  rcases hjam W (Finset.Subset.refl Y) (fun _ _ ↦ rfl) with ⟨hbefore, hpair⟩
  have hno_noack : ∀ t ≤ firstTxIn S v L + m - 1, ∀ u, ¬ succeedsAtNoAck S W u t := by
    intro t ht u hs
    have hfv := one_le_firstTxIn S v L
    rw [succeedsAtNoAck_iff] at hs
    rcases lt_or_ge t (firstTxIn S v L) with ht_lt | ht_ge
    · exact hbefore u ((transmitsNoAck_iff S W u t).mp hs.1).1.1 t ht_lt hs.1
    · rcases hpair t (Finset.mem_Ico.mpr ⟨ht_ge, by omega⟩) with ⟨a, _, b, _, hab, ha_tx, hb_tx⟩
      by_cases hau : a = u
      · exact hs.2 b (fun hbu ↦ hab (hau.trans hbu.symm)) hb_tx
      · exact hs.2 a hau ha_tx
  have hno_ack := not_succeedsAtAck_of_forall_not_succeedsAtNoAck hno_noack
  have hfv := one_le_firstTxIn S v L
  exact ⟨W, rfl, hτ_v, hτ_ge,
    fun t ht u ↦ hno_noack t (by omega) u, fun t ht u ↦ hno_ack t (by omega) u⟩

end Papers.arxiv_2209_13423
end
