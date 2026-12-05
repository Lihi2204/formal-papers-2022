module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v1), https://arxiv.org/abs/2209.13423v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_13423.UnknownAckSchedule
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Unknown Contention Resolution with Acknowledgments (`SPoRDAck` and Theorem 1.4)

This module completes Subsection 4.2 and Theorem 1.4 of De Marco, Kowalski, and Stachowiak
(`arXiv:2209.13423v1`), under
standard Lean axioms.

Building on the capped `SPoRDAck` schedule distribution, sharp `(1 / 4) * log k` good-round
density bound, acknowledgment filtration lemmas, and exact single-round conditional success
identities in `UnknownAckSchedule.lean`, we prove:

1. Single-round total success lower bound `k ^ (-1 / 2)` whenever `1 < σ(r) ≤ (1 / 4) * log k`
   (`totalRoundSuccessProb_ge_rpow_neg_half`, `avgCoords_spordAck_exists_succeedsAtAck_ge`).
2. High-probability density of low-load rounds (`σ(r) ≤ 1`) via adapted round-sliced Chernoff
   concentration (`spordAck_quarter_rounds_sigma_le_one_prob_ge_param`,
   `spordAck_quarter_rounds_sigma_le_one_prob_ge`).
3. High-probability per-station success within `⌈c * k ^ 2 / log k⌉₊ * ⌈log N⌉₊` rounds
   (`avgCoords_spordAck_succeedsAtAck_ge`, `spordAck_station_success_prob_ge_param`,
   `spordAck_station_success_prob_ge`).
4. Existence of a single deterministic `SPoRDAck` schedule resolving all wake-up patterns of
   unknown contention `2 ≤ k ≤ N` satisfying `log (log N) ≤ d * log k` within
   `⌈c * k ^ 2 / log k⌉₊ * ⌈log N⌉₊` rounds, together with the channel utilization lower bound
   `Ω(log k / (k * log N))` (`exists_spordAck_schedule_unknown_contention_ack`,
   `exists_spordAck_schedule_channelUtilization_ge`).

## Main declarations

* `Papers.arxiv_2209_13423.totalRoundSuccessProb_ge_rpow_neg_half`,
  `Papers.arxiv_2209_13423.avgCoords_spordAck_exists_succeedsAtAck_ge`:
  single-round total success lower bound `k ^ (-1 / 2)` on medium-load rounds.
* `Papers.arxiv_2209_13423.spordAck_quarter_rounds_sigma_le_one_prob_ge_param`,
  `Papers.arxiv_2209_13423.spordAck_quarter_rounds_sigma_le_one_prob_ge`:
  Lemma 4.7, both the sharp `c`-dependent bound and the literal `1 - N ^ (-4k)`
  bound.
* `Papers.arxiv_2209_13423.avgCoords_spordAck_succeedsAtAck_ge`,
  `Papers.arxiv_2209_13423.spordAck_station_success_prob_ge_param`,
  `Papers.arxiv_2209_13423.spordAck_station_success_prob_ge`:
  Lemma 4.8, both the sharp `c`-dependent bound and the literal
  `1 - 2 * N ^ (-4k)` bound.
* `Papers.arxiv_2209_13423.exists_spordAck_schedule_unknown_contention_ack`,
  `Papers.arxiv_2209_13423.exists_spordAck_schedule_channelUtilization_ge`:
  Theorem 1.4 and its `Ω(log k / (k * log N))` channel utilization corollary.

## Source correspondence

* Lemma 4.7: `spordAck_quarter_rounds_sigma_le_one_prob_ge_param`,
  `spordAck_quarter_rounds_sigma_le_one_prob_ge`.
* Lemma 4.8: `spordAck_station_success_prob_ge_param`,
  `spordAck_station_success_prob_ge`.
* Theorem 1.4: `exists_spordAck_schedule_unknown_contention_ack`,
  `exists_spordAck_schedule_channelUtilization_ge`.

## Formalization Notes

* Lemma 4.7 in the source relies on Lemma 4.6's threshold `4 * √2 * log k` to
  claim conditional total round success probability `q_r ≥ k ^ (-1 / 2)`, which can fail at
  `σ ≤ 4 * √2 * log k` (see `spordAck_four_sqrt_two_thinning_counterexample` in
  `UnknownAckSchedule.lean`). Using the sharp threshold `(1 / 4) * log k` established in
  `card_spordAck_rounds_sigma_le_quarter_ge` repairs the thinning bound cleanly and yields
  Lemma 4.7, Lemma 4.8, and Theorem 1.4 with zero loss in asymptotic latency or channel
  utilization.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Elementary analytic and combinatorial inequalities -/

private lemma half_le_log_two_ack : (1 / 2 : ℝ) ≤ Real.log 2 :=
  (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le

private lemma log_two_lt_one_ack : Real.log 2 < 1 :=
  Real.log_two_lt_d9.trans (by norm_num)

private lemma log_le_two_mul_sqrt {k : ℕ} (hk : 2 ≤ k) :
    Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlog_sq : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt hk_pos.le]
    rw [Real.log_pow]; norm_num
  have hle := Real.log_le_sub_one_of_pos hsqrt_pos
  linarith

private lemma nat_choose_le_pow_ack (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.choose_succ_succ']
      have h1 : n.choose k ≤ (n + 1) ^ k :=
        (ih k).trans (Nat.pow_le_pow_left (Nat.le_succ n) k)
      have h2 : n.choose (k + 1) ≤ n * (n + 1) ^ k := by
        calc n.choose (k + 1) ≤ n ^ (k + 1) := ih (k + 1)
          _ = n * n ^ k := by rw [pow_succ']
          _ ≤ n * (n + 1) ^ k := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) k)
      calc n.choose k + n.choose (k + 1) ≤ (n + 1) ^ k + n * (n + 1) ^ k := Nat.add_le_add h1 h2
        _ = (n + 1) ^ (k + 1) := by ring

private lemma card_filter_range_eq_Icc (L : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range L).filter fun s ↦ P (s + 1)).card =
      ((Finset.Icc 1 L).filter fun r ↦ P r).card := by
  have hbij : ((Finset.range L).filter fun s ↦ P (s + 1)).image (fun s ↦ s + 1) =
      (Finset.Icc 1 L).filter fun r ↦ P r := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨s, ⟨hsL, hP⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, hP⟩
    · rintro ⟨⟨hr1, hrL⟩, hP⟩
      exact ⟨r - 1, ⟨by omega, by simpa [Nat.sub_add_cancel hr1] using hP⟩,
        Nat.sub_add_cancel hr1⟩
  have hinj : Set.InjOn (fun s : ℕ ↦ s + 1) ((Finset.range L).filter fun s ↦ P (s + 1)) :=
    fun _ _ _ _ h ↦ Nat.succ.inj h
  rw [← Finset.card_image_of_injOn hinj, hbij]

/-! ### Single-round total success lower bound on medium-load rounds -/

/-- Whenever every station in `V` transmits with probability in `[0, 1 / 2]` and the total load
satisfies `1 < roundSigma V p ≤ (1 / 4) * log k` (`k ≥ 2`), the total single-round success
probability is at least `k ^ (-1 / 2)`. -/
theorem totalRoundSuccessProb_ge_rpow_neg_half {α : Type*} [DecidableEq α] {V : Finset α}
    {p : α → ℝ} {k : ℕ} (hk : 2 ≤ k) (hp0 : ∀ w ∈ V, 0 ≤ p w) (hp1 : ∀ w ∈ V, p w ≤ 1 / 2)
    (hσ_gt : 1 < roundSigma V p) (hσ_le : roundSigma V p ≤ (1 / 4 : ℝ) * Real.log (k : ℝ)) :
    (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ totalRoundSuccessProb V p := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
      (half_le_log_two_ack.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk)))
  have hlog_quarter : -(2 : ℝ) ≤ Real.log (1 / 4 : ℝ) := by
    have h4 : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
    rw [h4, Real.log_inv, Real.log_pow]
    push_cast
    linarith [log_two_lt_one_ack]
  have hrpow_k : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 / 4 : ℝ) ^ ((1 / 4 : ℝ) * Real.log (k : ℝ)) := by
    rw [Real.rpow_def_of_pos hk_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hrpow_σ : (1 / 4 : ℝ) ^ ((1 / 4 : ℝ) * Real.log (k : ℝ)) ≤
      (1 / 4 : ℝ) ^ (roundSigma V p) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hσ_le
  have hmul : (1 / 4 : ℝ) ^ (roundSigma V p) ≤
      roundSigma V p * (1 / 4 : ℝ) ^ (roundSigma V p) := by
    have hnn : 0 ≤ (1 / 4 : ℝ) ^ (roundSigma V p) := Real.rpow_nonneg (by norm_num) _
    nlinarith
  exact hrpow_k.trans (hrpow_σ.trans (hmul.trans (totalRoundSuccessProb_ge hp0 hp1)))

/-- Conditional on coordinates strictly before global round `W.wakeTime v + s`, whenever
`1 < spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) ≤ (1 / 4) * log k` (`T ≥ 1`,
`k ≥ 2`), the single-round probability that some station succeeds in the acknowledgment setting is
at least `k ^ (-1 / 2)`. -/
theorem avgCoords_spordAck_exists_succeedsAtAck_ge {N k T : ℕ} {c : ℝ} (W : WakeUpPattern N)
    (hT : 1 ≤ T) (hk : 2 ≤ k) (v : Fin N) (s : ℕ) (ω : SpordAckArray N c T)
    (hσ_gt : 1 < spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1))
    (hσ_le : spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) ≤
      (1 / 4 : ℝ) * Real.log (k : ℝ)) :
    (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      avgCoords (spordAckCoordProb N c T)
        (Finset.univ.filter fun x : SpordAckCoord N c T ↦ spordAckCoordTime W x = W.wakeTime v + s)
        (fun σ ↦ if ∃ u, succeedsAtAck (spordAckSchedule σ) W u (W.wakeTime v + s) then 1 else 0)
        ω := by
  rw [avgCoords_spordAck_exists_succeedsAtAck_eq W hT (W.wakeTime v + s) ω]
  have hσ_eq : spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) =
      roundSigma (activeStationsAck (spordAckSchedule ω) W (W.wakeTime v + s))
        (fun u ↦ spordAckLocalProb N c T (W.localRound u (W.wakeTime v + s))) := by
    rw [spordAckRelativeSigma_eq_roundSigma, show W.wakeTime v + (s + 1) - 1 = W.wakeTime v + s by
      omega]
  rw [hσ_eq] at hσ_gt hσ_le
  exact totalRoundSuccessProb_ge_rpow_neg_half hk
    (fun _ _ ↦ spordAckLocalProb_nonneg N c T _)
    (fun _ _ ↦ spordAckLocalProb_le_half N c T _) hσ_gt hσ_le

/-! ### High-probability low-load round density -/

/-- Parametric low-load round density bound: for `c ≥ max 65536 (4096 * (d + 10))`, `N ≥ 2`,
`k ≥ 2` with `log (log N) ≤ d * log k`, any wake-up pattern `W` of at most `k` active stations,
and any station `v`, with probability at least `1 - N ^ (-(c / 64) * k)` at least
`(L + 3) / 4` local rounds `r ∈ [1, L]` (`L = ⌈c * k ^ 2 / log k⌉₊ * ⌈log N⌉₊`) satisfy
`spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1`. -/
theorem spordAck_quarter_rounds_sigma_le_one_prob_ge_param {N k : ℕ} {d c : ℝ}
    (hc : max 65536 (4096 * (d + 10)) ≤ c)
    (hN : 2 ≤ N) (hk2 : 2 ≤ k)
    (hlogN : Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ))
    (W : WakeUpPattern N) (hcard : W.active.card ≤ k) (v : Fin N) :
    let T := Nat.ceil (Real.log (N : ℝ))
    let L := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T
    1 - (N : ℝ) ^ (-(c / 64) * (k : ℝ)) ≤
      spordAckProb (N := N) (c := c) (T := T) fun ω ↦
        (L + 3) / 4 ≤
          ((Finset.Icc 1 L).filter fun r ↦
            spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1).card := by
  intro T L
  set i_max := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ))
  set L₀ := (L + 3) / 4
  set p₀ : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ))
  have hc_ge : 65536 ≤ c := (le_max_left _ _).trans hc
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
    half_le_log_two_ack.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk2))
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two_ack.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hp₀_nn : 0 ≤ p₀ := Real.rpow_nonneg hk_pos.le _
  have hp₀_le1 : p₀ ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
  have hp₀_mul_sqrt : p₀ * Real.sqrt (k : ℝ) = 1 := by
    dsimp [p₀]
    rw [Real.rpow_neg hk_pos.le, ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hk_pos).ne'
  have hL₀_ge_L_div4 : (L : ℝ) / 4 ≤ (L₀ : ℝ) := by
    have hnat : L ≤ 4 * L₀ := by dsimp [L₀]; omega
    have hreal : (L : ℝ) ≤ 4 * (L₀ : ℝ) := by exact_mod_cast hnat
    linarith
  have hL_logk : c * (k : ℝ) ^ 2 * Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (k : ℝ) := by
    have hi : c * (k : ℝ) ^ 2 ≤ (i_max : ℝ) * Real.log (k : ℝ) :=
      (div_le_iff₀ (by linarith)).mp (Nat.le_ceil _)
    have hT_ge : Real.log (N : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
    calc c * (k : ℝ) ^ 2 * Real.log (N : ℝ)
        ≤ ((i_max : ℝ) * Real.log (k : ℝ)) * (T : ℝ) :=
          mul_le_mul hi hT_ge (by linarith) (by positivity)
      _ = (L : ℝ) * Real.log (k : ℝ) := by dsimp [L, i_max]; push_cast; ring
  have hmu_ge : (c / 8) * (k : ℝ) * Real.log (N : ℝ) ≤ p₀ * (L₀ : ℝ) := by
    have h1 : c * (k : ℝ) ^ 2 * Real.log (N : ℝ) ≤ 4 * (L₀ : ℝ) * Real.log (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hL₀_ge_L_div4 (by linarith : 0 ≤ Real.log (k : ℝ))
      linarith
    have h2 : 4 * (L₀ : ℝ) * Real.log (k : ℝ) ≤ 8 * (L₀ : ℝ) * Real.sqrt (k : ℝ) := by
      have hlog := log_le_two_mul_sqrt hk2
      have hL₀_nn : (0 : ℝ) ≤ (L₀ : ℝ) := by positivity
      nlinarith
    have h3 : c * (k : ℝ) ^ 2 * Real.log (N : ℝ) ≤ 8 * (L₀ : ℝ) * Real.sqrt (k : ℝ) :=
      h1.trans h2
    have hdiv : c * (k : ℝ) ^ 2 * Real.log (N : ℝ) * p₀ ≤ 8 * (L₀ : ℝ) := by
      calc c * (k : ℝ) ^ 2 * Real.log (N : ℝ) * p₀
          ≤ (8 * (L₀ : ℝ) * Real.sqrt (k : ℝ)) * p₀ :=
            mul_le_mul_of_nonneg_right h3 hp₀_nn
        _ = 8 * (L₀ : ℝ) * (p₀ * Real.sqrt (k : ℝ)) := by ring
        _ = 8 * (L₀ : ℝ) := by rw [hp₀_mul_sqrt, mul_one]
    have hfinal : c * (k : ℝ) * Real.log (N : ℝ) ≤ 8 * (p₀ * (L₀ : ℝ)) := by
      have hmul_p : c * (k : ℝ) * Real.log (N : ℝ) * Real.sqrt (k : ℝ) ≤
          8 * (p₀ * (L₀ : ℝ)) * Real.sqrt (k : ℝ) := by
        have hsq_k : p₀ * (k : ℝ) = Real.sqrt (k : ℝ) := by
          calc p₀ * (k : ℝ) = p₀ * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
                rw [Real.mul_self_sqrt hk_pos.le]
            _ = (p₀ * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) := by ring
            _ = Real.sqrt (k : ℝ) := by rw [hp₀_mul_sqrt, one_mul]
        have hLHS2 : c * (k : ℝ) * Real.log (N : ℝ) * Real.sqrt (k : ℝ) =
            c * (k : ℝ) ^ 2 * Real.log (N : ℝ) * p₀ := by
          rw [← hsq_k]; ring
        have hRHS2 : 8 * (p₀ * (L₀ : ℝ)) * Real.sqrt (k : ℝ) = 8 * (L₀ : ℝ) := by
          calc 8 * (p₀ * (L₀ : ℝ)) * Real.sqrt (k : ℝ)
              = 8 * (L₀ : ℝ) * (p₀ * Real.sqrt (k : ℝ)) := by ring
            _ = 8 * (L₀ : ℝ) := by rw [hp₀_mul_sqrt, mul_one]
        rw [hLHS2, hRHS2]
        exact hdiv
      exact le_of_mul_le_mul_right hmul_p (Real.sqrt_pos.mpr hk_pos)
    linarith
  have hk_mu : (k : ℝ) ≤ p₀ * (L₀ : ℝ) / 2 := by
    have hc_log : (2 : ℝ) ≤ (c / 8) * Real.log (N : ℝ) := by nlinarith
    have hmul : 2 * (k : ℝ) ≤ (c / 8) * Real.log (N : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hc_log hk_pos.le
    linarith
  let t : ℕ → ℕ := fun s ↦ W.wakeTime v + s
  let A : ℕ → SpordAckArray N c T → Prop := fun s ω ↦
    1 < spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) ∧
      spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) ≤ (1 / 4 : ℝ) * Real.log (k : ℝ)
  let E : ℕ → SpordAckArray N c T → Prop := fun s ω ↦
    ∃ u, succeedsAtAck (spordAckSchedule ω) W u (t s)
  have hA_dep : ∀ s < L, DependsBefore (spordAckCoordTime (c := c) (T := T) W) (t s)
      (fun ω ↦ decide (A s ω)) := by
    intro s _
    rw [dependsBefore_iff]
    intro ω₁ ω₂ hlt
    have hσ := (dependsBefore_iff _ _ _).mp
      (dependsBefore_spordAckRelativeSigma (c := c) (T := T) W v (s + 1))
      (fun x hx ↦ hlt x (by dsimp [t]; omega))
    simp [A, hσ]
  have hE_dep : ∀ s < L, DependsLe (spordAckCoordTime (c := c) (T := T) W) (t s)
      (fun ω ↦ decide (E s ω)) :=
    fun s _ ↦ dependsLe_exists_succeedsAtAck_spordAckSchedule W (t s)
  have hcond : ∀ s < L, ∀ ω, A s ω →
      p₀ ≤ avgCoords (spordAckCoordProb N c T)
        (Finset.univ.filter fun x : SpordAckCoord N c T ↦ spordAckCoordTime W x = t s)
        (fun σ ↦ if E s σ then 1 else 0) ω := by
    intro s _ ω hAs
    exact avgCoords_spordAck_exists_succeedsAtAck_ge W hT1 hk2 v s ω hAs.1 hAs.2
  have hadapt := prodProb_adapted_le_succ_le_exp
    (p := spordAckCoordProb N c T)
    (fun _ ↦ spordAckCoordProb_nonneg _) (fun _ ↦ spordAckCoordProb_le_one _)
    (spordAckCoordTime W) (M := L) (L₀ := L₀) (k := k) (p₀ := p₀)
    hp₀_nn hp₀_le1 hk_mu (G₀ := fun _ ↦ True) t A E
    (fun s _ ↦ by dsimp [t]; omega)
    (fun _ ↦ dependsBefore_const _ _ _)
    hA_dep hE_dep hcond
  rw [prodProb_true, mul_one] at hadapt
  have hI_card : (L + 1) / 2 ≤
      ((Finset.Icc 1 L).filter fun r ↦
        spordAckUpperSigma W c T v r ≤ (1 / 4 : ℝ) * Real.log (k : ℝ)).card :=
    card_spordAck_rounds_sigma_le_quarter_ge hc hN hk2 hlogN W hcard v
  have himp : ∀ ω : SpordAckArray N c T,
      ¬ L₀ ≤ ((Finset.Icc 1 L).filter fun r ↦
          spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1).card →
        True ∧ L₀ ≤ ((Finset.range L).filter fun s ↦ A s ω).card ∧
          ((Finset.range L).filter fun s ↦ A s ω ∧ E s ω).card ≤ k := by
    intro ω hbad
    refine ⟨trivial, ?_, ?_⟩
    · set I := (Finset.Icc 1 L).filter fun r ↦
        spordAckUpperSigma W c T v r ≤ (1 / 4 : ℝ) * Real.log (k : ℝ)
      set G := (Finset.Icc 1 L).filter fun r ↦
        spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1
      have hsub : I \ G ⊆ (Finset.Icc 1 L).filter fun r ↦
          1 < spordAckRelativeSigma (spordAckSchedule ω) W c T v r ∧
            spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤
              (1 / 4 : ℝ) * Real.log (k : ℝ) := by
        intro r hr
        rcases Finset.mem_sdiff.mp hr with ⟨hrI, hrG⟩
        rcases Finset.mem_filter.mp hrI with ⟨hrIcc, hup⟩
        have hgt : 1 < spordAckRelativeSigma (spordAckSchedule ω) W c T v r := by
          by_contra hle; push Not at hle
          exact hrG (Finset.mem_filter.mpr ⟨hrIcc, hle⟩)
        exact Finset.mem_filter.mpr ⟨hrIcc, hgt,
          (spordAckRelativeSigma_le_spordAckUpperSigma (spordAckSchedule ω) W c T v r).trans hup⟩
      have hdiff : I.card ≤ (I \ G).card + G.card := Finset.card_le_card_sdiff_add_card
      have hL₀_le_diff : L₀ ≤ (I \ G).card := by dsimp [L₀] at hbad ⊢; omega
      have hcard_eq : ((Finset.range L).filter fun s ↦ A s ω).card =
          ((Finset.Icc 1 L).filter fun r ↦
            1 < spordAckRelativeSigma (spordAckSchedule ω) W c T v r ∧
              spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤
                (1 / 4 : ℝ) * Real.log (k : ℝ)).card :=
        card_filter_range_eq_Icc L fun r ↦
          1 < spordAckRelativeSigma (spordAckSchedule ω) W c T v r ∧
            spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ (1 / 4 : ℝ) * Real.log (k : ℝ)
      rw [hcard_eq]
      exact hL₀_le_diff.trans (Finset.card_le_card hsub)
    · have hsub : (Finset.range L).filter (fun s ↦ A s ω ∧ E s ω) ⊆
          (Finset.range L).filter (fun s ↦ E s ω) := by
        intro s hs
        simp only [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, hs.2.2⟩
      have hinj : Set.InjOn t ((Finset.range L).filter fun s ↦ E s ω) := fun _ _ _ _ h ↦ by
        dsimp [t] at h; omega
      have himg : ((Finset.range L).filter fun s ↦ E s ω).image t =
          ((Finset.range L).image t).filter fun t' ↦
            ∃ u, succeedsAtAck (spordAckSchedule ω) W u t' := by
        ext t'
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, E]
        constructor
        · rintro ⟨s, ⟨hsL, hEs⟩, rfl⟩; exact ⟨⟨s, hsL, rfl⟩, hEs⟩
        · rintro ⟨⟨s, hsL, rfl⟩, hEs⟩; exact ⟨s, ⟨hsL, hEs⟩, rfl⟩
      calc ((Finset.range L).filter fun s ↦ A s ω ∧ E s ω).card
          ≤ ((Finset.range L).filter fun s ↦ E s ω).card := Finset.card_le_card hsub
        _ = (((Finset.range L).image t).filter fun t' ↦
              ∃ u, succeedsAtAck (spordAckSchedule ω) W u t').card := by
            rw [← Finset.card_image_of_injOn hinj, himg]
        _ ≤ W.active.card := card_filter_exists_succeedsAtAck_le (spordAckSchedule ω) W _
        _ ≤ k := hcard
  have hfail_le :
      spordAckProb (N := N) (c := c) (T := T) (fun ω ↦
          ¬ L₀ ≤ ((Finset.Icc 1 L).filter fun r ↦
              spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1).card) ≤
        (N : ℝ) ^ (-(c / 64) * (k : ℝ)) := by
    rw [spordAckProb_def]
    refine (prodProb_mono (fun _ ↦ spordAckCoordProb_nonneg _)
      (fun _ ↦ spordAckCoordProb_le_one _) himp).trans (hadapt.trans ?_)
    rw [Real.rpow_def_of_pos hN_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [spordAckProb_def, prodProb_not] at hfail_le
  rw [spordAckProb_def]; linarith

/-- Low-load round density bound with literal exponent `-4 * k`: under the hypotheses of
`spordAck_quarter_rounds_sigma_le_one_prob_ge_param`, with probability at least
`1 - N ^ (-4 * k)` at least `(L + 3) / 4` local rounds `r ∈ [1, L]` satisfy
`spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1`. -/
theorem spordAck_quarter_rounds_sigma_le_one_prob_ge {N k : ℕ} {d c : ℝ}
    (hc : max 65536 (4096 * (d + 10)) ≤ c)
    (hN : 2 ≤ N) (hk2 : 2 ≤ k)
    (hlogN : Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ))
    (W : WakeUpPattern N) (hcard : W.active.card ≤ k) (v : Fin N) :
    let T := Nat.ceil (Real.log (N : ℝ))
    let L := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T
    1 - (N : ℝ) ^ (-4 * (k : ℝ)) ≤
      spordAckProb (N := N) (c := c) (T := T) fun ω ↦
        (L + 3) / 4 ≤
          ((Finset.Icc 1 L).filter fun r ↦
            spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1).card := by
  intro T L
  have hc_ge : 65536 ≤ c := (le_max_left _ _).trans hc
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hrpow_le : (N : ℝ) ^ (-(c / 64) * (k : ℝ)) ≤ (N : ℝ) ^ (-4 * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  linarith [spordAck_quarter_rounds_sigma_le_one_prob_ge_param hc hN hk2 hlogN W hcard v]

/-! ### High-probability per-station success -/

/-- Single-round conditional station success lower bound on low-load rounds: for `c ≥ 4`,
`2 ≤ k ≤ N`, `T ≥ 1`, `s < ⌈c * k ^ 2 / log k⌉₊ * T`, if station `v` is active at
`W.wakeTime v + s` and `spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) ≤ 1`, then the
conditional success probability of `v` at round `W.wakeTime v + s` is at least
`log k / (4 * k * √c)`. -/
theorem avgCoords_spordAck_succeedsAtAck_ge {N k T : ℕ} {c : ℝ} (hc : 4 ≤ c) (hk2 : 2 ≤ k)
    (hkN : k ≤ N) (hT : 1 ≤ T) (W : WakeUpPattern N) (v : Fin N) {s : ℕ}
    (hs : s < Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T) (ω : SpordAckArray N c T)
    (hv_act : v ∈ activeStationsAck (spordAckSchedule ω) W (W.wakeTime v + s))
    (hσ : spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) ≤ 1) :
    Real.log (k : ℝ) / (4 * (k : ℝ) * Real.sqrt c) ≤
      avgCoords (spordAckCoordProb N c T)
        (Finset.univ.filter fun x : SpordAckCoord N c T ↦ spordAckCoordTime W x = W.wakeTime v + s)
        (fun σ ↦ if succeedsAtAck (spordAckSchedule σ) W v (W.wakeTime v + s) then 1 else 0) ω := by
  rw [avgCoords_spordAck_succeedsAtAck_eq W hT v (W.wakeTime v + s) ω]
  set t := W.wakeTime v + s
  set V := activeStationsAck (spordAckSchedule ω) W t
  set p : Fin N → ℝ := fun u ↦ spordAckLocalProb N c T (W.localRound u t)
  set L := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr (by linarith)
  have hpv_ge : Real.log (k : ℝ) / ((k : ℝ) * Real.sqrt c) ≤ p v := by
    dsimp [p, t]
    rw [WakeUpPattern.localRound_add]
    exact (spordAckLocalProb_ceil_ge hc hk2 hkN hT).trans
      (spordAckLocalProb_antitone hT (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ L))
  have hpv_pos : 0 < p v := lt_of_lt_of_le (by positivity) hpv_ge
  have hσ_eq : roundSigma V p = spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) := by
    rw [spordAckRelativeSigma_eq_roundSigma]
    simp [V, p, t]
  have hgt := stationRoundSuccessProb_gt (V := V) (p := p) (v := v) hv_act hpv_pos
    (fun _ _ ↦ spordAckLocalProb_nonneg N c T _)
    (fun _ _ ↦ spordAckLocalProb_le_half N c T _)
  have hrpow : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (roundSigma V p) := by
    calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 4 : ℝ) ^ (roundSigma V p) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by rw [hσ_eq]; exact hσ)
  calc Real.log (k : ℝ) / (4 * (k : ℝ) * Real.sqrt c)
      = (Real.log (k : ℝ) / ((k : ℝ) * Real.sqrt c)) * (1 / 4 : ℝ) := by ring
    _ ≤ p v * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hpv_ge (by norm_num)
    _ ≤ p v * (1 / 4 : ℝ) ^ (roundSigma V p) := mul_le_mul_of_nonneg_left hrpow hpv_pos.le
    _ ≤ stationRoundSuccessProb V p v := hgt.le

/-- Parametric per-station success probability bound: for `c ≥ max 65536 (4096 * (d + 10))`,
`2 ≤ k ≤ N` with `log (log N) ≤ d * log k`, any wake-up pattern `W` of at most `k` active
stations, and `v ∈ W.active`, Protocol `SPoRDAck` allows `v` to transmit successfully within
`L = ⌈c * k ^ 2 / log k⌉₊ * ⌈log N⌉₊` rounds with probability at least
`1 - 2 * N ^ (-(√c / 16) * k)`. -/
theorem spordAck_station_success_prob_ge_param {N k : ℕ} {d c : ℝ}
    (hc : max 65536 (4096 * (d + 10)) ≤ c)
    (hN : 2 ≤ N) (hk2 : 2 ≤ k) (hkN : k ≤ N)
    (hlogN : Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ))
    (W : WakeUpPattern N) (hcard : W.active.card ≤ k) {v : Fin N} (hv : v ∈ W.active) :
    let T := Nat.ceil (Real.log (N : ℝ))
    let L := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T
    1 - 2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ)) ≤
      spordAckProb (N := N) (c := c) (T := T)
        (fun ω ↦ succeedsWithinAck (spordAckSchedule ω) W v L) := by
  intro T L
  set i_max := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ))
  set L₀ := (L + 3) / 4
  set q₀ : ℝ := Real.log (k : ℝ) / (4 * (k : ℝ) * Real.sqrt c)
  have hc_ge : 65536 ≤ c := (le_max_left _ _).trans hc
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
    half_le_log_two_ack.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk2))
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two_ack.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hsqrt_ge : 256 ≤ Real.sqrt c := by
    calc (256 : ℝ) = Real.sqrt ((256 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt c := Real.sqrt_le_sqrt (by linarith)
  have hq₀_nn : 0 ≤ q₀ := by positivity
  have hq₀_lt : q₀ < 1 := by
    have hlog_lt_k : Real.log (k : ℝ) < (k : ℝ) :=
      (Real.log_le_sub_one_of_pos hk_pos).trans_lt (by linarith)
    exact (div_lt_one (by positivity)).mpr (by nlinarith)
  let t : ℕ → ℕ := fun s ↦ W.wakeTime v + s
  let A : ℕ → SpordAckArray N c T → Prop := fun s ω ↦
    v ∈ activeStationsAck (spordAckSchedule ω) W (t s) ∧
      spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) ≤ 1
  let E : ℕ → SpordAckArray N c T → Prop := fun s ω ↦
    succeedsAtAck (spordAckSchedule ω) W v (t s)
  have hA_dep : ∀ s < L, DependsBefore (spordAckCoordTime (c := c) (T := T) W) (t s)
      (fun ω ↦ decide (A s ω)) := by
    intro s _
    rw [dependsBefore_iff]
    intro ω₁ ω₂ hlt
    have hact := (dependsBefore_iff _ _ _).mp
      (dependsBefore_activeStationsAck_spordAckSchedule (c := c) (T := T) W (t s)) hlt
    have hσ := (dependsBefore_iff _ _ _).mp
      (dependsBefore_spordAckRelativeSigma (c := c) (T := T) W v (s + 1))
      (fun x hx ↦ hlt x (by dsimp [t]; omega))
    simp only [A, hact, hσ]
  have hE_dep : ∀ s < L, DependsLe (spordAckCoordTime (c := c) (T := T) W) (t s)
      (fun ω ↦ decide (E s ω)) :=
    fun s _ ↦ dependsLe_succeedsAtAck_spordAckSchedule W v (t s)
  have hcond : ∀ s < L, ∀ ω, A s ω →
      q₀ ≤ avgCoords (spordAckCoordProb N c T)
        (Finset.univ.filter fun x : SpordAckCoord N c T ↦ spordAckCoordTime W x = t s)
        (fun σ ↦ if E s σ then 1 else 0) ω := by
    intro s hsL ω hAs
    exact avgCoords_spordAck_succeedsAtAck_ge (by linarith) hk2 hkN hT1 W v hsL ω hAs.1 hAs.2
  have hadapt := prodProb_adapted_zero_succ_le_pow
    (p := spordAckCoordProb N c T)
    (fun _ ↦ spordAckCoordProb_nonneg _) (fun _ ↦ spordAckCoordProb_le_one _)
    (spordAckCoordTime W) (M := L) (L₀ := L₀) (q₀ := q₀)
    hq₀_nn hq₀_lt (G₀ := fun _ ↦ True) t A E
    (fun s _ ↦ by dsimp [t]; omega)
    (fun _ ↦ dependsBefore_const _ _ _)
    hA_dep hE_dep hcond
  rw [prodProb_true, mul_one] at hadapt
  have hpow_le : (1 - q₀) ^ L₀ ≤ (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ)) := by
    have hL₀_ge : (L : ℝ) / 4 ≤ (L₀ : ℝ) := by
      have hnat : L ≤ 4 * L₀ := by dsimp [L₀]; omega
      have hreal : (L : ℝ) ≤ 4 * (L₀ : ℝ) := by exact_mod_cast hnat
      linarith
    have hL_ge : c * (k : ℝ) ^ 2 * Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (k : ℝ) := by
      have hi : c * (k : ℝ) ^ 2 ≤ (i_max : ℝ) * Real.log (k : ℝ) :=
        (div_le_iff₀ (by linarith)).mp (Nat.le_ceil _)
      have hT_ge : Real.log (N : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
      calc c * (k : ℝ) ^ 2 * Real.log (N : ℝ)
          ≤ ((i_max : ℝ) * Real.log (k : ℝ)) * (T : ℝ) :=
            mul_le_mul hi hT_ge (by linarith) (by positivity)
        _ = (L : ℝ) * Real.log (k : ℝ) := by dsimp [L, i_max]; push_cast; ring
    have hqL₀ : (Real.sqrt c / 16) * (k : ℝ) * Real.log (N : ℝ) ≤ q₀ * (L₀ : ℝ) := by
      have h1 : c * (k : ℝ) ^ 2 * Real.log (N : ℝ) ≤ 4 * (L₀ : ℝ) * Real.log (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hL₀_ge (by linarith : 0 ≤ Real.log (k : ℝ))
        linarith
      have hden_pos : 0 < 16 * (k : ℝ) * Real.sqrt c := by positivity
      have hdiv := div_le_div_of_nonneg_right h1 hden_pos.le
      have hLHS : c * (k : ℝ) ^ 2 * Real.log (N : ℝ) / (16 * (k : ℝ) * Real.sqrt c) =
          (Real.sqrt c / 16) * (k : ℝ) * Real.log (N : ℝ) := by
        have hc_eq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (by linarith)
        calc c * (k : ℝ) ^ 2 * Real.log (N : ℝ) / (16 * (k : ℝ) * Real.sqrt c)
            = (Real.sqrt c * Real.sqrt c) * (k : ℝ) ^ 2 * Real.log (N : ℝ) /
                (16 * (k : ℝ) * Real.sqrt c) := by rw [hc_eq]
          _ = (Real.sqrt c / 16) * (k : ℝ) * Real.log (N : ℝ) := by
              field_simp [hk_pos.ne', (by linarith : Real.sqrt c ≠ 0)]
      have hRHS : 4 * (L₀ : ℝ) * Real.log (k : ℝ) / (16 * (k : ℝ) * Real.sqrt c) =
          q₀ * (L₀ : ℝ) := by
        dsimp [q₀]
        field_simp [hk_pos.ne', (by linarith : Real.sqrt c ≠ 0)]; ring
      rwa [hLHS, hRHS] at hdiv
    have h1_le : 1 - q₀ ≤ Real.exp (-q₀) := by linarith [Real.add_one_le_exp (-q₀)]
    calc (1 - q₀) ^ L₀ ≤ (Real.exp (-q₀)) ^ L₀ := pow_le_pow_left₀ (by linarith) h1_le L₀
      _ = Real.exp (-q₀ * (L₀ : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (Real.log (N : ℝ) * (-(Real.sqrt c / 16) * (k : ℝ))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ)) := (Real.rpow_def_of_pos hN_pos _).symm
  let FewLow : SpordAckArray N c T → Prop := fun ω ↦
    ¬ L₀ ≤ ((Finset.Icc 1 L).filter fun r ↦
      spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1).card
  let ZeroSucc : SpordAckArray N c T → Prop := fun ω ↦
    True ∧ L₀ ≤ ((Finset.range L).filter fun s ↦ A s ω).card ∧
      ∀ s < L, A s ω → ¬ E s ω
  have hsplit : ∀ ω : SpordAckArray N c T,
      ¬ succeedsWithinAck (spordAckSchedule ω) W v L → FewLow ω ∨ ZeroSucc ω := by
    intro ω hfail
    by_cases hfew : FewLow ω
    · exact Or.inl hfew
    · refine Or.inr ⟨trivial, ?_, ?_⟩
      · have hge : L₀ ≤ ((Finset.Icc 1 L).filter fun r ↦
            spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1).card := by
          dsimp [FewLow] at hfew; push Not at hfew; exact hfew
        have hno_succ : ∀ d < L, ¬ succeedsAtAck (spordAckSchedule ω) W v (W.wakeTime v + d) := by
          rw [succeedsWithinAck_iff_exists_lt] at hfail; push Not at hfail; exact hfail
        have hv_act_all : ∀ s < L, v ∈ activeStationsAck (spordAckSchedule ω) W (t s) := by
          intro s hsL
          rw [mem_activeStationsAck_iff, isActiveAck_iff, mem_succeededBeforeAck_iff]
          refine ⟨hv, Nat.le_add_right _ _, ?_⟩
          rintro ⟨t', ht', hs'⟩
          have hwt' : W.wakeTime v ≤ t' :=
            ((transmitsAck_iff _ W v t').mp ((succeedsAtAck_iff _ W v t').mp hs').1).1.2.1
          have hd_lt : t' - W.wakeTime v < L := by dsimp [t] at ht'; omega
          have heq_t' : W.wakeTime v + (t' - W.wakeTime v) = t' := by omega
          exact hno_succ (t' - W.wakeTime v) hd_lt (heq_t'.symm ▸ hs')
        have hfilt_eq : ((Finset.range L).filter fun s ↦ A s ω) =
            (Finset.range L).filter fun s ↦
              spordAckRelativeSigma (spordAckSchedule ω) W c T v (s + 1) ≤ 1 := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_range, A]
          exact ⟨fun ⟨hs, _, hσ⟩ ↦ ⟨hs, hσ⟩, fun ⟨hs, hσ⟩ ↦ ⟨hs, hv_act_all s hs, hσ⟩⟩
        rw [hfilt_eq, card_filter_range_eq_Icc L
          (fun r ↦ spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1)]
        exact hge
      · intro s hsL _
        rw [succeedsWithinAck_iff_exists_lt] at hfail
        push Not at hfail
        exact hfail s hsL
  have hfew_le : prodProb (spordAckCoordProb N c T) FewLow ≤
      (N : ℝ) ^ (-(c / 64) * (k : ℝ)) := by
    have h47 := spordAck_quarter_rounds_sigma_le_one_prob_ge_param hc hN hk2 hlogN W hcard v
    dsimp only at h47
    rw [spordAckProb_def] at h47
    rw [prodProb_not (spordAckCoordProb N c T) (fun ω ↦
      L₀ ≤ ((Finset.Icc 1 L).filter fun r ↦
        spordAckRelativeSigma (spordAckSchedule ω) W c T v r ≤ 1).card)]
    linarith
  have hcmp_exp : (N : ℝ) ^ (-(c / 64) * (k : ℝ)) ≤
      (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ)) := by
    have hle_exp : -(c / 64) * (k : ℝ) ≤ -(Real.sqrt c / 16) * (k : ℝ) := by
      have hc_eq : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt (by linarith)).symm
      have h4sqrt : 4 * Real.sqrt c ≤ c := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right h4sqrt hk_pos.le
      linarith
    exact Real.rpow_le_rpow_of_exponent_le hN1 hle_exp
  have hfail_le :
      spordAckProb (N := N) (c := c) (T := T)
          (fun ω ↦ ¬ succeedsWithinAck (spordAckSchedule ω) W v L) ≤
        2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ)) := by
    rw [spordAckProb_def]
    have hp0 : ∀ x : SpordAckCoord N c T, 0 ≤ spordAckCoordProb N c T x := spordAckCoordProb_nonneg
    have hp1 : ∀ x : SpordAckCoord N c T, spordAckCoordProb N c T x ≤ 1 := spordAckCoordProb_le_one
    have h3 : prodProb (spordAckCoordProb N c T) ZeroSucc ≤
        (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ)) := hadapt.trans hpow_le
    calc prodProb (spordAckCoordProb N c T)
            (fun ω ↦ ¬ succeedsWithinAck (spordAckSchedule ω) W v L)
        ≤ prodProb (spordAckCoordProb N c T) (fun ω ↦ FewLow ω ∨ ZeroSucc ω) :=
          prodProb_mono hp0 hp1 hsplit
      _ ≤ prodProb (spordAckCoordProb N c T) FewLow +
            prodProb (spordAckCoordProb N c T) ZeroSucc :=
          prodProb_or_le hp0 hp1 FewLow ZeroSucc
      _ ≤ 2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ)) := by linarith
  rw [spordAckProb_def, prodProb_not] at hfail_le
  rw [spordAckProb_def]; linarith

/-- Per-station success probability bound with literal exponent `-4 * k`: under the hypotheses of
`spordAck_station_success_prob_ge_param`, Protocol `SPoRDAck` allows `v ∈ W.active` to transmit
successfully within `⌈c * k ^ 2 / log k⌉₊ * ⌈log N⌉₊` rounds with probability at least
`1 - 2 * N ^ (-4 * k)`. -/
theorem spordAck_station_success_prob_ge {N k : ℕ} {d c : ℝ}
    (hc : max 65536 (4096 * (d + 10)) ≤ c)
    (hN : 2 ≤ N) (hk2 : 2 ≤ k) (hkN : k ≤ N)
    (hlogN : Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ))
    (W : WakeUpPattern N) (hcard : W.active.card ≤ k) {v : Fin N} (hv : v ∈ W.active) :
    let T := Nat.ceil (Real.log (N : ℝ))
    let L := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T
    1 - 2 * (N : ℝ) ^ (-4 * (k : ℝ)) ≤
      spordAckProb (N := N) (c := c) (T := T)
        (fun ω ↦ succeedsWithinAck (spordAckSchedule ω) W v L) := by
  intro T L
  have hc_ge : 65536 ≤ c := (le_max_left _ _).trans hc
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hsqrt_ge : 256 ≤ Real.sqrt c := by
    calc (256 : ℝ) = Real.sqrt ((256 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt c := Real.sqrt_le_sqrt (by linarith)
  have hrpow_le : (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ)) ≤ (N : ℝ) ^ (-4 * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
  linarith [spordAck_station_success_prob_ge_param hc hN hk2 hkN hlogN W hcard hv]

/-! ### Derandomization and channel utilization -/

private lemma seven_mul_le_rpow_sqrt_sub_seven {N : ℕ} {c : ℝ} (hN : 2 ≤ N)
    (hc : 16777216 ≤ c) :
    7 * c ≤ (N : ℝ) ^ (Real.sqrt c / 16 - 7) := by
  set s := Real.sqrt c
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two_ack.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hs_ge : 4096 ≤ s := by
    calc (4096 : ℝ) = Real.sqrt ((4096 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt c := Real.sqrt_le_sqrt (by linarith)
  have hc_eq : c = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hu_ge : s / 40 ≤ s / 32 - 7 / 2 := by linarith
  have hpow8 : 7 * s ^ 2 ≤ (s / 320) ^ 8 := by
    have hs6 : (4096 : ℝ) ^ 6 ≤ s ^ 6 := pow_le_pow_left₀ (by norm_num) hs_ge 6
    have hnum : (7 : ℝ) * (320 : ℝ) ^ 8 ≤ (4096 : ℝ) ^ 6 := by norm_num
    have hmul : 7 * (320 : ℝ) ^ 8 * s ^ 2 ≤ s ^ 6 * s ^ 2 :=
      mul_le_mul_of_nonneg_right (hnum.trans hs6) (sq_nonneg s)
    rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (320 : ℝ) ^ 8)]
    linarith [show s ^ 6 * s ^ 2 = s ^ 8 by ring]
  have hexp : (s / 320) ^ 8 ≤ Real.exp (s / 32 - 7 / 2) := by
    have h1 : s / 320 ≤ Real.exp ((s / 32 - 7 / 2) / 8) := by
      linarith [Real.add_one_le_exp ((s / 32 - 7 / 2) / 8)]
    calc (s / 320) ^ 8 ≤ (Real.exp ((s / 32 - 7 / 2) / 8)) ^ 8 :=
          pow_le_pow_left₀ (by positivity) h1 8
      _ = Real.exp (s / 32 - 7 / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_le : Real.exp (s / 32 - 7 / 2) ≤ (N : ℝ) ^ (s / 16 - 7) := by
    rw [Real.rpow_def_of_pos hN_pos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [hc_eq]
  exact hpow8.trans (hexp.trans hexp_le)

private lemma exists_spordAckArray_of_large_const {d c : ℝ}
    (hc : max 16777216 (4096 * (d + 10)) ≤ c) {N : ℕ} (hN : 2 ≤ N) :
    let T := Nat.ceil (Real.log (N : ℝ))
    ∃ S : SpordAckArray N c T, ∀ k, 2 ≤ k → k ≤ N →
      Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ) →
      IsContentionResolutionAck (spordAckSchedule S) k
        (Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T) := by
  classical
  intro T
  have hc1 : 16777216 ≤ c := (le_max_left _ _).trans hc
  have hc_param : max 65536 (4096 * (d + 10)) ≤ c :=
    max_le (by linarith) ((le_max_right _ _).trans hc)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two_ack.trans (Real.log_le_log (by norm_num) hN2)
  have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) :=
    (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  set D := spordAckNumPhases N c * T
  have hD_pos : 0 < D := Nat.mul_pos (spordAckNumPhases_pos N c) hT1
  let K_set : Finset ℕ := (Finset.Icc 2 N).filter fun k : ℕ ↦
    Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ)
  let L_of : ℕ → ℕ := fun k ↦ Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T
  let Good : SpordAckArray N c T → Prop := fun S ↦
    ∀ k ∈ K_set, ∀ W ∈ canonicalWakeUpPatterns N k (k * D),
      ∀ v ∈ W.active, succeedsWithinAck (spordAckSchedule S) W v (L_of k)
  have hbad_lt : prodProb (spordAckCoordProb N c T) (fun ω ↦ ¬ Good ω) < 1 := by
    have hp0 : ∀ x : SpordAckCoord N c T, 0 ≤ spordAckCoordProb N c T x := spordAckCoordProb_nonneg
    have hp1 : ∀ x : SpordAckCoord N c T, spordAckCoordProb N c T x ≤ 1 := spordAckCoordProb_le_one
    rw [prodProb_congr (spordAckCoordProb N c T) (F := fun ω ↦
      ∃ k ∈ K_set, ∃ W ∈ canonicalWakeUpPatterns N k (k * D),
        ∃ v ∈ W.active, ¬ succeedsWithinAck (spordAckSchedule ω) W v (L_of k))
      (fun ω ↦ by dsimp [Good]; push Not; rfl)]
    refine (prodProb_exists_finset_le hp0 hp1 K_set
      (fun k ω ↦ ∃ W ∈ canonicalWakeUpPatterns N k (k * D),
        ∃ v ∈ W.active, ¬ succeedsWithinAck (spordAckSchedule ω) W v (L_of k))).trans_lt ?_
    have hterm_le : ∀ k ∈ K_set,
        prodProb (spordAckCoordProb N c T) (fun ω ↦
          ∃ W ∈ canonicalWakeUpPatterns N k (k * D),
            ∃ v ∈ W.active, ¬ succeedsWithinAck (spordAckSchedule ω) W v (L_of k)) ≤
          1 / (N : ℝ) ^ 2 := by
      intro k hkK
      rcases Finset.mem_filter.mp hkK with ⟨hkIcc, hlogN_k⟩
      rcases Finset.mem_Icc.mp hkIcc with ⟨hk2, hkN⟩
      refine (prodProb_exists_finset_le hp0 hp1 (canonicalWakeUpPatterns N k (k * D))
        (fun W ω ↦ ∃ v ∈ W.active,
          ¬ succeedsWithinAck (spordAckSchedule ω) W v (L_of k))).trans ?_
      have hW_le : ∀ W ∈ canonicalWakeUpPatterns N k (k * D),
          prodProb (spordAckCoordProb N c T) (fun ω ↦
            ∃ v ∈ W.active, ¬ succeedsWithinAck (spordAckSchedule ω) W v (L_of k)) ≤
            (N : ℝ) * (2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ))) := by
        intro W hW
        have hWcard : W.active.card ≤ k := (mem_canonicalWakeUpPatterns_iff W).mp hW |>.1
        refine (prodProb_exists_finset_le hp0 hp1 W.active
          (fun v ω ↦ ¬ succeedsWithinAck (spordAckSchedule ω) W v (L_of k))).trans ?_
        calc (∑ v ∈ W.active, prodProb (spordAckCoordProb N c T)
              (fun ω ↦ ¬ succeedsWithinAck (spordAckSchedule ω) W v (L_of k)))
            ≤ ∑ _v ∈ W.active, (2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ))) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hge := spordAck_station_success_prob_ge_param hc_param hN hk2 hkN hlogN_k W
                hWcard hv
              dsimp only at hge
              rw [spordAckProb_def] at hge
              rw [prodProb_not]; linarith
          _ = (W.active.card : ℝ) * (2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ))) := by simp
          _ ≤ (N : ℝ) * (2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hWcard.trans hkN)
                (by positivity)
      have hsum_W : (∑ W ∈ canonicalWakeUpPatterns N k (k * D),
          prodProb (spordAckCoordProb N c T) (fun ω ↦
            ∃ v ∈ W.active, ¬ succeedsWithinAck (spordAckSchedule ω) W v (L_of k))) ≤
          ((canonicalWakeUpPatterns N k (k * D)).card : ℝ) *
            ((N : ℝ) * (2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ)))) := by
        calc _ ≤ ∑ _W ∈ canonicalWakeUpPatterns N k (k * D),
              (N : ℝ) * (2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ))) := Finset.sum_le_sum hW_le
          _ = _ := by simp
      have hcard_le : ((canonicalWakeUpPatterns N k (k * D)).card : ℝ) ≤
          (7 * c * (N : ℝ) ^ 5) ^ k := by
        have hc_pat : (canonicalWakeUpPatterns N k (k * D)).card ≤
            N.choose k * (k * D + 1) ^ k := card_canonicalWakeUpPatterns_le hkN
        have hc_pow : N.choose k * (k * D + 1) ^ k ≤ (N * (k * D + 1)) ^ k := by
          rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ (nat_choose_le_pow_ack N k)
        have hT_le : (T : ℝ) ≤ 2 * (N : ℝ) := by
          have hceil : (T : ℝ) < Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
          linarith
        have hM_le : (spordAckNumPhases N c : ℝ) ≤ 3 * c * (N : ℝ) ^ 2 := by
          rw [spordAckNumPhases_def]
          have hceil_lt : (Nat.ceil (c * (N : ℝ) ^ 2 / Real.log (N : ℝ)) : ℝ) <
              c * (N : ℝ) ^ 2 / Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have hdiv_le : c * (N : ℝ) ^ 2 / Real.log (N : ℝ) ≤ 2 * c * (N : ℝ) ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            have := mul_le_mul_of_nonneg_left hlogN_ge (by positivity : 0 ≤ 2 * c * (N : ℝ) ^ 2)
            linarith
          have h1_le : (1 : ℝ) ≤ 3 * c * (N : ℝ) ^ 2 := by nlinarith
          have h2_le : (Nat.ceil (c * (N : ℝ) ^ 2 / Real.log (N : ℝ)) : ℝ) ≤
              3 * c * (N : ℝ) ^ 2 := by nlinarith
          rw [Nat.cast_max]; push_cast; exact max_le h1_le h2_le
        have hD_le : (D : ℝ) ≤ 6 * c * (N : ℝ) ^ 3 := by
          dsimp [D]; push_cast
          calc (spordAckNumPhases N c : ℝ) * (T : ℝ)
              ≤ (3 * c * (N : ℝ) ^ 2) * (2 * (N : ℝ)) :=
                mul_le_mul hM_le hT_le (by positivity) (by positivity)
            _ = 6 * c * (N : ℝ) ^ 3 := by ring
        have hbase : (N : ℝ) * ((k : ℝ) * (D : ℝ) + 1) ≤ 7 * c * (N : ℝ) ^ 5 := by
          have hk_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
          have hkD : (k : ℝ) * (D : ℝ) ≤ 6 * c * (N : ℝ) ^ 4 := by
            calc (k : ℝ) * (D : ℝ) ≤ (N : ℝ) * (6 * c * (N : ℝ) ^ 3) := by gcongr
              _ = 6 * c * (N : ℝ) ^ 4 := by ring
          have h1_le : (1 : ℝ) ≤ c * (N : ℝ) ^ 4 := by
            have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith)
            nlinarith
          nlinarith
        exact (Nat.cast_le.mpr (hc_pat.trans hc_pow)).trans
          (by push_cast; exact pow_le_pow_left₀ (by positivity) hbase k)
      have hbase_rpow : 7 * c * (N : ℝ) ^ 5 ≤ (N : ℝ) ^ (Real.sqrt c / 16 - 2) := by
        have hsplit : (N : ℝ) ^ (Real.sqrt c / 16 - 2) =
            (N : ℝ) ^ (Real.sqrt c / 16 - 7) * (N : ℝ) ^ (5 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; ring_nf
        rw [hsplit, Real.rpow_ofNat]
        exact mul_le_mul_of_nonneg_right (seven_mul_le_rpow_sqrt_sub_seven hN hc1) (by positivity)
      have hpow_le : (7 * c * (N : ℝ) ^ 5) ^ k ≤
          (N : ℝ) ^ ((Real.sqrt c / 16 - 2) * (k : ℝ)) := by
        calc (7 * c * (N : ℝ) ^ 5) ^ k ≤ ((N : ℝ) ^ (Real.sqrt c / 16 - 2)) ^ k :=
            pow_le_pow_left₀ (by positivity) hbase_rpow k
          _ = (N : ℝ) ^ ((Real.sqrt c / 16 - 2) * (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      have h2N : (N : ℝ) * 2 ≤ (N : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_ofNat]; nlinarith
      refine hsum_W.trans ?_
      calc ((canonicalWakeUpPatterns N k (k * D)).card : ℝ) *
            ((N : ℝ) * (2 * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ))))
          = ((canonicalWakeUpPatterns N k (k * D)).card : ℝ) *
              (((N : ℝ) * 2) * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ))) := by ring
        _ ≤ (N : ℝ) ^ ((Real.sqrt c / 16 - 2) * (k : ℝ)) *
              ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(Real.sqrt c / 16) * (k : ℝ))) := by
            exact mul_le_mul (hcard_le.trans hpow_le)
              (mul_le_mul_of_nonneg_right h2N (Real.rpow_nonneg hN_pos.le _))
              (by positivity) (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (2 - 2 * (k : ℝ)) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-2 : ℝ) := by
            have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 / (N : ℝ) ^ 2 := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
              Real.rpow_natCast, one_div]
    have hK_card : K_set.card ≤ N := by
      calc K_set.card ≤ (Finset.Icc 2 N).card := Finset.card_filter_le _ _
        _ = N + 1 - 2 := Nat.card_Icc 2 N
        _ ≤ N := by omega
    calc (∑ k ∈ K_set, prodProb (spordAckCoordProb N c T) (fun ω ↦
            ∃ W ∈ canonicalWakeUpPatterns N k (k * D),
              ∃ v ∈ W.active, ¬ succeedsWithinAck (spordAckSchedule ω) W v (L_of k)))
        ≤ ∑ _k ∈ K_set, (1 / (N : ℝ) ^ 2) := Finset.sum_le_sum hterm_le
      _ = (K_set.card : ℝ) * (1 / (N : ℝ) ^ 2) := by simp
      _ ≤ (N : ℝ) * (1 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hK_card) (by positivity)
      _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
      _ < 1 := (div_lt_one hN_pos).mpr (by linarith)
  rcases exists_of_prodProb_lt_one (spordAckCoordProb N c T) Good hbad_lt with ⟨S, hS⟩
  refine ⟨S, fun k hk2 hkN hlogN_k ↦ ?_⟩
  rw [isContentionResolutionAck_iff]
  intro W hW
  have hM : (k - 1) * D < k * D := Nat.mul_lt_mul_of_pos_right (by omega) hD_pos
  rcases exists_mem_canonicalWakeUpPatterns_equiv W hW hM with ⟨W', hW'_mem, hact, heq⟩
  rw [resolvesWithinAck_iff]
  intro v hv
  have hkK : k ∈ K_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk2, hkN⟩, hlogN_k⟩
  exact (heq (spordAckSchedule S) (hasDuration_spordAckSchedule S) v hv _).2.mp
    (hS k hkK W' hW'_mem v (hact ▸ hv))

/-- Existence of a single deterministic `SPoRDAck` schedule for unknown contention with
acknowledgments: for every `d : ℝ`, there exists `c > 0` such that for every `N ≥ 2`, with
`T = ⌈log N⌉₊`, there exists a schedule array `S : SpordAckArray N c T` resolving every wake-up
pattern of at most `k` active stations within `⌈c * k ^ 2 / log k⌉₊ * T` rounds simultaneously for
all `2 ≤ k ≤ N` satisfying `log (log N) ≤ d * log k`. -/
theorem exists_spordAck_schedule_unknown_contention_ack (d : ℝ) :
    ∃ c > (0 : ℝ), ∀ ⦃N : ℕ⦄, 2 ≤ N →
      let T := Nat.ceil (Real.log (N : ℝ))
      ∃ S : SpordAckArray N c T, ∀ k, 2 ≤ k → k ≤ N →
        Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ) →
        IsContentionResolutionAck (spordAckSchedule S) k
          (Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T) :=
  ⟨max 16777216 (4096 * (d + 10)),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun _ hN ↦ exists_spordAckArray_of_large_const le_rfl hN⟩

/-- Channel utilization corollary for `SPoRDAck`: for every `d : ℝ`, there exist constants
`c > 0` and `c_util > 0` such that for every `N ≥ 2`, with `T = ⌈log N⌉₊`, there exists a single
deterministic schedule array `S : SpordAckArray N c T` resolving every wake-up pattern of at most
`k` active stations within `L = ⌈c * k ^ 2 / log k⌉₊ * T` rounds while achieving channel
utilization at least `c_util * log k / (k * log N)` for all `2 ≤ k ≤ N` with
`log (log N) ≤ d * log k`. -/
theorem exists_spordAck_schedule_channelUtilization_ge (d : ℝ) :
    ∃ c > (0 : ℝ), ∃ c_util > (0 : ℝ), ∀ ⦃N : ℕ⦄, 2 ≤ N →
      let T := Nat.ceil (Real.log (N : ℝ))
      ∃ S : SpordAckArray N c T, ∀ k, 2 ≤ k → k ≤ N →
        Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ) →
        let L := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * T
        IsContentionResolutionAck (spordAckSchedule S) k L ∧
          c_util * Real.log (k : ℝ) / ((k : ℝ) * Real.log (N : ℝ)) ≤
            channelUtilization k L := by
  set c := max (16777216 : ℝ) (4096 * (d + 10))
  have hc_ge : 16777216 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  refine ⟨c, hc_pos, 1 / (6 * c), by positivity, fun N hN ↦ ?_⟩
  intro T
  rcases exists_spordAckArray_of_large_const (d := d) (c := c) le_rfl hN with ⟨S, hS⟩
  refine ⟨S, fun k hk2 hkN hlogN_k ↦ ?_⟩
  intro L
  refine ⟨hS k hk2 hkN hlogN_k, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogN_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two_ack.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hlogk_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
    half_le_log_two_ack.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk2))
  have hlogk_lt_k : Real.log (k : ℝ) < (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk_pos).trans_lt (by linarith)
  have hT_pos : 0 < T := Nat.ceil_pos.mpr (by linarith)
  have hi_pos : 0 < Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) :=
    Nat.ceil_pos.mpr (by positivity)
  have hL_ne : L ≠ 0 := by dsimp [L]; positivity
  rw [channelUtilization_of_ne_zero k hL_ne]
  have hT_le : (T : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    have hceil : (T : ℝ) < Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hi_le : (Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) : ℝ) ≤
      2 * c * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
    have hceil : (Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) : ℝ) <
        c * (k : ℝ) ^ 2 / Real.log (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ c * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    have h2eq : 2 * c * (k : ℝ) ^ 2 / Real.log (k : ℝ) =
        2 * (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) := by ring
    linarith
  have hL_le : (L : ℝ) ≤ 6 * c * (k : ℝ) ^ 2 * Real.log (N : ℝ) / Real.log (k : ℝ) := by
    dsimp [L]; push_cast
    calc (Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) : ℝ) * (T : ℝ)
        ≤ (2 * c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) * (3 * Real.log (N : ℝ)) :=
          mul_le_mul hi_le hT_le (by positivity) (by positivity)
      _ = 6 * c * (k : ℝ) ^ 2 * Real.log (N : ℝ) / Real.log (k : ℝ) := by ring
  calc (1 / (6 * c)) * Real.log (k : ℝ) / ((k : ℝ) * Real.log (N : ℝ))
      = (k : ℝ) / (6 * c * (k : ℝ) ^ 2 * Real.log (N : ℝ) / Real.log (k : ℝ)) := by
          field_simp [hc_pos.ne', hk_pos.ne', (by linarith : Real.log (N : ℝ) ≠ 0),
            (by linarith : Real.log (k : ℝ) ≠ 0)]
    _ ≤ (k : ℝ) / (L : ℝ) :=
        div_le_div_of_nonneg_left hk_pos.le (by exact_mod_cast Nat.pos_of_ne_zero hL_ne) hL_le

end Papers.arxiv_2209_13423
end
