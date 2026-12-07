module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v2), https://arxiv.org/abs/2209.13423v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_13423.ProductSchedule
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Unknown Contention Schedule Distribution and Load Bounds (`SPoRDAck`)

This module formalizes the protocol schedule representation, product-Bernoulli phase rate
distribution, cumulative transmission probability bound, relative load density bounds, adapted
filtration properties, and exact single-round conditional success identities for Subsection 4.2
of De Marco, Kowalski, and Stachowiak (`arXiv:2209.13423v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_13423.spordAckNumPhases`, `Papers.arxiv_2209_13423.SpordAckCoord`,
  `Papers.arxiv_2209_13423.SpordAckArray`, `Papers.arxiv_2209_13423.spordAckSchedule`:
  Protocol `SPoRDAck` schedule of duration
  `spordAckNumPhases N c * T`.
* `Papers.arxiv_2209_13423.spordAckPhaseProb`, `Papers.arxiv_2209_13423.spordAckLocalProb`,
  `Papers.arxiv_2209_13423.spordAckCumProb`, `Papers.arxiv_2209_13423.spordAckUpperSigma`,
  `Papers.arxiv_2209_13423.spordAckRelativeSigma`, `Papers.arxiv_2209_13423.spordAckCoordProb`,
  `Papers.arxiv_2209_13423.spordAckProb`, `Papers.arxiv_2209_13423.spordAckCoordTime`:
  Definition 4.2 capped phase rate `min (1 / 2) √(log i / i)`, deterministic
  and acknowledgment-adapted relative load sums, and coordinate filtration timestamps.
* `Papers.arxiv_2209_13423.spordAckCumProb_lt_two_sqrt_mul_log`: cumulative probability upper
  bound `s(r) < 2 * √(T * r * log r)`.
* `Papers.arxiv_2209_13423.card_spordAck_rounds_sigma_le_quarter_ge`,
  `Papers.arxiv_2209_13423.card_spordAck_rounds_sigma_le_four_sqrt_two_ge`: sharp
  `(1 / 4) * log k` and literal `4 * √2 * log k` good-round density bounds.
* `Papers.arxiv_2209_13423.spordAck_uncapped_counterexample`,
  `Papers.arxiv_2209_13423.spord_one_indexed_offset_skip_witness`,
  `Papers.arxiv_2209_13423.spordAck_four_sqrt_two_thinning_counterexample`: genuine
  `WakeUpPattern` counterexamples documenting the source discrepancies.
* `Papers.arxiv_2209_13423.avgCoords_spordAck_succeedsAtAck_eq`,
  `Papers.arxiv_2209_13423.avgCoords_spordAck_exists_succeedsAtAck_eq`: exact single-round
  conditional success identities in the acknowledgment setting.

## Source correspondence

* `\label{alg:non-adaptive-ack}`, `\label{protocolack}`: `spordAckNumPhases`, `SpordAckCoord`,
  `SpordAckArray`, `spordAckSchedule`, `hasDuration_spordAckSchedule`.
* `\label{schedack}`: `spordAckPhaseProb`, `spordAckLocalProb`, `spordAckCumProb`,
  `spordAckUpperSigma`, `spordAckRelativeSigma`, `spordAckCoordProb`, `spordAckProb`.
* `\label{smack}`, `\label{sumack}`: `spordAckCumProb_lt_two_sqrt_mul_log`,
  `sum_spordAckUpperSigma_le`, `card_spordAck_rounds_sigma_le_quarter_ge`,
  `card_spordAck_rounds_sigma_le_four_sqrt_two_ge`.

## Formalization Notes

* Algorithm 3 (`\label{alg:non-adaptive-ack}`, line 2256) writes local round `i * T + j` for
  1-indexed `i ≥ 1` and `j ∈ {1, ..., T}`, skipping local rounds `1, ..., T`
  (`spord_one_indexed_offset_skip_witness`); `spordAckSchedule` uses `(i - 1) * T + j` matching
  the prose convention (line 1912) and phase decomposition (line 2329).
* Definition 4.2 (`\label{schedack}`, line 2288) writes uncapped `√(ln i / i)` for `i ≥ 4`, which
  exceeds `1 / 2` on `4 ≤ i ≤ 8`, violating antitonicity and the `≤ 1 / 2` single-round bound
  (`spordAck_uncapped_counterexample`); `spordAckPhaseProb` uses `min (1 / 2) √(ln i / i)` as in
  the proof of Lemma 4.5 (line 2325).
* Lemma 4.6 (`\label{sumack}`, line 2352) fixes threshold `4√2 ln k`, under which total round
  success probability can fall strictly below `k ^ (-1 / 2)` so the thinning ratio
  `k ^ (-1 / 2) / q_r` in Lemma 4.7 exceeds `1` (`spordAck_four_sqrt_two_thinning_counterexample`);
  `card_spordAck_rounds_sigma_le_quarter_ge` proves the sharp `(1 / 4) * ln k` threshold.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Elementary logarithmic inequalities -/

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  rwa [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]

private lemma one_lt_log_four : (1 : ℝ) < Real.log 4 :=
  one_lt_log_three.trans (Real.log_lt_log (by norm_num) (by norm_num))

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 :=
  (by norm_num : (1 / 2 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le

private lemma log_div_self_antitone_nat :
    ∀ ⦃i₁ i₂ : ℕ⦄, 3 ≤ i₁ → i₁ ≤ i₂ →
      Real.log (i₂ : ℝ) / (i₂ : ℝ) ≤ Real.log (i₁ : ℝ) / (i₁ : ℝ) := by
  have hstep : ∀ n : ℕ, 3 ≤ n →
      Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hn1_pos hn_pos]
    have hlog_sub : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hlog_sub hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
    have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) :=
      one_lt_log_three.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hexp : ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log (n : ℝ) - (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
      push_cast; ring
    linarith
  intro i₁ i₂ hi₁ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih => exact (hstep (i₁ + d) (by omega)).trans (ih (by omega))

private lemma sq_div_log_mono_nat :
    ∀ ⦃k N : ℕ⦄, 2 ≤ k → k ≤ N →
      (k : ℝ) ^ 2 / Real.log (k : ℝ) ≤ (N : ℝ) ^ 2 / Real.log (N : ℝ) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ 2 / Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog_n : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have hn1_ge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
    have hlog_n1 : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le (by norm_num) (half_le_log_two.trans (Real.log_le_log (by norm_num) hn1_ge2))
    rw [div_le_div_iff₀ (by linarith) hlog_n1]
    have hlog_diff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    have hmul : (n : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog_diff (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
    have hid : ((n + 1 : ℕ) : ℝ) ^ 2 * Real.log (n : ℝ) -
        (n : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) =
        (2 * (n : ℝ) + 1) * Real.log (n : ℝ) -
          (n : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
      push_cast; ring
    nlinarith
  intro k N hk hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih => exact (ih (by omega)).trans (hstep (k + d) (by omega))

/-! ### Protocol `SPoRDAck` schedule array and Definition 4.2 phase probabilities -/

/-- Total number of phases `max 1 ⌈c * N ^ 2 / log N⌉₊` in Protocol `SPoRDAck`. -/
noncomputable def spordAckNumPhases (N : ℕ) (c : ℝ) : ℕ :=
  max 1 (Nat.ceil (c * (N : ℝ) ^ 2 / Real.log (N : ℝ)))

theorem spordAckNumPhases_def (N : ℕ) (c : ℝ) :
    spordAckNumPhases N c = max 1 (Nat.ceil (c * (N : ℝ) ^ 2 / Real.log (N : ℝ))) := by rfl

/-- Positivity of `spordAckNumPhases N c`. -/
theorem spordAckNumPhases_pos (N : ℕ) (c : ℝ) : 0 < spordAckNumPhases N c :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- `⌈c * N ^ 2 / log N⌉₊ ≤ spordAckNumPhases N c`. -/
theorem ceil_le_spordAckNumPhases (N : ℕ) (c : ℝ) :
    Nat.ceil (c * (N : ℝ) ^ 2 / Real.log (N : ℝ)) ≤ spordAckNumPhases N c :=
  le_max_right _ _

/-- For `c ≥ 0` and `2 ≤ k ≤ N`, `⌈c * k ^ 2 / log k⌉₊ ≤ spordAckNumPhases N c`. -/
theorem ceil_div_log_le_spordAckNumPhases {N k : ℕ} {c : ℝ} (hc : 0 ≤ c) (hk : 2 ≤ k)
    (hkN : k ≤ N) :
    Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ)) ≤ spordAckNumPhases N c := by
  refine (Nat.ceil_mono ?_).trans (ceil_le_spordAckNumPhases N c)
  simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (sq_div_log_mono_nat hk hkN) hc

/-- Coordinate `(v, i, j)` for station `v`, 0-indexed phase `i : Fin (spordAckNumPhases N c)`,
and intra-phase round `j : Fin T` in Protocol `SPoRDAck`. -/
abbrev SpordAckCoord (N : ℕ) (c : ℝ) (T : ℕ) : Type :=
  Fin N × Fin (spordAckNumPhases N c) × Fin T

/-- Binary schedule array `S_{v, i, j}` for Protocol `SPoRDAck`. -/
abbrev SpordAckArray (N : ℕ) (c : ℝ) (T : ℕ) : Type := SpordAckCoord N c T → Bool

/-- Deterministic local-clock schedule `Schedule N` induced by `S : SpordAckArray N c T`, mapping
1-indexed phase `i` and intra-phase round `j` to local round `r = (i - 1) * T + j`. -/
noncomputable def spordAckSchedule {N : ℕ} {c : ℝ} {T : ℕ} (S : SpordAckArray N c T) :
    Schedule N :=
  fun v r ↦
    if hT : 0 < T then
      if _hr : 1 ≤ r then
        if hi : (r - 1) / T < spordAckNumPhases N c then
          S (v, ⟨(r - 1) / T, hi⟩, ⟨(r - 1) % T, Nat.mod_lt _ hT⟩)
        else false
      else false
    else false

theorem spordAckSchedule_def {N : ℕ} {c : ℝ} {T : ℕ} (S : SpordAckArray N c T) (v : Fin N)
    (r : ℕ) :
    spordAckSchedule S v r =
      if hT : 0 < T then
        if _hr : 1 ≤ r then
          if hi : (r - 1) / T < spordAckNumPhases N c then
            S (v, ⟨(r - 1) / T, hi⟩, ⟨(r - 1) % T, Nat.mod_lt _ hT⟩)
          else false
        else false
      else false := by rfl

@[simp, grind =]
theorem spordAckSchedule_zero_right {N : ℕ} {c : ℝ} {T : ℕ} (S : SpordAckArray N c T)
    (v : Fin N) : spordAckSchedule S v 0 = false := by simp [spordAckSchedule]

@[simp, grind =]
theorem spordAckSchedule_zero_T {N : ℕ} {c : ℝ} (S : SpordAckArray N c 0) (v : Fin N) (r : ℕ) :
    spordAckSchedule S v r = false := by simp [spordAckSchedule]

@[simp, grind =]
theorem spordAckSchedule_phase_round {N : ℕ} {c : ℝ} {T : ℕ} (S : SpordAckArray N c T)
    (v : Fin N) (i : Fin (spordAckNumPhases N c)) (j : Fin T) :
    spordAckSchedule S v (i.1 * T + j.1 + 1) = S (v, i, j) := by
  have hT : 0 < T := Nat.zero_lt_of_lt j.2
  have hdiv : (i.1 * T + j.1) / T = i.1 := by
    rw [Nat.mul_comm i.1 T, Nat.mul_add_div hT, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
  have hmod : (i.1 * T + j.1) % T = j.1 := by
    rw [Nat.mul_comm i.1 T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  simp [spordAckSchedule, hT, hdiv, hmod, i.2]

/-- Evaluation of `spordAckSchedule` at 1-indexed phase `i` and intra-phase round `j`. -/
theorem spordAckSchedule_one_indexed {N : ℕ} {c : ℝ} {T : ℕ} (S : SpordAckArray N c T)
    (v : Fin N) {i j : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ spordAckNumPhases N c) (hj1 : 1 ≤ j)
    (hj2 : j ≤ T) :
    spordAckSchedule S v ((i - 1) * T + j) = S (v, ⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) := by
  rw [show (i - 1) * T + j = (i - 1) * T + (j - 1) + 1 by omega]
  exact spordAckSchedule_phase_round S v ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩

/-- Every schedule `spordAckSchedule S` has finite duration `spordAckNumPhases N c * T`. -/
theorem hasDuration_spordAckSchedule {N : ℕ} {c : ℝ} {T : ℕ} (S : SpordAckArray N c T) :
    HasDuration (spordAckSchedule S) (spordAckNumPhases N c * T) := by
  rw [HasDuration_def]
  intro v r hr
  rw [spordAckSchedule_def]
  split_ifs with hT _ hi
  · exact False.elim (by have := (Nat.div_lt_iff_lt_mul hT).mp hi; omega)
  all_goals rfl

/-- Capped phase transmission probability in Protocol `SPoRDAck`: `1 / 2` for `1 ≤ i ≤ 3`,
`min (1 / 2) √(log i / i)` for `i ≥ 4`, and `0` at `i = 0`. -/
noncomputable def spordAckPhaseProb (i : ℕ) : ℝ :=
  if i = 0 then 0
  else if i ≤ 3 then 1 / 2
  else min (1 / 2) (Real.sqrt (Real.log (i : ℝ) / (i : ℝ)))

theorem spordAckPhaseProb_def (i : ℕ) :
    spordAckPhaseProb i =
      if i = 0 then 0
      else if i ≤ 3 then 1 / 2
      else min (1 / 2) (Real.sqrt (Real.log (i : ℝ) / (i : ℝ))) := by rfl

@[simp, grind =]
theorem spordAckPhaseProb_zero : spordAckPhaseProb 0 = 0 := by simp [spordAckPhaseProb]

/-- In phases `1 ≤ i ≤ 3`, `spordAckPhaseProb i = 1 / 2`. -/
theorem spordAckPhaseProb_of_le_three {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    spordAckPhaseProb i = 1 / 2 := by
  simp [spordAckPhaseProb, show i ≠ 0 by omega, hi3]

/-- In phases `i ≥ 4`, `spordAckPhaseProb i = min (1 / 2) √(log i / i)`. -/
theorem spordAckPhaseProb_of_four_le {i : ℕ} (hi : 4 ≤ i) :
    spordAckPhaseProb i = min (1 / 2) (Real.sqrt (Real.log (i : ℝ) / (i : ℝ))) := by
  simp [spordAckPhaseProb, show i ≠ 0 by omega, show ¬ i ≤ 3 by omega]

/-- Nonnegativity of `spordAckPhaseProb`. -/
theorem spordAckPhaseProb_nonneg (i : ℕ) : 0 ≤ spordAckPhaseProb i := by
  rw [spordAckPhaseProb_def]
  split_ifs
  · norm_num
  · norm_num
  · exact le_min (by norm_num) (Real.sqrt_nonneg _)

/-- Positivity of `spordAckPhaseProb i` for `i ≥ 1`. -/
theorem spordAckPhaseProb_pos {i : ℕ} (hi : 1 ≤ i) : 0 < spordAckPhaseProb i := by
  by_cases hi3 : i ≤ 3
  · rw [spordAckPhaseProb_of_le_three hi hi3]; norm_num
  · rw [spordAckPhaseProb_of_four_le (by omega)]
    exact lt_min (by norm_num) (Real.sqrt_pos.mpr
      (div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < i))) (by positivity)))

/-- Upper bound `spordAckPhaseProb i ≤ 1 / 2`. -/
theorem spordAckPhaseProb_le_half (i : ℕ) : spordAckPhaseProb i ≤ 1 / 2 := by
  rw [spordAckPhaseProb_def]
  split_ifs
  · norm_num
  · norm_num
  · exact min_le_left _ _

/-- Antotonicity of `spordAckPhaseProb` on `[1, ∞)`. -/
theorem spordAckPhaseProb_antitone :
    ∀ ⦃i₁ i₂ : ℕ⦄, 1 ≤ i₁ → i₁ ≤ i₂ → spordAckPhaseProb i₂ ≤ spordAckPhaseProb i₁ := by
  intro i₁ i₂ hi₁ hle
  by_cases hi₁3 : i₁ ≤ 3
  · rw [spordAckPhaseProb_of_le_three hi₁ hi₁3]; exact spordAckPhaseProb_le_half i₂
  · rw [spordAckPhaseProb_of_four_le (by omega), spordAckPhaseProb_of_four_le (by omega)]
    exact min_le_min_left (1 / 2) (Real.sqrt_le_sqrt (log_div_self_antitone_nat (by omega) hle))

/-- Local-round transmission probability `p(r)` in Protocol `SPoRDAck`: equals
`spordAckPhaseProb ((r - 1) / T + 1)` for `1 ≤ r ≤ spordAckNumPhases N c * T` (`T ≥ 1`), and `0`
otherwise. -/
noncomputable def spordAckLocalProb (N : ℕ) (c : ℝ) (T r : ℕ) : ℝ :=
  if 1 ≤ T ∧ 1 ≤ r ∧ r ≤ spordAckNumPhases N c * T then
    spordAckPhaseProb ((r - 1) / T + 1)
  else 0

theorem spordAckLocalProb_def (N : ℕ) (c : ℝ) (T r : ℕ) :
    spordAckLocalProb N c T r =
      if 1 ≤ T ∧ 1 ≤ r ∧ r ≤ spordAckNumPhases N c * T then
        spordAckPhaseProb ((r - 1) / T + 1)
      else 0 := by rfl

@[simp, grind =]
theorem spordAckLocalProb_zero_right (N : ℕ) (c : ℝ) (T : ℕ) :
    spordAckLocalProb N c T 0 = 0 := by simp [spordAckLocalProb]

@[simp, grind =]
theorem spordAckLocalProb_zero_T (N : ℕ) (c : ℝ) (r : ℕ) :
    spordAckLocalProb N c 0 r = 0 := by simp [spordAckLocalProb]

/-- Value of `spordAckLocalProb` inside `1 ≤ r ≤ spordAckNumPhases N c * T`. -/
theorem spordAckLocalProb_of_mem_window {N : ℕ} {c : ℝ} {T r : ℕ} (hT : 1 ≤ T) (hr1 : 1 ≤ r)
    (hrD : r ≤ spordAckNumPhases N c * T) :
    spordAckLocalProb N c T r = spordAckPhaseProb ((r - 1) / T + 1) := by
  simp [spordAckLocalProb, hT, hr1, hrD]

/-- Outside the protocol window (`r > spordAckNumPhases N c * T`), `spordAckLocalProb` is `0`. -/
theorem spordAckLocalProb_of_gt_duration {N : ℕ} {c : ℝ} {T r : ℕ}
    (hr : spordAckNumPhases N c * T < r) :
    spordAckLocalProb N c T r = 0 := by
  simp [spordAckLocalProb, show ¬ (1 ≤ T ∧ 1 ≤ r ∧ r ≤ spordAckNumPhases N c * T) by omega]

/-- Nonnegativity of `spordAckLocalProb`. -/
theorem spordAckLocalProb_nonneg (N : ℕ) (c : ℝ) (T r : ℕ) : 0 ≤ spordAckLocalProb N c T r := by
  rw [spordAckLocalProb_def]
  split_ifs
  · exact spordAckPhaseProb_nonneg _
  · norm_num

/-- Positivity of `spordAckLocalProb` inside the protocol window. -/
theorem spordAckLocalProb_pos {N : ℕ} {c : ℝ} {T r : ℕ} (hT : 1 ≤ T) (hr1 : 1 ≤ r)
    (hrD : r ≤ spordAckNumPhases N c * T) :
    0 < spordAckLocalProb N c T r := by
  rw [spordAckLocalProb_of_mem_window hT hr1 hrD]
  exact spordAckPhaseProb_pos (Nat.le_add_left 1 _)

/-- Upper bound `spordAckLocalProb N c T r ≤ 1 / 2`. -/
theorem spordAckLocalProb_le_half (N : ℕ) (c : ℝ) (T r : ℕ) :
    spordAckLocalProb N c T r ≤ 1 / 2 := by
  rw [spordAckLocalProb_def]
  split_ifs
  · exact spordAckPhaseProb_le_half _
  · norm_num

/-- Antotonicity of `spordAckLocalProb N c T` on `[1, ∞)` when `T ≥ 1`. -/
theorem spordAckLocalProb_antitone {N : ℕ} {c : ℝ} {T r₁ r₂ : ℕ} (hT : 1 ≤ T) (hr₁ : 1 ≤ r₁)
    (hr : r₁ ≤ r₂) :
    spordAckLocalProb N c T r₂ ≤ spordAckLocalProb N c T r₁ := by
  by_cases hr₂D : r₂ ≤ spordAckNumPhases N c * T
  · rw [spordAckLocalProb_of_mem_window hT hr₁ (hr.trans hr₂D),
      spordAckLocalProb_of_mem_window hT (hr₁.trans hr) hr₂D]
    exact spordAckPhaseProb_antitone (Nat.le_add_left 1 _)
      (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
  · rw [spordAckLocalProb_of_gt_duration (by omega)]; exact spordAckLocalProb_nonneg N c T r₁

/-- At horizon `L = ⌈c * k ^ 2 / log k⌉₊ * T` (`c ≥ 4`, `2 ≤ k ≤ N`, `T ≥ 1`),
`log k / (k * √c) ≤ spordAckLocalProb N c T L`. -/
theorem spordAckLocalProb_ceil_ge {N k T : ℕ} {c : ℝ} (hc : 4 ≤ c) (hk : 2 ≤ k) (hkN : k ≤ N)
    (hT : 1 ≤ T) :
    let i_max := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ))
    Real.log (k : ℝ) / ((k : ℝ) * Real.sqrt c) ≤ spordAckLocalProb N c T (i_max * T) := by
  intro i_max
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlog_lt_k : Real.log (k : ℝ) < (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk_pos).trans_lt (by linarith)
  set X : ℝ := c * (k : ℝ) ^ 2 / Real.log (k : ℝ)
  have hX_gt_4k : 4 * (k : ℝ) < X := by rw [lt_div_iff₀ hlog_pos]; nlinarith
  have hi_ge_X : X ≤ (i_max : ℝ) := Nat.le_ceil X
  have hi_lt : (i_max : ℝ) < X + 1 := Nat.ceil_lt_add_one (by positivity)
  have hi4 : 4 ≤ i_max := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h4 : (4 : ℝ) ≤ (i_max : ℝ) := by linarith
    exact_mod_cast h4
  have hi_le_M : i_max ≤ spordAckNumPhases N c :=
    ceil_div_log_le_spordAckNumPhases (by linarith) hk hkN
  have hL1 : 1 ≤ i_max * T := by nlinarith
  rw [spordAckLocalProb_of_mem_window hT hL1 (Nat.mul_le_mul_right T hi_le_M)]
  have hsplit : i_max * T - 1 = T * (i_max - 1) + (T - 1) := by
    zify [hT, (by omega : 1 ≤ i_max), hL1]; ring
  have hphase : (i_max * T - 1) / T + 1 = i_max := by
    rw [hsplit, Nat.mul_add_div (by omega),
      Nat.div_eq_zero_iff.mpr (Or.inr (by omega : T - 1 < T)), add_zero,
      Nat.sub_add_cancel (by omega)]
  rw [hphase, spordAckPhaseProb_of_four_le hi4]
  have hsqrt_c_ge : 2 ≤ Real.sqrt c := by
    calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt c := Real.sqrt_le_sqrt (by linarith)
  refine le_min (by rw [div_le_iff₀ (by positivity)]; nlinarith) ?_
  have hlog_i : 1 + Real.log (k : ℝ) ≤ Real.log (i_max : ℝ) := by
    have hle := Real.log_le_log (by positivity) (hX_gt_4k.le.trans hi_ge_X)
    rw [Real.log_mul (by norm_num) hk_pos.ne'] at hle
    linarith [one_lt_log_four]
  have hmul_ineq : (i_max : ℝ) * Real.log (k : ℝ) ≤ X * Real.log (i_max : ℝ) := by
    have h1 : (i_max : ℝ) * Real.log (k : ℝ) ≤ (X + 1) * Real.log (k : ℝ) :=
      mul_le_mul_of_nonneg_right hi_lt.le hlog_pos.le
    have h2 : X * (1 + Real.log (k : ℝ)) ≤ X * Real.log (i_max : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_i (by positivity)
    linarith
  have hdiv_ge : (Real.log (k : ℝ) / ((k : ℝ) * Real.sqrt c)) ^ 2 ≤
      Real.log (i_max : ℝ) / (i_max : ℝ) := by
    have hsq_eq : (Real.log (k : ℝ) / ((k : ℝ) * Real.sqrt c)) ^ 2 = Real.log (k : ℝ) / X := by
      dsimp [X]
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]
      field_simp [hk_pos.ne', hlog_pos.ne', (by linarith : c ≠ 0)]
    rw [hsq_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hdiv_ge)

/-- Cumulative transmission probability `s(r) = ∑_{u = 1}^r p(u)` in Protocol `SPoRDAck`. -/
noncomputable def spordAckCumProb (N : ℕ) (c : ℝ) (T r : ℕ) : ℝ :=
  ∑ u ∈ Finset.Icc 1 r, spordAckLocalProb N c T u

theorem spordAckCumProb_def (N : ℕ) (c : ℝ) (T r : ℕ) :
    spordAckCumProb N c T r = ∑ u ∈ Finset.Icc 1 r, spordAckLocalProb N c T u := by rfl

@[simp, grind =]
theorem spordAckCumProb_zero (N : ℕ) (c : ℝ) (T : ℕ) :
    spordAckCumProb N c T 0 = 0 := by simp [spordAckCumProb]

/-- Nonnegativity of `spordAckCumProb`. -/
theorem spordAckCumProb_nonneg (N : ℕ) (c : ℝ) (T r : ℕ) : 0 ≤ spordAckCumProb N c T r :=
  Finset.sum_nonneg fun _ _ ↦ spordAckLocalProb_nonneg N c T _

/-- Schedule-independent upper load sum `σ_upper(r)` at round `r` of station `v`'s local clock. -/
noncomputable def spordAckUpperSigma {N : ℕ} (W : WakeUpPattern N) (c : ℝ) (T : ℕ) (v : Fin N)
    (r : ℕ) : ℝ :=
  ∑ w ∈ W.active.filter (fun w ↦ W.wakeTime w ≤ W.wakeTime v + r - 1),
    spordAckLocalProb N c T (W.localRound w (W.wakeTime v + r - 1))

theorem spordAckUpperSigma_def {N : ℕ} (W : WakeUpPattern N) (c : ℝ) (T : ℕ) (v : Fin N)
    (r : ℕ) :
    spordAckUpperSigma W c T v r =
      ∑ w ∈ W.active.filter (fun w ↦ W.wakeTime w ≤ W.wakeTime v + r - 1),
        spordAckLocalProb N c T (W.localRound w (W.wakeTime v + r - 1)) := by rfl

/-- Nonnegativity of `spordAckUpperSigma`. -/
theorem spordAckUpperSigma_nonneg {N : ℕ} (W : WakeUpPattern N) (c : ℝ) (T : ℕ) (v : Fin N)
    (r : ℕ) : 0 ≤ spordAckUpperSigma W c T v r :=
  Finset.sum_nonneg fun _ _ ↦ spordAckLocalProb_nonneg N c T _

/-- Acknowledgment-adapted relative load sum `σ(r)` at round `r` of station `v`'s local clock,
summing `spordAckLocalProb` over `activeStationsAck S W (W.wakeTime v + r - 1)`. -/
noncomputable def spordAckRelativeSigma {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (c : ℝ)
    (T : ℕ) (v : Fin N) (r : ℕ) : ℝ :=
  ∑ w ∈ activeStationsAck S W (W.wakeTime v + r - 1),
    spordAckLocalProb N c T (W.localRound w (W.wakeTime v + r - 1))

theorem spordAckRelativeSigma_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (c : ℝ) (T : ℕ)
    (v : Fin N) (r : ℕ) :
    spordAckRelativeSigma S W c T v r =
      ∑ w ∈ activeStationsAck S W (W.wakeTime v + r - 1),
        spordAckLocalProb N c T (W.localRound w (W.wakeTime v + r - 1)) := by rfl

/-- Nonnegativity of `spordAckRelativeSigma`. -/
theorem spordAckRelativeSigma_nonneg {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (c : ℝ)
    (T : ℕ) (v : Fin N) (r : ℕ) : 0 ≤ spordAckRelativeSigma S W c T v r :=
  Finset.sum_nonneg fun _ _ ↦ spordAckLocalProb_nonneg N c T _

/-- Identification of `spordAckRelativeSigma` with `roundSigma` over `activeStationsAck`. -/
theorem spordAckRelativeSigma_eq_roundSigma {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (c : ℝ)
    (T : ℕ) (v : Fin N) (r : ℕ) :
    spordAckRelativeSigma S W c T v r =
      roundSigma (activeStationsAck S W (W.wakeTime v + r - 1))
        (fun w ↦ spordAckLocalProb N c T (W.localRound w (W.wakeTime v + r - 1))) := by
  rw [spordAckRelativeSigma_def, roundSigma_def]

/-- `spordAckRelativeSigma` is bounded above by `spordAckUpperSigma` for every schedule `S`. -/
theorem spordAckRelativeSigma_le_spordAckUpperSigma {N : ℕ} (S : Schedule N) (W : WakeUpPattern N)
    (c : ℝ) (T : ℕ) (v : Fin N) (r : ℕ) :
    spordAckRelativeSigma S W c T v r ≤ spordAckUpperSigma W c T v r := by
  rw [spordAckRelativeSigma_def, spordAckUpperSigma_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ spordAckLocalProb_nonneg N c T _)
  intro w hw
  rw [mem_activeStationsAck_iff, isActiveAck_iff] at hw
  exact Finset.mem_filter.mpr ⟨hw.1, hw.2.1⟩

/-- Coordinate Bernoulli parameter `Pr(S_{v, i, j} = 1) = spordAckPhaseProb (i + 1)`. -/
noncomputable def spordAckCoordProb (N : ℕ) (c : ℝ) (T : ℕ) : SpordAckCoord N c T → ℝ :=
  fun x ↦ spordAckPhaseProb (x.2.1.1 + 1)

theorem spordAckCoordProb_def (N : ℕ) (c : ℝ) (T : ℕ) :
    spordAckCoordProb N c T = fun x ↦ spordAckPhaseProb (x.2.1.1 + 1) := by rfl

@[simp, grind =]
theorem spordAckCoordProb_apply {N : ℕ} {c : ℝ} {T : ℕ} (x : SpordAckCoord N c T) :
    spordAckCoordProb N c T x = spordAckPhaseProb (x.2.1.1 + 1) := by rfl

/-- Nonnegativity of `spordAckCoordProb`. -/
theorem spordAckCoordProb_nonneg {N : ℕ} {c : ℝ} {T : ℕ} (x : SpordAckCoord N c T) :
    0 ≤ spordAckCoordProb N c T x := spordAckPhaseProb_nonneg _

/-- Upper bound `spordAckCoordProb N c T x ≤ 1`. -/
theorem spordAckCoordProb_le_one {N : ℕ} {c : ℝ} {T : ℕ} (x : SpordAckCoord N c T) :
    spordAckCoordProb N c T x ≤ 1 := (spordAckPhaseProb_le_half _).trans (by norm_num)

/-- Probability of a decidable event `E : SpordAckArray N c T → Prop` under `spordAckCoordProb`. -/
noncomputable def spordAckProb {N : ℕ} {c : ℝ} {T : ℕ} (E : SpordAckArray N c T → Prop)
    [DecidablePred E] : ℝ :=
  prodProb (spordAckCoordProb N c T) E

theorem spordAckProb_def {N : ℕ} {c : ℝ} {T : ℕ} (E : SpordAckArray N c T → Prop)
    [DecidablePred E] :
    spordAckProb E = prodProb (spordAckCoordProb N c T) E := by rfl

/-- Global round at which coordinate `x = (u, i, j)` is consulted under `W`. -/
def spordAckCoordTime {N : ℕ} {c : ℝ} {T : ℕ} (W : WakeUpPattern N) (x : SpordAckCoord N c T) :
    ℕ :=
  W.wakeTime x.1 + x.2.1.1 * T + x.2.2.1

theorem spordAckCoordTime_def {N : ℕ} {c : ℝ} {T : ℕ} (W : WakeUpPattern N)
    (x : SpordAckCoord N c T) :
    spordAckCoordTime W x = W.wakeTime x.1 + x.2.1.1 * T + x.2.2.1 := by rfl

@[simp, grind =]
theorem spordAckCoordTime_apply {N : ℕ} {c : ℝ} {T : ℕ} (W : WakeUpPattern N) (u : Fin N)
    (i : Fin (spordAckNumPhases N c)) (j : Fin T) :
    spordAckCoordTime W (u, i, j) = W.wakeTime u + i.1 * T + j.1 := by rfl

/-! ### Cumulative transmission probability bound -/

private lemma sum_inv_sqrt_phase_tail_le {T : ℕ} (hT : 1 ≤ T) :
    ∀ d : ℕ,
      (∑ u ∈ Finset.Icc (3 * T + 1) (3 * T + d),
        (1 / Real.sqrt ((((u - 1) / T + 1 : ℕ) : ℝ)))) ≤
        2 * Real.sqrt (((3 * T + d : ℕ) : ℝ) * (T : ℝ)) - 2 * Real.sqrt 3 * (T : ℝ)
  | 0 => by
    have hempty : Finset.Icc (3 * T + 1) (3 * T + 0) = ∅ := by
      ext u; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, add_zero]
    have hEq : ((3 * T : ℕ) : ℝ) * (T : ℝ) = 3 * (T : ℝ) ^ 2 := by push_cast; ring
    rw [hEq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; linarith
  | d + 1 => by
    set r := 3 * T + d
    have hsplit : Finset.Icc (3 * T + 1) (r + 1) =
        insert (r + 1) (Finset.Icc (3 * T + 1) r) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show 3 * T + (d + 1) = r + 1 by omega, hsplit,
      Finset.sum_insert (by simp : r + 1 ∉ Finset.Icc (3 * T + 1) r), Nat.add_sub_cancel]
    set i := r / T + 1
    set a := Real.sqrt (((r + 1 : ℕ) : ℝ) * (T : ℝ))
    set b := Real.sqrt ((r : ℝ) * (T : ℝ))
    have ha_sq : a ^ 2 = ((r + 1 : ℕ) : ℝ) * (T : ℝ) := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = (r : ℝ) * (T : ℝ) := Real.sq_sqrt (by positivity)
    have hba : b ≤ a := Real.sqrt_le_sqrt (by gcongr; exact_mod_cast Nat.le_succ r)
    have hr_lt : r + 1 ≤ i * T := by
      have hdiv_mod := Nat.div_add_mod r T
      have hmod : r % T < T := Nat.mod_lt r (by omega)
      dsimp [i]; nlinarith
    have ha_le : a ≤ Real.sqrt (i : ℝ) * (T : ℝ) := by
      have hsq_le : a ^ 2 ≤ (Real.sqrt (i : ℝ) * (T : ℝ)) ^ 2 := by
        rw [ha_sq, mul_pow, Real.sq_sqrt (by positivity)]
        have hcast : ((r + 1 : ℕ) : ℝ) ≤ (i : ℝ) * (T : ℝ) := by exact_mod_cast hr_lt
        nlinarith [show (0 : ℝ) ≤ (T : ℝ) by positivity]
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    have hdiff_sq : (a + b) * (a - b) = (T : ℝ) := by
      calc (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring
        _ = ((r + 1 : ℕ) : ℝ) * (T : ℝ) - (r : ℝ) * (T : ℝ) := by rw [ha_sq, hb_sq]
        _ = (T : ℝ) := by push_cast; ring
    have hstep_mul : (T : ℝ) ≤ 2 * Real.sqrt (i : ℝ) * (T : ℝ) * (a - b) := by
      calc (T : ℝ) = (a + b) * (a - b) := hdiff_sq.symm
        _ ≤ (2 * (Real.sqrt (i : ℝ) * (T : ℝ))) * (a - b) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg ((r : ℝ) * (T : ℝ))])
            (by linarith)
        _ = 2 * Real.sqrt (i : ℝ) * (T : ℝ) * (a - b) := by ring
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have hstep : 1 / Real.sqrt (i : ℝ) ≤ 2 * (a - b) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; nlinarith
    linarith [sum_inv_sqrt_phase_tail_le hT d]

/-- Cumulative transmission probability upper bound: for `T ≥ 1` and `r ≥ 2`,
`spordAckCumProb N c T r < 2 * √(T * r * log r)`. -/
theorem spordAckCumProb_lt_two_sqrt_mul_log (N : ℕ) (c : ℝ) {T r : ℕ} (hT : 1 ≤ T)
    (hr : 2 ≤ r) :
    spordAckCumProb N c T r < 2 * Real.sqrt ((T : ℝ) * (r : ℝ) * Real.log (r : ℝ)) := by
  have hle_unb : spordAckCumProb N c T r ≤
      ∑ u ∈ Finset.Icc 1 r, spordAckPhaseProb ((u - 1) / T + 1) := by
    rw [spordAckCumProb_def]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [spordAckLocalProb_def]
    split_ifs
    · exact le_rfl
    · exact spordAckPhaseProb_nonneg _
  refine hle_unb.trans_lt ?_
  have hlog_r_ge : (1 / 2 : ℝ) ≤ Real.log (r : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hr))
  by_cases hr3 : r ≤ 3 * T
  · have hhead : (∑ u ∈ Finset.Icc 1 r, spordAckPhaseProb ((u - 1) / T + 1)) = (r : ℝ) / 2 := by
      have hterm : ∀ u ∈ Finset.Icc 1 r, spordAckPhaseProb ((u - 1) / T + 1) = 1 / 2 := by
        intro u hu; rw [Finset.mem_Icc] at hu
        have hdiv : (u - 1) / T ≤ 2 :=
          Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
        exact spordAckPhaseProb_of_le_three (Nat.le_add_left 1 _) (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
      simp [div_eq_mul_inv]
    rw [hhead]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr_le_3T : (r : ℝ) ≤ 3 * (T : ℝ) := by exact_mod_cast hr3
    have hmul_log : (T : ℝ) * (r : ℝ) * (1 / 2) ≤ (T : ℝ) * (r : ℝ) * Real.log (r : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_r_ge (by positivity)
    nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 * T ≤ r)
    set R := 3 * T + d
    have hR4 : 4 ≤ R := by dsimp [R]; omega
    have hpart : Finset.Icc 1 R = Finset.Icc 1 (3 * T) ∪ Finset.Icc (3 * T + 1) R := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (3 * T)) (Finset.Icc (3 * T + 1) R) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2; rw [Finset.mem_Icc] at hu1 hu2; omega
    rw [hpart, Finset.sum_union hdisj]
    have hhead : (∑ u ∈ Finset.Icc 1 (3 * T), spordAckPhaseProb ((u - 1) / T + 1)) =
        (3 / 2 : ℝ) * (T : ℝ) := by
      have hterm : ∀ u ∈ Finset.Icc 1 (3 * T), spordAckPhaseProb ((u - 1) / T + 1) = 1 / 2 := by
        intro u hu; rw [Finset.mem_Icc] at hu
        have hdiv : (u - 1) / T ≤ 2 :=
          Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
        exact spordAckPhaseProb_of_le_three (Nat.le_add_left 1 _) (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
      simp only [nsmul_eq_mul]; push_cast; ring
    have htail_le : (∑ u ∈ Finset.Icc (3 * T + 1) R, spordAckPhaseProb ((u - 1) / T + 1)) ≤
        Real.sqrt (Real.log (R : ℝ)) *
          ∑ u ∈ Finset.Icc (3 * T + 1) R, (1 / Real.sqrt ((((u - 1) / T + 1 : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [Finset.mem_Icc] at hu
      set i := (u - 1) / T + 1
      have hi4 : 4 ≤ i := by
        have h3 : 3 ≤ (u - 1) / T := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      have hi_le_R : i ≤ R := by have := Nat.div_le_self (u - 1) T; omega
      rw [spordAckPhaseProb_of_four_le hi4]
      refine (min_le_right _ _).trans ?_
      rw [Real.sqrt_div (le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < i)))),
        div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by exact_mod_cast hi_le_R)))
        (by positivity)
    have htele : Real.sqrt (Real.log (R : ℝ)) *
        (∑ u ∈ Finset.Icc (3 * T + 1) R, (1 / Real.sqrt ((((u - 1) / T + 1 : ℕ) : ℝ)))) ≤
        Real.sqrt (Real.log (R : ℝ)) *
          (2 * Real.sqrt ((R : ℝ) * (T : ℝ)) - 2 * Real.sqrt 3 * (T : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inv_sqrt_phase_tail_le hT d)
        (Real.sqrt_nonneg (Real.log (R : ℝ)))
    have hprod_sqrt : Real.sqrt (Real.log (R : ℝ)) * Real.sqrt ((R : ℝ) * (T : ℝ)) =
        Real.sqrt ((T : ℝ) * (R : ℝ) * Real.log (R : ℝ)) := by
      rw [← Real.sqrt_mul (le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < R))))]
      congr 1; ring
    have hlogR_ge1 : (1 : ℝ) ≤ Real.log (R : ℝ) :=
      one_lt_log_four.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hR4))
    have hsqrt_logR_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (R : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlogR_ge1
    have hsqrt3 : (3 / 2 : ℝ) < 2 * Real.sqrt 3 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    rw [hhead]
    have hcomb : (3 / 2 : ℝ) * (T : ℝ) +
        Real.sqrt (Real.log (R : ℝ)) *
          (2 * Real.sqrt ((R : ℝ) * (T : ℝ)) - 2 * Real.sqrt 3 * (T : ℝ)) =
        2 * Real.sqrt ((T : ℝ) * (R : ℝ) * Real.log (R : ℝ)) +
          (T : ℝ) * (3 / 2 - 2 * Real.sqrt 3 * Real.sqrt (Real.log (R : ℝ))) := by
      rw [← hprod_sqrt]; ring
    have hmul3 : 2 * Real.sqrt 3 ≤ 2 * Real.sqrt 3 * Real.sqrt (Real.log (R : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hsqrt_logR_ge1
    nlinarith [htail_le.trans htele]

/-! ### Good-round density bounds -/

private lemma sum_relative_localProb_le {p : ℕ → ℝ} (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_anti : ∀ ⦃u₁ u₂ : ℕ⦄, 1 ≤ u₁ → u₁ ≤ u₂ → p u₂ ≤ p u₁) (tv tw L : ℕ) :
    ∑ r ∈ (Finset.Icc 1 L).filter (fun r ↦ tw ≤ tv + r - 1),
      p ((tv + r - 1) - tw + 1) ≤ ∑ u ∈ Finset.Icc 1 L, p u := by
  by_cases htw : tw ≤ tv
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ hp_nonneg _)).trans
      (Finset.sum_le_sum fun r hr ↦ hp_anti (Finset.mem_Icc.mp hr).1 (by omega))
  · let f : ℕ → ℕ := fun r ↦ (tv + r - 1) - tw + 1
    have hinj : Set.InjOn f ((Finset.Icc 1 L).filter (fun r ↦ tw ≤ tv + r - 1)) := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      dsimp [f] at hfeq; omega
    have hsub :
        ((Finset.Icc 1 L).filter (fun r ↦ tw ≤ tv + r - 1)).image f ⊆ Finset.Icc 1 L := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      rw [Finset.mem_Icc]; dsimp [f]; omega
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ hp_nonneg _)

/-- In any wake-up pattern `W` with at most `k` active stations, the sum of `spordAckUpperSigma`
over `r ∈ [1, L]` is at most `k * spordAckCumProb N c T L`. -/
theorem sum_spordAckUpperSigma_le {N : ℕ} (W : WakeUpPattern N) (c : ℝ) (T : ℕ) (v : Fin N)
    {k L : ℕ} (hk : W.active.card ≤ k) :
    ∑ r ∈ Finset.Icc 1 L, spordAckUpperSigma W c T v r ≤ (k : ℝ) * spordAckCumProb N c T L := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [spordAckUpperSigma, spordAckCumProb]
  · simp only [spordAckUpperSigma_def, WakeUpPattern.localRound_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      ∑ w ∈ W.active, ∑ r ∈ Finset.Icc 1 L,
          (if W.wakeTime w ≤ W.wakeTime v + r - 1 then
            spordAckLocalProb N c T ((W.wakeTime v + r - 1) - W.wakeTime w + 1) else 0)
          = ∑ w ∈ W.active,
              ∑ r ∈ (Finset.Icc 1 L).filter (fun r ↦ W.wakeTime w ≤ W.wakeTime v + r - 1),
                spordAckLocalProb N c T ((W.wakeTime v + r - 1) - W.wakeTime w + 1) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
      _ ≤ ∑ _w ∈ W.active, spordAckCumProb N c T L :=
        Finset.sum_le_sum fun w _ ↦ by
          rw [spordAckCumProb_def]
          exact sum_relative_localProb_le (spordAckLocalProb_nonneg N c T)
            (fun _ _ h1 h2 ↦ spordAckLocalProb_antitone hT h1 h2) (W.wakeTime v) (W.wakeTime w) L
      _ = (W.active.card : ℝ) * spordAckCumProb N c T L := by simp
      _ ≤ (k : ℝ) * spordAckCumProb N c T L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (spordAckCumProb_nonneg N c T L)

/-- Sharp good-round density bound: for `c ≥ max 65536 (4096 * (d + 10))`, `2 ≤ N`, `2 ≤ k`
with `log (log N) ≤ d * log k`, `T = ⌈log N⌉₊`, and `i_max = ⌈c * k ^ 2 / log k⌉₊`, at least
`(i_max * T + 1) / 2` local rounds `r ∈ [1, i_max * T]` satisfy
`spordAckUpperSigma W c T v r ≤ (1 / 4) * log k`. -/
theorem card_spordAck_rounds_sigma_le_quarter_ge {N k : ℕ} {d c : ℝ}
    (hc : max 65536 (4096 * (d + 10)) ≤ c)
    (hN : 2 ≤ N) (hk2 : 2 ≤ k)
    (hlogN : Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ))
    (W : WakeUpPattern N) (hcard : W.active.card ≤ k) (v : Fin N) :
    let T := Nat.ceil (Real.log (N : ℝ))
    let i_max := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ))
    (i_max * T + 1) / 2 ≤
      ((Finset.Icc 1 (i_max * T)).filter
        (fun r ↦ spordAckUpperSigma W c T v r ≤ (1 / 4 : ℝ) * Real.log (k : ℝ))).card := by
  intro T i_max
  have hc_ge1 : 65536 ≤ c := (le_max_left _ _).trans hc
  have hc_ge2 : 4096 * (d + 10) ≤ c := (le_max_right _ _).trans hc
  have hlog2_le_k : Real.log 2 ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
  have hlogk_ge_half : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) := half_le_log_two.trans hlog2_le_k
  have hlogN_ge_half : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_lt_k : Real.log (k : ℝ) < (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk_pos).trans_lt (by linarith)
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hT_le : (T : ℝ) ≤ 4 * Real.log (N : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (N : ℝ))]
  have hlogT : Real.log (T : ℝ) ≤ (d + 2) * Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hT_le
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by linarith), Real.log_pow] at h1
    push_cast at h1; linarith
  have hi_ge2 : 2 ≤ i_max := by
    have hgt : (2 : ℝ) ≤ (i_max : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      rw [le_div_iff₀ (by linarith)]
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      nlinarith
    exact_mod_cast hgt
  have hi_le : (i_max : ℝ) ≤ 4 * c * (k : ℝ) ^ 2 := by
    have hceil : (i_max : ℝ) < c * (k : ℝ) ^ 2 / Real.log (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv_le : c * (k : ℝ) ^ 2 / Real.log (k : ℝ) ≤ 2 * c * (k : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hlogk_ge_half (by positivity : 0 ≤ 2 * c * (k : ℝ) ^ 2)
      linarith
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  have hlog_i : Real.log (i_max : ℝ) ≤ (20 + c / 32768) * Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hi_le
    rw [show 4 * c * (k : ℝ) ^ 2 = ((2 : ℝ) ^ (18 : ℕ) * (c / 65536)) * (k : ℝ) ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < c / 65536)
    push_cast at h1; nlinarith
  set L := i_max * T
  have hL2 : 2 ≤ L := by dsimp [L]; nlinarith
  have hlogL : 256 * Real.log (L : ℝ) ≤ c * Real.log (k : ℝ) := by
    have hL_split : Real.log (L : ℝ) = Real.log (i_max : ℝ) + Real.log (T : ℝ) := by
      dsimp [L]; push_cast; exact Real.log_mul (by positivity) (by positivity)
    rw [hL_split]
    have hsum : Real.log (i_max : ℝ) + Real.log (T : ℝ) ≤
        (d + 22 + c / 32768) * Real.log (k : ℝ) := by linarith
    calc 256 * (Real.log (i_max : ℝ) + Real.log (T : ℝ))
        ≤ (256 * (d + 22 + c / 32768)) * Real.log (k : ℝ) := by linarith
      _ ≤ c * Real.log (k : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hL_ge : c * (k : ℝ) ^ 2 * (T : ℝ) ≤ (L : ℝ) * Real.log (k : ℝ) := by
    have hi_mul : c * (k : ℝ) ^ 2 ≤ (i_max : ℝ) * Real.log (k : ℝ) :=
      (div_le_iff₀ (by linarith)).mp (Nat.le_ceil _)
    calc c * (k : ℝ) ^ 2 * (T : ℝ)
        ≤ ((i_max : ℝ) * Real.log (k : ℝ)) * (T : ℝ) :=
          mul_le_mul_of_nonneg_right hi_mul (by positivity)
      _ = (L : ℝ) * Real.log (k : ℝ) := by dsimp [L]; push_cast; ring
  have hsum_lt : ∑ r ∈ Finset.Icc 1 L, spordAckUpperSigma W c T v r <
      ((L : ℝ) / 2) * ((1 / 4 : ℝ) * Real.log (k : ℝ)) := by
    have hsq_le : (2 * (k : ℝ) * Real.sqrt ((T : ℝ) * (L : ℝ) * Real.log (L : ℝ))) ^ 2 ≤
        (((L : ℝ) / 2) * ((1 / 4 : ℝ) * Real.log (k : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : ((k : ℝ) ^ 2 * (T : ℝ) * (L : ℝ)) * (256 * Real.log (L : ℝ)) ≤
          ((k : ℝ) ^ 2 * (T : ℝ) * (L : ℝ)) * (c * Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogL (by positivity)
      have h2 : (c * (k : ℝ) ^ 2 * (T : ℝ)) * ((L : ℝ) * Real.log (k : ℝ)) ≤
          ((L : ℝ) * Real.log (k : ℝ)) * ((L : ℝ) * Real.log (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_ge (by positivity)
      linarith
    calc ∑ r ∈ Finset.Icc 1 L, spordAckUpperSigma W c T v r
        ≤ (k : ℝ) * spordAckCumProb N c T L := sum_spordAckUpperSigma_le W c T v hcard
      _ < (k : ℝ) * (2 * Real.sqrt ((T : ℝ) * (L : ℝ) * Real.log (L : ℝ))) :=
          mul_lt_mul_of_pos_left (spordAckCumProb_lt_two_sqrt_mul_log N c hT1 hL2) hk_pos
      _ ≤ ((L : ℝ) / 2) * ((1 / 4 : ℝ) * Real.log (k : ℝ)) := by
          linarith [(abs_le_of_sq_le_sq' hsq_le (by positivity)).2]
  set G := (Finset.Icc 1 L).filter
    (fun r ↦ spordAckUpperSigma W c T v r ≤ (1 / 4 : ℝ) * Real.log (k : ℝ))
  set B := (Finset.Icc 1 L).filter
    (fun r ↦ ¬ spordAckUpperSigma W c T v r ≤ (1 / 4 : ℝ) * Real.log (k : ℝ))
  have hpart : G.card + B.card = L := by
    simpa [G, B, Nat.card_Icc] using Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 L)
      (fun r ↦ spordAckUpperSigma W c T v r ≤ (1 / 4 : ℝ) * Real.log (k : ℝ))
  have hB_mul : (B.card : ℝ) * ((1 / 4 : ℝ) * Real.log (k : ℝ)) ≤
      ∑ r ∈ Finset.Icc 1 L, spordAckUpperSigma W c T v r := by
    calc (B.card : ℝ) * ((1 / 4 : ℝ) * Real.log (k : ℝ))
        = ∑ _r ∈ B, ((1 / 4 : ℝ) * Real.log (k : ℝ)) := by simp
      _ ≤ ∑ r ∈ B, spordAckUpperSigma W c T v r :=
          Finset.sum_le_sum fun r hr ↦ le_of_not_ge (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r ∈ Finset.Icc 1 L, spordAckUpperSigma W c T v r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ spordAckUpperSigma_nonneg W c T v _)
  have hB_lt : 2 * (B.card : ℝ) < (L : ℝ) := by
    have hlt := hB_mul.trans_lt hsum_lt
    nlinarith
  have h2B : 2 * B.card < L := by exact_mod_cast hB_lt
  omega

/-- Literal threshold corollary (`4 * √2 * log k`): under the hypotheses of
`card_spordAck_rounds_sigma_le_quarter_ge`, at least `(i_max * T + 1) / 2` local rounds
`r ∈ [1, i_max * T]` satisfy `spordAckRelativeSigma S W c T v r ≤ 4 * √2 * log k`. -/
theorem card_spordAck_rounds_sigma_le_four_sqrt_two_ge {N k : ℕ} {d c : ℝ}
    (hc : max 65536 (4096 * (d + 10)) ≤ c)
    (hN : 2 ≤ N) (hk2 : 2 ≤ k)
    (hlogN : Real.log (Real.log (N : ℝ)) ≤ d * Real.log (k : ℝ))
    (S : Schedule N) (W : WakeUpPattern N) (hcard : W.active.card ≤ k) (v : Fin N) :
    let T := Nat.ceil (Real.log (N : ℝ))
    let i_max := Nat.ceil (c * (k : ℝ) ^ 2 / Real.log (k : ℝ))
    (i_max * T + 1) / 2 ≤
      ((Finset.Icc 1 (i_max * T)).filter
        (fun r ↦ spordAckRelativeSigma S W c T v r ≤ 4 * Real.sqrt 2 * Real.log (k : ℝ))).card := by
  intro T i_max
  refine (card_spordAck_rounds_sigma_le_quarter_ge hc hN hk2 hlogN W hcard v).trans
    (Finset.card_le_card fun r hr ↦ ?_)
  rcases Finset.mem_filter.mp hr with ⟨hrIcc, hle⟩
  refine Finset.mem_filter.mpr ⟨hrIcc, ?_⟩
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
      (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk2)))
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact (spordAckRelativeSigma_le_spordAckUpperSigma S W c T v r).trans
    (hle.trans (mul_le_mul_of_nonneg_right (by linarith) hlogk_nn))

/-! ### Genuine `WakeUpPattern` counterexamples for source discrepancies -/

/-- Literal uncapped phase probability `√(log i / i)` for `i ≥ 4` before the `min (1 / 2)` cap. -/
noncomputable def spordAckUncappedPhaseProb (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ 3 then 1 / 2 else Real.sqrt (Real.log (i : ℝ) / (i : ℝ))

theorem spordAckUncappedPhaseProb_def (i : ℕ) :
    spordAckUncappedPhaseProb i =
      if i = 0 then 0 else if i ≤ 3 then 1 / 2 else Real.sqrt (Real.log (i : ℝ) / (i : ℝ)) := by
  rfl

/-- Counterexample on a genuine `WakeUpPattern 20` showing `spordAckUncappedPhaseProb 4 > 1 / 2`,
non-antitonicity between phases `3` and `4`, and violation of `p * 4 ^ (-σ)` at phase `4`. -/
theorem spordAck_uncapped_counterexample :
    1 / 2 < spordAckUncappedPhaseProb 4 ∧
    spordAckUncappedPhaseProb 3 < spordAckUncappedPhaseProb 4 ∧
    ∃ (W : WakeUpPattern 20) (v : Fin 20),
      v ∈ W.active ∧ W.active.card = 20 ∧
      stationRoundSuccessProb W.active (fun _ ↦ spordAckUncappedPhaseProb 4) v <
        spordAckUncappedPhaseProb 4 *
          (1 / 4 : ℝ) ^ (roundSigma W.active (fun _ ↦ spordAckUncappedPhaseProb 4)) := by
  set p4 := spordAckUncappedPhaseProb 4
  have hp4_eq : p4 = Real.sqrt (Real.log 2 / 2) := by
    have hdef : p4 = Real.sqrt (Real.log (4 : ℝ) / (4 : ℝ)) := by
      simp [p4, spordAckUncappedPhaseProb]
    rw [hdef]
    apply congrArg Real.sqrt
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hp3_eq : spordAckUncappedPhaseProb 3 = 1 / 2 := by simp [spordAckUncappedPhaseProb]
  have hp4_gt : (588 / 1000 : ℝ) < p4 := by
    rw [hp4_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 588 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.log_two_gt_d9])
  have hp4_lt : p4 < 3 / 5 := by
    rw [hp4_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
    exact Real.sqrt_lt_sqrt (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9])
  refine ⟨by linarith, by linarith, ⟨Finset.univ, fun _ ↦ 0⟩, 0, Finset.mem_univ 0, by simp, ?_⟩
  have hsigma : roundSigma (Finset.univ : Finset (Fin 20)) (fun _ ↦ p4) = 20 * p4 := by
    rw [roundSigma_def]; simp
  have hsucc : stationRoundSuccessProb (Finset.univ : Finset (Fin 20)) (fun _ ↦ p4) 0 =
      p4 * (1 - p4) ^ 19 := by
    rw [stationRoundSuccessProb_of_mem _ (Finset.mem_univ 0), Finset.prod_const]
    simp
  rw [hsucc, hsigma]
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  have hpow19 : (1 - p4) ^ 19 < (412 / 1000 : ℝ) ^ 19 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have hrpow12 : (1 / 4 : ℝ) ^ (12 : ℝ) < (1 / 4 : ℝ) ^ (20 * p4) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by linarith)
  exact hpow19.trans ((by norm_num : (412 / 1000 : ℝ) ^ 19 < (1 / 4 : ℝ) ^ (12 : ℝ)).trans hrpow12)

/-- Literal 1-indexed `i * T + j` schedule offset (`1 ≤ i ≤ M`, `1 ≤ j ≤ T`). -/
def spordOneIndexedOffsetSchedule {N M T : ℕ} (S : Fin N → Fin M → Fin T → Bool) : Schedule N :=
  fun v r ↦
    if hT : 0 < T then
      if _hr : T + 1 ≤ r then
        if hi : (r - 1) / T - 1 < M then
          S v ⟨(r - 1) / T - 1, hi⟩ ⟨(r - 1) % T, Nat.mod_lt _ hT⟩
        else false
      else false
    else false

theorem spordOneIndexedOffsetSchedule_def {N M T : ℕ} (S : Fin N → Fin M → Fin T → Bool)
    (v : Fin N) (r : ℕ) :
    spordOneIndexedOffsetSchedule S v r =
      if hT : 0 < T then
        if _hr : T + 1 ≤ r then
          if hi : (r - 1) / T - 1 < M then
            S v ⟨(r - 1) / T - 1, hi⟩ ⟨(r - 1) % T, Nat.mod_lt _ hT⟩
          else false
        else false
      else false := by rfl

/-- Witness confirming that the literal `i * T + j` offset leaves all local rounds `1 ≤ r ≤ T`
identically `false` and prevents any station from succeeding within `T` rounds. -/
theorem spord_one_indexed_offset_skip_witness {N M T : ℕ} (S : Fin N → Fin M → Fin T → Bool)
    (v : Fin N) :
    (∀ r ∈ Finset.Icc 1 T, spordOneIndexedOffsetSchedule S v r = false) ∧
    ∀ W : WakeUpPattern N, ¬ succeedsWithinAck (spordOneIndexedOffsetSchedule S) W v T := by
  refine ⟨fun r hr ↦ ?_, fun W hsucc ↦ ?_⟩
  · rw [Finset.mem_Icc] at hr
    simp [spordOneIndexedOffsetSchedule, show ¬ T + 1 ≤ r by omega]
  · rcases (succeedsWithinAck_iff_exists_lt _ W v T).mp hsucc with ⟨d, hd, hs⟩
    rcases (transmitsAck_iff _ W v _).mp ((succeedsAtAck_iff _ W v _).mp hs).1 with ⟨_, hS⟩
    rw [WakeUpPattern.localRound_add] at hS
    simp [spordOneIndexedOffsetSchedule, show ¬ T + 1 ≤ d + 1 by omega] at hS

/-- Genuine `WakeUpPattern 16` counterexample showing that under threshold `4 * √2 * log k`
(`k = 16`, `c = 1`, `T = 1`, `r = 9`), `1 < σ ≤ 4 * √2 * log 16`, yet
`totalRoundSuccessProb W.active p < 16 ^ (-1 / 2)`. -/
theorem spordAck_four_sqrt_two_thinning_counterexample :
    let W : WakeUpPattern 16 := ⟨Finset.univ, fun _ ↦ 0⟩
    let p : Fin 16 → ℝ := fun _ ↦ spordAckLocalProb 16 1 1 9
    W.active.card = 16 ∧
    1 < roundSigma W.active p ∧
    roundSigma W.active p ≤ 4 * Real.sqrt 2 * Real.log (16 : ℝ) ∧
    totalRoundSuccessProb W.active p < (16 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro W p
  have hlog3_lt : Real.log 3 < 9 / 8 := by
    have h1 : (265 / 256 : ℝ) ≤ Real.exp (9 / 256) := by
      linarith [Real.add_one_le_exp (9 / 256 : ℝ)]
    have hexp : (3 : ℝ) < Real.exp (9 / 8) := by
      calc (3 : ℝ) < (265 / 256 : ℝ) ^ 32 := by norm_num
        _ ≤ (Real.exp (9 / 256)) ^ 32 := pow_le_pow_left₀ (by norm_num) h1 32
        _ = Real.exp (9 / 8) := by rw [← Real.exp_nat_mul]; norm_num
    rwa [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hlog9_eq : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hsqrt_lt_half : Real.sqrt (Real.log 9 / 9) < 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt (by linarith [one_lt_log_three]) (by linarith)
  have hsqrt_gt : (4 / 9 : ℝ) < Real.sqrt (Real.log 9 / 9) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [one_lt_log_three])
  have hM_ge9 : 9 ≤ spordAckNumPhases 16 1 := by
    have hlog16_lt : Real.log (16 : ℝ) < 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    have hquot : (9 : ℝ) ≤ 1 * (16 : ℝ) ^ 2 / Real.log (16 : ℝ) := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith
    exact ((Nat.ceil_mono hquot).trans_eq' (by simp)).trans (ceil_le_spordAckNumPhases 16 1)
  have hp_val : spordAckLocalProb 16 1 1 9 = Real.sqrt (Real.log 9 / 9) := by
    rw [spordAckLocalProb_of_mem_window le_rfl (by omega) (by omega),
      show (9 - 1) / 1 + 1 = 9 by omega, spordAckPhaseProb_of_four_le (by omega)]
    push_cast
    exact min_eq_right hsqrt_lt_half.le
  have hsigma : roundSigma W.active p = 16 * Real.sqrt (Real.log 9 / 9) := by
    rw [roundSigma_def]; simp [W, p, hp_val]
  have hlog16_ge2 : (2 : ℝ) ≤ Real.log (16 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith [half_le_log_two]
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨by simp [W], by rw [hsigma]; linarith, by rw [hsigma]; nlinarith, ?_⟩
  have htot : totalRoundSuccessProb W.active p =
      16 * Real.sqrt (Real.log 9 / 9) * (1 - Real.sqrt (Real.log 9 / 9)) ^ 15 := by
    rw [totalRoundSuccessProb_def]
    have hterm : ∀ v ∈ W.active, stationRoundSuccessProb W.active p v =
        Real.sqrt (Real.log 9 / 9) * (1 - Real.sqrt (Real.log 9 / 9)) ^ 15 := by
      intro v hv
      have herase : (W.active.erase v).card = 15 := by simp [W]
      rw [stationRoundSuccessProb_of_mem p hv]
      have hprod : (∏ w ∈ W.active.erase v, (1 - p w)) =
          (1 - Real.sqrt (Real.log 9 / 9)) ^ 15 := by
        calc (∏ w ∈ W.active.erase v, (1 - p w))
            = ∏ _w ∈ W.active.erase v, (1 - Real.sqrt (Real.log 9 / 9)) :=
              Finset.prod_congr rfl fun _ _ ↦ by dsimp [p]; rw [hp_val]
          _ = (1 - Real.sqrt (Real.log 9 / 9)) ^ 15 := by rw [Finset.prod_const, herase]
      rw [hprod]; dsimp [p]; rw [hp_val]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hWcard : W.active.card = 16 := by simp [W]
    rw [hWcard]; simp only [nsmul_eq_mul]; push_cast; ring
  have hrpow16 : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
  rw [htot, hrpow16]
  have hpow15 : (1 - Real.sqrt (Real.log 9 / 9)) ^ 15 < (5 / 9 : ℝ) ^ 15 :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have hnn2 : 0 ≤ (1 - Real.sqrt (Real.log 9 / 9)) ^ 15 := pow_nonneg (by linarith) 15
  have hprod_lt : 16 * Real.sqrt (Real.log 9 / 9) * (1 - Real.sqrt (Real.log 9 / 9)) ^ 15 <
      8 * (5 / 9 : ℝ) ^ 15 := by
    nlinarith [Real.sqrt_nonneg (Real.log 9 / 9)]
  exact hprod_lt.trans (by norm_num)

/-! ### Acknowledgment filtration and exact single-round conditional slice identities -/

/-- `succeededBeforeAck (spordAckSchedule ω) W t` depends only on coordinates `< t`. -/
theorem dependsBefore_succeededBeforeAck_spordAckSchedule {N : ℕ} {c : ℝ} {T : ℕ}
    (W : WakeUpPattern N) (t : ℕ) :
    DependsBefore (spordAckCoordTime (c := c) (T := T) W) t
      (fun ω : SpordAckArray N c T ↦ succeededBeforeAck (spordAckSchedule ω) W t) := by
  induction t with
  | zero => rw [dependsBefore_iff]; intro _ _ _; simp
  | succ t ih =>
    rw [dependsBefore_iff]
    intro ω₁ ω₂ hlt
    have hprev : succeededBeforeAck (spordAckSchedule ω₁) W t =
        succeededBeforeAck (spordAckSchedule ω₂) W t :=
      (dependsBefore_iff _ _ _).mp ih fun x hx ↦ hlt x (Nat.lt_succ_of_lt hx)
    have htx : transmittingAck (spordAckSchedule ω₁) W t =
        transmittingAck (spordAckSchedule ω₂) W t := by
      ext u
      simp only [mem_transmittingAck_iff, transmitsAck_iff, hprev, spordAckSchedule_def]
      by_cases hwt : W.wakeTime u ≤ t
      · split_ifs with hT _ hi
        · have htime : spordAckCoordTime W
              (u, ⟨(W.localRound u t - 1) / T, hi⟩,
                ⟨(W.localRound u t - 1) % T, Nat.mod_lt _ hT⟩) = t := by
            rw [spordAckCoordTime_apply]; simp only
            rw [WakeUpPattern.localRound_def, Nat.add_sub_cancel]
            have hdiv := Nat.div_add_mod (t - W.wakeTime u) T
            rw [Nat.mul_comm] at hdiv; omega
          rw [hlt _ (by rw [htime]; exact Nat.lt_succ_self t)]
        all_goals rfl
      · simp [hwt]
    ext u
    rw [mem_succeededBeforeAck_succ_iff, mem_succeededBeforeAck_succ_iff, hprev,
      succeedsAtAck_def, succeedsAtAck_def, htx]

/-- `activeStationsAck (spordAckSchedule ω) W t` depends only on coordinates `< t`. -/
theorem dependsBefore_activeStationsAck_spordAckSchedule {N : ℕ} {c : ℝ} {T : ℕ}
    (W : WakeUpPattern N) (t : ℕ) :
    DependsBefore (spordAckCoordTime (c := c) (T := T) W) t
      (fun ω : SpordAckArray N c T ↦ activeStationsAck (spordAckSchedule ω) W t) := by
  rw [dependsBefore_iff]
  intro ω₁ ω₂ hlt
  have hprev := (dependsBefore_iff _ _ _).mp
    (dependsBefore_succeededBeforeAck_spordAckSchedule W t) hlt
  ext u; simp [mem_activeStationsAck_iff, isActiveAck_iff, hprev]

/-- `spordAckRelativeSigma (spordAckSchedule ω) W c T v r` depends only on coordinates strictly
before `W.wakeTime v + r - 1`. -/
theorem dependsBefore_spordAckRelativeSigma {N : ℕ} {c : ℝ} {T : ℕ} (W : WakeUpPattern N)
    (v : Fin N) (r : ℕ) :
    DependsBefore (spordAckCoordTime (c := c) (T := T) W) (W.wakeTime v + r - 1)
      (fun ω : SpordAckArray N c T ↦
        spordAckRelativeSigma (spordAckSchedule ω) W c T v r) := by
  rw [dependsBefore_iff]
  intro ω₁ ω₂ hlt
  have hact := (dependsBefore_iff _ _ _).mp
    (dependsBefore_activeStationsAck_spordAckSchedule W (W.wakeTime v + r - 1)) hlt
  simp [spordAckRelativeSigma_def, hact]

/-- `succeedsAtAck (spordAckSchedule ω) W v t` depends only on coordinates `≤ t`. -/
theorem dependsLe_succeedsAtAck_spordAckSchedule {N : ℕ} {c : ℝ} {T : ℕ} (W : WakeUpPattern N)
    (v : Fin N) (t : ℕ) :
    DependsLe (spordAckCoordTime (c := c) (T := T) W) t
      (fun ω : SpordAckArray N c T ↦ decide (succeedsAtAck (spordAckSchedule ω) W v t)) := by
  rw [dependsLe_iff]
  intro ω₁ ω₂ hle
  have hprev := (dependsBefore_iff _ _ _).mp
    (dependsBefore_succeededBeforeAck_spordAckSchedule W t) (fun x hx ↦ hle x hx.le)
  have htx : transmittingAck (spordAckSchedule ω₁) W t =
      transmittingAck (spordAckSchedule ω₂) W t := by
    ext u
    simp only [mem_transmittingAck_iff, transmitsAck_iff, hprev, spordAckSchedule_def]
    by_cases hwt : W.wakeTime u ≤ t
    · split_ifs with hT _ hi
      · have htime : spordAckCoordTime W
            (u, ⟨(W.localRound u t - 1) / T, hi⟩,
              ⟨(W.localRound u t - 1) % T, Nat.mod_lt _ hT⟩) = t := by
          rw [spordAckCoordTime_apply]; simp only
          rw [WakeUpPattern.localRound_def, Nat.add_sub_cancel]
          have hdiv := Nat.div_add_mod (t - W.wakeTime u) T
          rw [Nat.mul_comm] at hdiv; omega
        rw [hle _ htime.le]
      all_goals rfl
    · simp [hwt]
  simp [succeedsAtAck_def, htx]

/-- `∃ u, succeedsAtAck (spordAckSchedule ω) W u t` depends only on coordinates `≤ t`. -/
theorem dependsLe_exists_succeedsAtAck_spordAckSchedule {N : ℕ} {c : ℝ} {T : ℕ}
    (W : WakeUpPattern N) (t : ℕ) :
    DependsLe (spordAckCoordTime (c := c) (T := T) W) t
      (fun ω : SpordAckArray N c T ↦
        decide (∃ u, succeedsAtAck (spordAckSchedule ω) W u t)) := by
  rw [dependsLe_iff]
  intro ω₁ ω₂ hle
  have hiff : ∀ u, succeedsAtAck (spordAckSchedule ω₁) W u t ↔
      succeedsAtAck (spordAckSchedule ω₂) W u t := fun u ↦
    decide_eq_decide.mp ((dependsLe_iff _ _ _).mp
      (dependsLe_succeedsAtAck_spordAckSchedule W u t) hle)
  simp [exists_congr hiff]

private lemma stationRoundSuccessProb_filter_zero {α : Type*} [DecidableEq α]
    (V : Finset α) (P : α → Prop) [DecidablePred P] (p : α → ℝ)
    (hp_out : ∀ w ∈ V, ¬ P w → p w = 0) (v : α) :
    stationRoundSuccessProb (V.filter P) p v = stationRoundSuccessProb V p v := by
  by_cases hv : v ∈ V
  · by_cases hPv : P v
    · have hv_f : v ∈ V.filter P := Finset.mem_filter.mpr ⟨hv, hPv⟩
      rw [stationRoundSuccessProb_of_mem p hv_f, stationRoundSuccessProb_of_mem p hv]
      congr 1
      have hsub : (V.filter P).erase v ⊆ V.erase v :=
        Finset.erase_subset_erase v (Finset.filter_subset P V)
      rw [← Finset.prod_sdiff hsub]
      have h1 : (∏ w ∈ V.erase v \ (V.filter P).erase v, (1 - p w)) = 1 := by
        refine Finset.prod_eq_one fun w hw ↦ ?_
        rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hnot_f⟩
        rcases Finset.mem_erase.mp hw_er with ⟨hne, hwV⟩
        have hnotP : ¬ P w := fun hPw ↦
          hnot_f (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hwV, hPw⟩⟩)
        simp [hp_out w hwV hnotP]
      rw [h1, one_mul]
    · rw [stationRoundSuccessProb_of_notMem p (fun hf ↦ hPv (Finset.mem_filter.mp hf).2),
        stationRoundSuccessProb_of_mem p hv, hp_out v hv hPv, zero_mul]
  · rw [stationRoundSuccessProb_of_notMem p (fun hf ↦ hv (Finset.mem_filter.mp hf).1),
      stationRoundSuccessProb_of_notMem p hv]

/-- Exact single-round conditional station success identity in the acknowledgment setting. -/
theorem avgCoords_spordAck_succeedsAtAck_eq {N : ℕ} {c : ℝ} {T : ℕ} (W : WakeUpPattern N)
    (hT : 1 ≤ T) (v : Fin N) (t : ℕ) (ω : SpordAckArray N c T) :
    avgCoords (spordAckCoordProb N c T)
      (Finset.univ.filter fun x : SpordAckCoord N c T ↦ spordAckCoordTime W x = t)
      (fun σ ↦ if succeedsAtAck (spordAckSchedule σ) W v t then 1 else 0) ω =
      stationRoundSuccessProb (activeStationsAck (spordAckSchedule ω) W t)
        (fun u ↦ spordAckLocalProb N c T (W.localRound u t)) v := by
  have hT_pos : 0 < T := hT
  let C_t := Finset.univ.filter fun x : SpordAckCoord N c T ↦ spordAckCoordTime W x = t
  let V := activeStationsAck (spordAckSchedule ω) W t
  let P_win : Fin N → Prop := fun u ↦ (W.localRound u t - 1) / T < spordAckNumPhases N c
  let V_win := V.filter P_win
  let coord : Fin N → SpordAckCoord N c T := fun u ↦
    if hi : (W.localRound u t - 1) / T < spordAckNumPhases N c then
      (u, ⟨(W.localRound u t - 1) / T, hi⟩, ⟨(W.localRound u t - 1) % T, Nat.mod_lt _ hT_pos⟩)
    else
      (u, ⟨0, spordAckNumPhases_pos N c⟩, ⟨0, hT_pos⟩)
  have hinj : Set.InjOn coord V_win := fun u₁ _ u₂ _ h ↦ by
    dsimp [coord] at h; split_ifs at h <;> exact congrArg Prod.fst h
  have hVC : ∀ u ∈ V_win, coord u ∈ C_t := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huV, hi⟩
    have hi' : (W.localRound u t - 1) / T < spordAckNumPhases N c := hi
    have hwt : W.wakeTime u ≤ t :=
      ((isActiveAck_iff _ W u t).mp ((mem_activeStationsAck_iff _ W t u).mp huV)).2.1
    have hcoord_eq : coord u = (u, ⟨(W.localRound u t - 1) / T, hi'⟩,
        ⟨(W.localRound u t - 1) % T, Nat.mod_lt _ hT_pos⟩) := by
      simp [coord, hi']
    rw [hcoord_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [spordAckCoordTime_apply]; simp only
    rw [WakeUpPattern.localRound_def, Nat.add_sub_cancel]
    have hdiv := Nat.div_add_mod (t - W.wakeTime u) T
    rw [Nat.mul_comm] at hdiv; omega
  have hp_out : ∀ w ∈ V, ¬ P_win w → spordAckLocalProb N c T (W.localRound w t) = 0 := by
    intro w _ hnot
    have hnot' : ¬ (W.localRound w t - 1) / T < spordAckNumPhases N c := hnot
    have hge : spordAckNumPhases N c * T ≤ W.localRound w t - 1 :=
      (Nat.le_div_iff_mul_le hT_pos).mp (Nat.not_lt.mp hnot')
    have hpos := WakeUpPattern.localRound_pos W w t
    exact spordAckLocalProb_of_gt_duration (by omega)
  have hact_slice : ∀ σ : SpordAckArray N c T,
      (∀ x, x ∉ C_t → σ x = ω x) → activeStationsAck (spordAckSchedule σ) W t = V := fun σ hσ ↦
    (dependsBefore_iff _ _ _).mp (dependsBefore_activeStationsAck_spordAckSchedule W t)
      fun x hx ↦ hσ x (by simp [C_t]; omega)
  have htx_win : ∀ (σ : SpordAckArray N c T), activeStationsAck (spordAckSchedule σ) W t = V →
      ∀ u, transmitsAck (spordAckSchedule σ) W u t ↔ (u ∈ V_win ∧ σ (coord u) = true) := by
    intro σ hact u
    have hmemV : isActiveAck (spordAckSchedule σ) W u t ↔ u ∈ V := by
      rw [← mem_activeStationsAck_iff, hact]
    rw [transmitsAck_def, hmemV, spordAckSchedule_def]
    have hr_u : 1 ≤ W.localRound u t := WakeUpPattern.localRound_pos W u t
    by_cases huV : u ∈ V
    · by_cases hi : (W.localRound u t - 1) / T < spordAckNumPhases N c
      · have hu_win : u ∈ V_win := Finset.mem_filter.mpr ⟨huV, hi⟩
        simp [huV, hu_win, hT_pos, hr_u, hi, coord]
      · simp [huV, show u ∉ V_win from fun hf ↦ hi (Finset.mem_filter.mp hf).2, hT_pos, hr_u, hi]
    · simp [huV, show u ∉ V_win from fun hf ↦ huV (Finset.mem_filter.mp hf).1]
  rw [← stationRoundSuccessProb_filter_zero V P_win _ hp_out v]
  by_cases hv_win : v ∈ V_win
  · have hE : ∀ σ : SpordAckArray N c T, (∀ x, x ∉ C_t → σ x = ω x) →
        (succeedsAtAck (spordAckSchedule σ) W v t ↔
          σ (coord v) = true ∧ ∀ w ∈ V_win.erase v, σ (coord w) = false) := by
      intro σ hσ
      have hact := hact_slice σ hσ
      rw [succeedsAtAck_iff, htx_win σ hact v]
      simp only [hv_win, true_and]
      refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h w hne ↦ ?_⟩
      · rcases Finset.mem_erase.mp hw with ⟨hne, hw_win⟩
        exact Bool.eq_false_iff.mpr fun htrue ↦ (htx_win σ hact w).not.mp (h w hne) ⟨hw_win, htrue⟩
      · rw [htx_win σ hact w]; rintro ⟨hw_win, htrue⟩
        rw [h w (Finset.mem_erase.mpr ⟨hne, hw_win⟩)] at htrue; exact Bool.false_ne_true htrue
    rw [avgCoords_ite_stationSuccess_eq (spordAckCoordProb N c T) hinj hVC hv_win hE,
      stationRoundSuccessProb_of_mem _ hv_win, stationRoundSuccessProb_of_mem _ hv_win]
    have hcoord_p : ∀ u ∈ V_win, spordAckCoordProb N c T (coord u) =
        spordAckLocalProb N c T (W.localRound u t) := by
      intro u hu
      have hi : (W.localRound u t - 1) / T < spordAckNumPhases N c := (Finset.mem_filter.mp hu).2
      have hr_u : 1 ≤ W.localRound u t := WakeUpPattern.localRound_pos W u t
      have hlt : W.localRound u t - 1 < spordAckNumPhases N c * T :=
        (Nat.div_lt_iff_lt_mul hT_pos).mp hi
      have hrD : W.localRound u t ≤ spordAckNumPhases N c * T := by omega
      rw [spordAckLocalProb_of_mem_window hT hr_u hrD]
      simp [coord, hi]
    rw [hcoord_p v hv_win]
    congr 1
    exact Finset.prod_congr rfl fun w hw ↦ by rw [hcoord_p w (Finset.mem_of_mem_erase hw)]
  · rw [stationRoundSuccessProb_of_notMem _ hv_win]
    have hzero : avgCoords (spordAckCoordProb N c T) C_t
        (fun σ ↦ if succeedsAtAck (spordAckSchedule σ) W v t then (1 : ℝ) else 0) ω =
        avgCoords (spordAckCoordProb N c T) C_t (fun _ ↦ 0) ω :=
      avgCoords_congr_fun _ C_t fun σ hσ ↦ by
        have hnot : ¬ succeedsAtAck (spordAckSchedule σ) W v t := fun hs ↦
          hv_win (((htx_win σ (hact_slice σ hσ) v).mp ((succeedsAtAck_iff _ W v t).mp hs).1).1)
        simp [hnot]
    rw [hzero, avgCoords_const]

/-- Exact single-round conditional total success identity in the acknowledgment setting. -/
theorem avgCoords_spordAck_exists_succeedsAtAck_eq {N : ℕ} {c : ℝ} {T : ℕ} (W : WakeUpPattern N)
    (hT : 1 ≤ T) (t : ℕ) (ω : SpordAckArray N c T) :
    avgCoords (spordAckCoordProb N c T)
      (Finset.univ.filter fun x : SpordAckCoord N c T ↦ spordAckCoordTime W x = t)
      (fun σ ↦ if ∃ u, succeedsAtAck (spordAckSchedule σ) W u t then 1 else 0) ω =
      totalRoundSuccessProb (activeStationsAck (spordAckSchedule ω) W t)
        (fun u ↦ spordAckLocalProb N c T (W.localRound u t)) := by
  let C_t := Finset.univ.filter fun x : SpordAckCoord N c T ↦ spordAckCoordTime W x = t
  let V := activeStationsAck (spordAckSchedule ω) W t
  have hact_slice : ∀ σ : SpordAckArray N c T,
      (∀ x, x ∉ C_t → σ x = ω x) → activeStationsAck (spordAckSchedule σ) W t = V := fun σ hσ ↦
    (dependsBefore_iff _ _ _).mp (dependsBefore_activeStationsAck_spordAckSchedule W t)
      fun x hx ↦ hσ x (by simp [C_t]; omega)
  have hslice_sum : ∀ σ : SpordAckArray N c T, (∀ x, x ∉ C_t → σ x = ω x) →
      (if ∃ u, succeedsAtAck (spordAckSchedule σ) W u t then (1 : ℝ) else 0) =
        ∑ u ∈ V, if succeedsAtAck (spordAckSchedule σ) W u t then 1 else 0 := by
    intro σ hσ
    have hact := hact_slice σ hσ
    by_cases hex : ∃ u, succeedsAtAck (spordAckSchedule σ) W u t
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨u₀, hu₀⟩
      have hu₀V : u₀ ∈ V := by
        rw [← hact, mem_activeStationsAck_iff, isActiveAck_iff]
        rcases (transmitsAck_iff _ W u₀ t).mp ((succeedsAtAck_iff _ W u₀ t).mp hu₀).1 with ⟨ha, _⟩
        exact ha
      rw [Finset.sum_eq_single u₀]
      · simp [hu₀]
      · intro u _ hne; simp [show ¬ succeedsAtAck (spordAckSchedule σ) W u t from
          fun hu ↦ hne (succeedsAtAck_unique hu hu₀)]
      · intro hnotMem; exact False.elim (hnotMem hu₀V)
    · simp only [hex, ↓reduceIte]; symm
      exact Finset.sum_eq_zero fun u _ ↦ by
        simp [show ¬ succeedsAtAck (spordAckSchedule σ) W u t from fun hu ↦ hex ⟨u, hu⟩]
  calc avgCoords (spordAckCoordProb N c T) C_t
        (fun σ ↦ if ∃ u, succeedsAtAck (spordAckSchedule σ) W u t then 1 else 0) ω
      = avgCoords (spordAckCoordProb N c T) C_t
          (fun σ ↦ ∑ u ∈ V, if succeedsAtAck (spordAckSchedule σ) W u t then 1 else 0) ω :=
        avgCoords_congr_fun _ C_t hslice_sum
    _ = ∑ u ∈ V, avgCoords (spordAckCoordProb N c T) C_t
          (fun σ ↦ if succeedsAtAck (spordAckSchedule σ) W u t then 1 else 0) ω := by
        rw [avgCoords_def]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ (avgCoords_def _ _ _ _).symm
    _ = totalRoundSuccessProb V (fun u ↦ spordAckLocalProb N c T (W.localRound u t)) := by
        rw [totalRoundSuccessProb_def]
        exact Finset.sum_congr rfl fun u _ ↦ avgCoords_spordAck_succeedsAtAck_eq W hT u t ω

end Papers.arxiv_2209_13423
end
