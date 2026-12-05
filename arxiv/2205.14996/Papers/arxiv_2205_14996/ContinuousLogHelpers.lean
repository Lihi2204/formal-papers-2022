module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14996.Basic
public import Papers.arxiv_2205_14996.SignChanges

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Basic

/-!
# Helper Sequences, Rounding, Running-Maximum, and Bad-Event Bounds for Logarithmic Walks

This module provides reusable analytic, combinatorial, and probabilistic building blocks for
Section 4 of Bhattacharya and Volkov (`arXiv:2205.14996`):

1. **Continuous logarithmic weight sequence & threshold indices** (`logWalkSeq`,
   `logWalkSeq_nonneg`, `logWalkSeq_mono`, `logThresholdIdx`, `logWalkSeq_le_of_lt_threshold`,
   `le_logWalkSeq_of_ge_threshold`, `logWalkSeq_diff_le_on_block`): $a_i = c \ln i$ for $i \ge 2$
   and threshold levels $i_r = \lceil e^{r/c} \rceil$.
2. **Even logarithmic index subsequence** (`evenLogSeq`, `evenLogSeq_even`, `evenLogSeq_bounds`,
   `evenLogSeq_strictMono`, `evenLogSeq_ge_two`, `evenLogSeq_tendsto`, `evenLogSeq_gap_eventually`,
   `not_summable_inv_evenLogSeq_shift`): the even sequence $k_m \approx (m + 3)\ln(m + 3)$ whose
   reciprocals diverge while consecutive gaps satisfy $k_{m+1} - k_m \ge \frac{1}{3} \ln k_{m+1}$
   eventually.
3. **Nearest even integer rounding** (`evenNear`, `evenNear_even`, `abs_evenNear_sub_le`,
   `evenNear_ne_of_add_two_le`, `measurable_evenNear`): measurable rounding
   $y \mapsto 2\lfloor y/2 + 1/2\rfloor$ within distance $1$ separating reals at distance $\ge 2$.
4. **Simple random walk running-maximum & level-hitting bounds**
   (`prob_srw_running_max_ge_const`, `srwWalk_upward_targets`): uniform positive lower bound on
   $\mathbb{P}(\max_{1 \le d \le L} T_d \ge C\sqrt{L})$ via Lemma `lem:CLT`, and extraction of
   strictly increasing level-hitting times $1, 2, \dots, k$ from a running maximum $\ge k$.
5. **Bad-event Borel–Cantelli tail bound** (`logBadSeq`, `logBadSeq_nonneg`,
   `summable_logBadSeq`, `prob_compl_logGoodEvent_le`): Azuma–Hoeffding tail bound for the
   truncation event $|S(i_{k_m})| < k_{m+1}\sqrt{i_{k_{m+1}}}$ along `evenLogSeq`.

## Main declarations

- `Papers.arxiv_2205_14996.logWalkSeq`: continuous logarithmic weight sequence.
- `Papers.arxiv_2205_14996.logThresholdIdx`: exponential threshold index
  $i_r = \lceil e^{r/c} \rceil$.
- `Papers.arxiv_2205_14996.evenLogSeq`: even subsequence $k_m \approx (m + 3)\ln(m + 3)$.
- `Papers.arxiv_2205_14996.evenNear`: nearest even integer rounding map.
- `Papers.arxiv_2205_14996.prob_srw_running_max_ge_const`: uniform CLT lower bound on running
  maxima of simple symmetric random walks.
- `Papers.arxiv_2205_14996.srwWalk_upward_targets`: strictly increasing upward integer hitting
  times for a simple symmetric random walk.
- `Papers.arxiv_2205_14996.prob_compl_logGoodEvent_le`: Azuma–Hoeffding bound for the
  conditioning event complement.

## Source correspondence

- `main.tex` (`arXiv:2205.14996`, Section 4):
  - Continuous logarithmic walk weights, threshold indices $i_k$, and subsequence
    $k_m \sim m \ln m$: `logWalkSeq`, `logThresholdIdx`, `evenLogSeq`,
    `not_summable_inv_evenLogSeq_shift`.
  - Nearest even integer discretization, upward crossings, and bad-event summability: `evenNear`,
    `prob_srw_running_max_ge_const`, `srwWalk_upward_targets`, `prob_compl_logGoodEvent_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996

/-! ### Continuous Logarithmic Weight Sequence & Threshold Indices -/

section LogWalkSeq

/-- The continuous logarithmic weight sequence $a_i = c \ln i$ for $i \ge 2$ (and $0$ for
$i < 2$, corresponding to 1-based $a_k = c \ln k$ where $a_1 = c \ln 1 = 0$). -/
noncomputable def logWalkSeq (c : ℝ) (i : ℕ) : ℝ :=
  if i < 2 then 0 else c * Real.log (i : ℝ)

/-- Definitional unfolding of `logWalkSeq`. -/
theorem logWalkSeq_def (c : ℝ) (i : ℕ) :
    logWalkSeq c i = if i < 2 then 0 else c * Real.log (i : ℝ) :=
  rfl

/-- Evaluation of `logWalkSeq c i` for `2 ≤ i`. -/
theorem logWalkSeq_of_two_le (c : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    logWalkSeq c i = c * Real.log (i : ℝ) := by
  dsimp [logWalkSeq]
  split_ifs
  · omega
  · rfl

/-- Nonnegativity of `logWalkSeq c i` for `0 < c`. -/
theorem logWalkSeq_nonneg {c : ℝ} (hc : 0 < c) (i : ℕ) : 0 ≤ logWalkSeq c i := by
  dsimp [logWalkSeq]
  split_ifs with hi
  · exact le_rfl
  · have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 2 ≤ i by omega)
    exact mul_nonneg hc.le (Real.log_nonneg (by linarith))

/-- Monotonicity of `logWalkSeq c` for `0 < c`. -/
theorem logWalkSeq_mono {c : ℝ} (hc : 0 < c) : Monotone (logWalkSeq c) := by
  intro i j hij
  dsimp [logWalkSeq]
  split_ifs with hi hj hj
  · exact le_rfl
  · have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
    exact mul_nonneg hc.le (Real.log_nonneg (by linarith))
  · omega
  · have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hi_pos (Nat.cast_le.mpr hij)) hc.le

/-- Exponential threshold index $i_r = \lceil e^{r/c} \rceil$. -/
noncomputable def logThresholdIdx (c : ℝ) (r : ℕ) : ℕ :=
  Nat.ceil (Real.exp ((r : ℝ) / c))

/-- Definitional unfolding of `logThresholdIdx`. -/
theorem logThresholdIdx_def (c : ℝ) (r : ℕ) :
    logThresholdIdx c r = Nat.ceil (Real.exp ((r : ℝ) / c)) :=
  rfl

/-- Upper bound `logWalkSeq c i ≤ r` below threshold `logThresholdIdx c r`. -/
theorem logWalkSeq_le_of_lt_threshold {c : ℝ} (hc : 0 < c) (r i : ℕ)
    (hi : i < logThresholdIdx c r) :
    logWalkSeq c i ≤ (r : ℝ) := by
  dsimp [logWalkSeq]
  split_ifs with hi2
  · exact Nat.cast_nonneg r
  · have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hi_lt_exp : (i : ℝ) < Real.exp ((r : ℝ) / c) := by
      by_contra hge
      have hle_ceil : logThresholdIdx c r ≤ i := Nat.ceil_le.mpr (not_lt.mp hge)
      omega
    have hlog := Real.log_le_log hi_pos hi_lt_exp.le
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at hmul

/-- Lower bound `r ≤ logWalkSeq c i` at or above threshold `logThresholdIdx c r` (for `2 ≤ i`). -/
theorem le_logWalkSeq_of_ge_threshold {c : ℝ} (hc : 0 < c) (r i : ℕ)
    (hi2 : 2 ≤ i) (hi : logThresholdIdx c r ≤ i) :
    (r : ℝ) ≤ logWalkSeq c i := by
  rw [logWalkSeq_of_two_le c hi2]
  have hexp_le : Real.exp ((r : ℝ) / c) ≤ (i : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hi)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hc.le
  rwa [mul_div_cancel₀ _ hc.ne'] at hmul

/-- Incremental weight oscillation bound `|a_{i₂} - a_{i₁}| ≤ 1 / (8 k₁^2)` on blocks of length
`≤ k₁^2` starting at or above `b₃ ≥ 8 c k₁^4`. -/
theorem logWalkSeq_diff_le_on_block {c : ℝ} (hc : 0 < c) {k₁ b₃ i₁ i₂ : ℕ}
    (hb3_ge : 8 * c * (k₁ : ℝ) ^ 4 ≤ (b₃ : ℝ)) (hk1_pos : 0 < k₁)
    (hi1 : b₃ ≤ i₁) (hi12 : i₁ ≤ i₂) (hdiff : i₂ - i₁ ≤ k₁ ^ 2) :
    |logWalkSeq c i₂ - logWalkSeq c i₁| ≤ 1 / (8 * (k₁ : ℝ) ^ 2) := by
  have hnonneg_diff : 0 ≤ logWalkSeq c i₂ - logWalkSeq c i₁ :=
    sub_nonneg.mpr (logWalkSeq_mono hc hi12)
  rw [abs_of_nonneg hnonneg_diff]
  by_cases hi1_lt2 : i₁ < 2
  · have hb3_le1 : (b₃ : ℝ) ≤ 1 := by exact_mod_cast (show b₃ ≤ 1 by omega)
    have hk1_ge1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1_pos
    have hk1_le4 : (k₁ : ℝ) ^ 2 ≤ (k₁ : ℝ) ^ 4 := by
      nlinarith [sq_nonneg ((k₁ : ℝ) ^ 2 - 1), sq_nonneg ((k₁ : ℝ) - 1)]
    have hc_le : c * (k₁ : ℝ) ^ 2 ≤ 1 / (8 * (k₁ : ℝ) ^ 2) := by
      have h1 : 8 * c * (k₁ : ℝ) ^ 2 ≤ 1 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((k₁ : ℝ) - 1)]
    by_cases hi2_lt2 : i₂ < 2
    · simp [logWalkSeq, hi1_lt2, hi2_lt2]
    · have hi2_pos : (0 : ℝ) < (i₂ : ℝ) := by exact_mod_cast (show 0 < i₂ by omega)
      have hlog_i2 : Real.log (i₂ : ℝ) ≤ (k₁ : ℝ) ^ 2 := by
        have h1 := Real.log_le_sub_one_of_pos hi2_pos
        have hi2_le : (i₂ : ℝ) ≤ (k₁ : ℝ) ^ 2 + 1 := by
          have : i₂ ≤ k₁ ^ 2 + 1 := by omega
          exact_mod_cast this
        linarith
      have hle2 : logWalkSeq c i₂ ≤ 1 / (8 * (k₁ : ℝ) ^ 2) := by
        rw [logWalkSeq_of_two_le c (by omega)]
        nlinarith [mul_le_mul_of_nonneg_left hlog_i2 hc.le]
      linarith [logWalkSeq_nonneg hc i₁]
  · have hi1_ge2 : 2 ≤ i₁ := by omega
    have hi1_pos : (0 : ℝ) < (i₁ : ℝ) := by positivity
    have hi2_pos : (0 : ℝ) < (i₂ : ℝ) := lt_of_lt_of_le hi1_pos (Nat.cast_le.mpr hi12)
    rw [logWalkSeq_of_two_le c (le_trans hi1_ge2 hi12), logWalkSeq_of_two_le c hi1_ge2,
      ← mul_sub, ← Real.log_div hi2_pos.ne' hi1_pos.ne']
    have hb3_pos : (0 : ℝ) < (b₃ : ℝ) := by
      have hk1_ge1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1_pos
      have : (1 : ℝ) ≤ (k₁ : ℝ) ^ 4 := one_le_pow₀ hk1_ge1
      have : 0 < 8 * c := by positivity
      nlinarith
    have hdiv_le : (i₂ : ℝ) / (i₁ : ℝ) ≤ 1 + (k₁ : ℝ) ^ 2 / (b₃ : ℝ) := by
      have hi2_sub : (i₂ : ℝ) = (i₁ : ℝ) + ((i₂ - i₁ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hi12]; ring
      rw [hi2_sub, add_div, div_self hi1_pos.ne']
      have hnum : ((i₂ - i₁ : ℕ) : ℝ) ≤ (k₁ : ℝ) ^ 2 := by exact_mod_cast hdiff
      have hden : (b₃ : ℝ) ≤ (i₁ : ℝ) := Nat.cast_le.mpr hi1
      linarith [div_le_div₀ (by positivity) hnum hb3_pos hden]
    have hlog_le : Real.log ((i₂ : ℝ) / (i₁ : ℝ)) ≤ (k₁ : ℝ) ^ 2 / (b₃ : ℝ) := by
      have h1 := Real.log_le_log (div_pos hi2_pos hi1_pos) hdiv_le
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (k₁ : ℝ) ^ 2 / (b₃ : ℝ))
      linarith
    have h_prod : 8 * (k₁ : ℝ) ^ 2 * (c * (k₁ : ℝ) ^ 2) ≤ (b₃ : ℝ) := by
      have h2 : 8 * (k₁ : ℝ) ^ 2 * (c * (k₁ : ℝ) ^ 2) = 8 * c * (k₁ : ℝ) ^ 4 := by ring
      linarith
    have hfinal : c * ((k₁ : ℝ) ^ 2 / (b₃ : ℝ)) ≤ 1 / (8 * (k₁ : ℝ) ^ 2) := by
      rw [mul_div_assoc', div_le_div_iff₀ hb3_pos (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_left hlog_le hc.le]

end LogWalkSeq

/-! ### Even Logarithmic Index Subsequence -/

section EvenLogSeq

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  simpa using Real.log_le_log (Real.exp_pos 1) this

private lemma four_thirds_le_log_four : (4 / 3 : ℝ) ≤ Real.log 4 := by
  have hexp : Real.exp (4 / 3) ≤ 4 := by
    have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have he4 : Real.exp (4 / 3) ^ 3 = Real.exp 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have he4_le : Real.exp 4 ≤ 64 := by
      have : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (Real.exp 1) ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Real.exp_nonneg 1) he1 4
      norm_num at hpow
      linarith
    by_contra hgt
    have hcub : (4 : ℝ) ^ 3 < Real.exp (4 / 3) ^ 3 :=
      pow_lt_pow_left₀ (not_le.mp hgt) (by norm_num) (by norm_num)
    norm_num at hcub
    linarith
  simpa using Real.log_le_log (Real.exp_pos _) hexp

/-- Even integer subsequence $k_m \approx (m + 3) \ln(m + 3)$ used to define the threshold levels
$i_{k_m} = \lceil e^{k_m / c} \rceil$ in Section 4. -/
noncomputable def evenLogSeq (m : ℕ) : ℕ :=
  let n := Nat.floor ((m + 3 : ℝ) * Real.log (m + 3))
  if Even n then n else n - 1

/-- Definitional unfolding of `evenLogSeq`. -/
theorem evenLogSeq_def (m : ℕ) :
    evenLogSeq m =
      let n := Nat.floor ((m + 3 : ℝ) * Real.log (m + 3))
      if Even n then n else n - 1 :=
  rfl

/-- Every term of `evenLogSeq` is an even natural number. -/
theorem evenLogSeq_even (m : ℕ) : Even (evenLogSeq m) := by
  dsimp [evenLogSeq]
  set n := Nat.floor ((m + 3 : ℝ) * Real.log (m + 3))
  rcases Nat.even_or_odd n with he | ⟨k, hk⟩
  · split_ifs; exact he
  · split_ifs with he2
    · exact he2
    · exact ⟨k, by omega⟩

/-- Two-sided asymptotic bounds $(m + 3)\ln(m + 3) - 2 \le k_m \le (m + 3)\ln(m + 3)$. -/
theorem evenLogSeq_bounds (m : ℕ) :
    (m + 3 : ℝ) * Real.log (m + 3) - 2 ≤ (evenLogSeq m : ℝ) ∧
      (evenLogSeq m : ℝ) ≤ (m + 3 : ℝ) * Real.log (m + 3) := by
  have hx_ge3 : (3 : ℝ) ≤ (m + 3 : ℝ) := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (m + 3) :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) hx_ge3)
  have hx_nonneg : 0 ≤ (m + 3 : ℝ) * Real.log (m + 3) := by positivity
  let n := Nat.floor ((m + 3 : ℝ) * Real.log (m + 3))
  have hn_le : (n : ℝ) ≤ (m + 3 : ℝ) * Real.log (m + 3) := Nat.floor_le hx_nonneg
  have hn_gt : (m + 3 : ℝ) * Real.log (m + 3) - 1 < (n : ℝ) := by
    have := Nat.lt_floor_add_one ((m + 3 : ℝ) * Real.log (m + 3))
    linarith
  have hn_ge3 : 3 ≤ n := by
    have : (2 : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast this
  dsimp [evenLogSeq]
  split_ifs
  · exact ⟨by linarith, hn_le⟩
  · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ n by omega)]
      push_cast
      rfl
    rw [hcast]
    exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `evenLogSeq`. -/
theorem evenLogSeq_strictMono : StrictMono evenLogSeq := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hb1 := (evenLogSeq_bounds m).2
  have hb2 := (evenLogSeq_bounds (m + 1)).1
  simp only [Nat.cast_add, Nat.cast_one] at hb2
  have hx_ge3 : (3 : ℝ) ≤ (m + 3 : ℝ) := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  have hlog4 : (4 / 3 : ℝ) ≤ Real.log ((m : ℝ) + 1 + 3) :=
    le_trans four_thirds_le_log_four (Real.log_le_log (by norm_num) (by linarith))
  have hlog_diff : (3 / 4 : ℝ) ≤
      ((m : ℝ) + 3) * (Real.log ((m : ℝ) + 1 + 3) - Real.log (m + 3)) := by
    have hpos1 : (0 : ℝ) < (m : ℝ) + 3 := by linarith
    have hpos2 : (0 : ℝ) < (m : ℝ) + 1 + 3 := by linarith
    rw [← Real.log_div hpos2.ne' hpos1.ne', ← neg_neg (Real.log (((m : ℝ) + 1 + 3) / (m + 3))),
      ← Real.log_inv, inv_div]
    have hlog_inv := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    have hstep : 1 / ((m : ℝ) + 1 + 3) ≤ 1 - ((m : ℝ) + 3) / ((m : ℝ) + 1 + 3) := by
      rw [div_le_iff₀ hpos2]
      have : (1 - ((m : ℝ) + 3) / ((m : ℝ) + 1 + 3)) * ((m : ℝ) + 1 + 3) = 1 := by field_simp; ring
      linarith
    have hmul : ((m : ℝ) + 3) / ((m : ℝ) + 1 + 3) ≤
        ((m : ℝ) + 3) * (-Real.log (((m : ℝ) + 3) / ((m : ℝ) + 1 + 3))) := by
      calc ((m : ℝ) + 3) / ((m : ℝ) + 1 + 3)
          = ((m : ℝ) + 3) * (1 / ((m : ℝ) + 1 + 3)) := by ring
        _ ≤ ((m : ℝ) + 3) * (-Real.log (((m : ℝ) + 3) / ((m : ℝ) + 1 + 3))) :=
            mul_le_mul_of_nonneg_left (by linarith) hpos1.le
    have h34 : (3 / 4 : ℝ) ≤ ((m : ℝ) + 3) / ((m : ℝ) + 1 + 3) := by
      rw [div_le_div_iff₀ (by norm_num) hpos2]
      linarith
    linarith
  have hdiff_gt2 : (m + 3 : ℝ) * Real.log (m + 3) <
      ((m : ℝ) + 1 + 3) * Real.log ((m : ℝ) + 1 + 3) - 2 := by
    have hsplit : ((m : ℝ) + 1 + 3) * Real.log ((m : ℝ) + 1 + 3) =
        (m + 3 : ℝ) * Real.log (m + 3) +
          ((m : ℝ) + 3) * (Real.log ((m : ℝ) + 1 + 3) - Real.log (m + 3)) +
          Real.log ((m : ℝ) + 1 + 3) := by ring
    linarith
  exact_mod_cast (lt_of_le_of_lt hb1 (lt_of_lt_of_le hdiff_gt2 hb2))

/-- Lower bound `2 ≤ evenLogSeq m` for every `m`. -/
theorem evenLogSeq_ge_two (m : ℕ) : 2 ≤ evenLogSeq m := by
  have h0 : 2 ≤ evenLogSeq 0 := by
    have hb : (3 : ℝ) * Real.log 3 - 2 ≤ (evenLogSeq 0 : ℝ) := by
      simpa using (evenLogSeq_bounds 0).1
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      simpa using Real.log_lt_log (Real.exp_pos 1) this
    have hlt : (1 : ℝ) < (3 : ℝ) * Real.log 3 - 2 := by linarith
    exact_mod_cast lt_of_lt_of_le hlt hb
  exact le_trans h0 (evenLogSeq_strictMono.monotone (Nat.zero_le m))

/-- Divergence of `evenLogSeq` to `+∞`. -/
theorem evenLogSeq_tendsto : Tendsto evenLogSeq atTop atTop :=
  evenLogSeq_strictMono.tendsto_atTop

/-- Eventually, consecutive gaps satisfy
`log (evenLogSeq (m + 1)) / 3 ≤ evenLogSeq (m + 1) - evenLogSeq m`. -/
theorem evenLogSeq_gap_eventually :
    ∀ᶠ m in atTop,
      Real.log (evenLogSeq (m + 1)) / 3 ≤ (evenLogSeq (m + 1) : ℝ) - (evenLogSeq m : ℝ) := by
  filter_upwards [eventually_ge_atTop (1200 : ℕ)] with m hm
  have hm_r : (1200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx : (1203 : ℝ) ≤ (m + 3 : ℝ) := by linarith
  have hb1_hi := (evenLogSeq_bounds m).2
  have hb2_lo := (evenLogSeq_bounds (m + 1)).1
  have hb2_hi := (evenLogSeq_bounds (m + 1)).2
  simp only [Nat.cast_add, Nat.cast_one] at hb2_lo hb2_hi
  have hlog_x : (7 : ℝ) ≤ Real.log (m + 3) := by
    have hexp : Real.exp 7 ≤ (m + 3 : ℝ) := by
      have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
      have he7 : Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      have he1_pow : (Real.exp 1) ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (Real.exp_nonneg 1) he1 7
      norm_num at he1_pow
      rw [he7]
      linarith
    simpa using Real.log_le_log (Real.exp_pos 7) hexp
  have hlog_step : Real.log (m + 3) ≤
      ((m : ℝ) + 1 + 3) * Real.log ((m : ℝ) + 1 + 3) - (m + 3 : ℝ) * Real.log (m + 3) := by
    have hmono : Real.log (m + 3) ≤ Real.log ((m : ℝ) + 1 + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    nlinarith
  have hlog_k_le : Real.log (evenLogSeq (m + 1)) ≤ 1 + 2 * Real.log (m + 3) := by
    have hk_pos : (0 : ℝ) < evenLogSeq (m + 1) := by
      have := evenLogSeq_ge_two (m + 1); positivity
    have hk_le_sq : (evenLogSeq (m + 1) : ℝ) ≤ 2 * (m + 3 : ℝ) ^ 2 := by
      have hlog_lt : Real.log ((m : ℝ) + 1 + 3) ≤ (m : ℝ) + 1 + 3 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      nlinarith
    have h1 := Real.log_le_log hk_pos hk_le_sq
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast at h1
    linarith
  have hdiff : (m + 3 : ℝ) * Real.log (m + 3) + Real.log (m + 3) ≤
      ((m : ℝ) + 1 + 3) * Real.log ((m : ℝ) + 1 + 3) := by linarith
  generalize hk_m : (evenLogSeq m : ℝ) = km at hb1_hi ⊢
  generalize hk_m1 : (evenLogSeq (m + 1) : ℝ) = km1 at hb2_lo hlog_k_le ⊢
  linarith

/-- Divergence of the shifted reciprocal series $\sum_{j=0}^\infty 1 / k_{m_0 + 1 + j}$. -/
theorem not_summable_inv_evenLogSeq_shift (m₀ : ℕ) :
    ¬ Summable fun j : ℕ ↦ 1 / (evenLogSeq (m₀ + 1 + j) : ℝ) := by
  suffices h : ¬ Summable fun m : ℕ ↦ 1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)) by
    intro hsum
    apply h
    have h_eq1 : (fun j : ℕ ↦ 1 / (evenLogSeq (j + m₀ + 1) : ℝ)) =
        (fun j : ℕ ↦ 1 / (evenLogSeq (m₀ + 1 + j) : ℝ)) := by
      funext j
      rw [show j + m₀ + 1 = m₀ + 1 + j by omega]
    have hsum' : Summable fun j : ℕ ↦ 1 / (evenLogSeq (j + m₀ + 1) : ℝ) := by
      rwa [h_eq1]
    have hshift : Summable fun m : ℕ ↦ 1 / (evenLogSeq (m + 1) : ℝ) :=
      (summable_nat_add_iff m₀).mp hsum'
    refine Summable.of_nonneg_of_le (fun m ↦ one_div_nonneg.mpr (by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hlog : (0 : ℝ) ≤ Real.log ((m : ℝ) + 4) := Real.log_nonneg (by linarith)
      positivity)) (fun m ↦ ?_) hshift
    have hb := (evenLogSeq_bounds (m + 1)).2
    simp only [Nat.cast_add, Nat.cast_one] at hb
    have h4 : (m : ℝ) + 1 + 3 = (m : ℝ) + 4 := by ring
    rw [h4] at hb
    have hpos : (0 : ℝ) < (evenLogSeq (m + 1) : ℝ) := by
      have := evenLogSeq_ge_two (m + 1); positivity
    exact one_div_le_one_div_of_le hpos hb
  intro hsum
  have hnot_harm : ¬ Summable fun n : ℕ ↦ (1 / 8 : ℝ) * (1 / ((n + 3 : ℕ) : ℝ)) := by
    intro hharm
    have h1 : Summable fun n : ℕ ↦ (((n + 3 : ℕ) : ℝ))⁻¹ := by
      simpa [one_div] using hharm.mul_left 8
    have h2 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (1 : ℝ) := by
      simpa using (summable_nat_add_iff 3).mp h1
    have hlt := Real.summable_one_div_nat_rpow.mp h2
    linarith
  apply hnot_harm
  have hf_nonneg : ∀ m : ℕ, 0 ≤ 1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)) := fun m ↦
    one_div_nonneg.mpr (by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hlog : (0 : ℝ) ≤ Real.log ((m : ℝ) + 4) := Real.log_nonneg (by linarith)
      positivity)
  have hblock : ∀ n : ℕ, (1 / 8 : ℝ) * (1 / ((n + 3 : ℕ) : ℝ)) ≤
      ∑ m ∈ Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1)),
        1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)) := by
    intro n
    have hterm : ∀ m ∈ Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1)),
        1 / (8 * ((2 : ℝ) ^ n) * ((n + 3 : ℕ) : ℝ)) ≤
          1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm_le : ((m : ℝ) + 4) ≤ (2 : ℝ) ^ (n + 3) := by
        have h1 : m + 4 ≤ (2 : ℕ) ^ (n + 3) := by
          have : (2 : ℕ) ^ n ≥ 1 := Nat.one_le_two_pow
          have : (2 : ℕ) ^ (n + 1) = 2 * (2 : ℕ) ^ n := by ring
          have : (2 : ℕ) ^ (n + 3) = 8 * (2 : ℕ) ^ n := by ring
          omega
        exact_mod_cast h1
      have hlog_le : Real.log ((m : ℝ) + 4) ≤ ((n + 3 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) + 4) hm_le
        rw [Real.log_pow] at h1
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        push_cast at h1 ⊢
        nlinarith
      have hden_pos : (0 : ℝ) < ((m : ℝ) + 4) * Real.log ((m : ℝ) + 4) := by
        have : (1 : ℝ) ≤ Real.log ((m : ℝ) + 4) := by
          have : (3 : ℝ) ≤ (m : ℝ) + 4 := by
            linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
          exact le_trans one_le_log_three (Real.log_le_log (by norm_num) this)
        positivity
      have h2n3 : (2 : ℝ) ^ (n + 3) = 8 * (2 : ℝ) ^ n := by ring
      have hn3_ge1 : (1 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
        push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
      have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      refine one_div_le_one_div_of_le hden_pos ?_
      nlinarith
    have hsum_ge := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Ico,
      show (2 : ℕ) ^ (n + 1) - (2 : ℕ) ^ n = (2 : ℕ) ^ n by
        have : (2 : ℕ) ^ (n + 1) = 2 * (2 : ℕ) ^ n := by ring
        omega,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_ge
    have hsimp : (2 : ℝ) ^ n * (1 / (8 * (2 : ℝ) ^ n * ((n + 3 : ℕ) : ℝ))) =
        (1 / 8 : ℝ) * (1 / ((n + 3 : ℕ) : ℝ)) := by
      field_simp
    linarith
  refine summable_of_sum_range_le
    (c := ∑' m : ℕ, 1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)))
    (fun n ↦ mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (one_div_nonneg.mpr (Nat.cast_nonneg (n + 3) : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ)))) fun N ↦ ?_
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint
      (fun n ↦ Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1))) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_Ico] at hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (2 : ℕ) ^ (a + 1) ≤ (2 : ℕ) ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : (2 : ℕ) ^ (b + 1) ≤ (2 : ℕ) ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hsub : (Finset.range N).biUnion (fun n ↦ Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1))) ⊆
      Finset.range ((2 : ℕ) ^ N) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨n, hn, hxn⟩ := hx
    rw [Finset.mem_range] at hn ⊢
    rw [Finset.mem_Ico] at hxn
    have : (2 : ℕ) ^ (n + 1) ≤ (2 : ℕ) ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc ∑ n ∈ Finset.range N, (1 / 8 : ℝ) * (1 / ((n + 3 : ℕ) : ℝ))
      ≤ ∑ n ∈ Finset.range N,
          ∑ m ∈ Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1)),
            1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)) :=
        Finset.sum_le_sum fun n _ ↦ hblock n
    _ = ∑ m ∈ (Finset.range N).biUnion (fun n ↦ Finset.Ico ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1))),
          1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ m ∈ Finset.range ((2 : ℕ) ^ N),
          1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hf_nonneg m
    _ ≤ ∑' m : ℕ, 1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)) :=
        hsum.sum_le_tsum _ fun m _ ↦ hf_nonneg m

/-- Super-polynomial growth $\exp(n / c) / (n^4 + 1) \to +\infty$ for every $c > 0$. -/
theorem tendsto_exp_div_pow_four_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) / c) / ((n : ℝ) ^ 4 + 1)) atTop atTop := by
  have h_lin : Tendsto (fun n : ℕ ↦
      ((1 / c / 5) ^ 5 * (n : ℝ) ^ 5) / ((n : ℝ) ^ 4 + 1)) atTop atTop := by
    have h_ge : ∀ n : ℕ, 1 ≤ n →
        ((1 / c / 5) ^ 5 / 2) * (n : ℝ) ≤
          ((1 / c / 5) ^ 5 * (n : ℝ) ^ 5) / ((n : ℝ) ^ 4 + 1) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
        exact_mod_cast Nat.one_le_pow 4 n hn
      have hrewrite : ((1 / c / 5) ^ 5 / 2) * (n : ℝ) = ((1 / c / 5) ^ 5 * (n : ℝ)) / 2 := by ring
      rw [hrewrite, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
      have h1 : (n : ℝ) * ((n : ℝ) ^ 4 + 1) ≤ (n : ℝ) ^ 5 * 2 := by nlinarith
      nlinarith [pow_pos (show 0 < 1 / c / 5 by positivity) 5, h1]
    refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ h_ge n hn) ?_
    exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_) h_lin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 / c / 5) * (n : ℝ) ≤ Real.exp ((1 / c / 5) * (n : ℝ)) := by
    linarith [Real.add_one_le_exp ((1 / c / 5) * (n : ℝ))]
  have h5 : ((1 / c / 5) * (n : ℝ)) ^ 5 ≤ Real.exp ((n : ℝ) / c) := by
    have heq : Real.exp ((n : ℝ) / c) = (Real.exp ((1 / c / 5) * (n : ℝ))) ^ 5 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq]
    exact pow_le_pow_left₀ (by positivity) h1 5
  have hmul_pow : ((1 / c / 5) * (n : ℝ)) ^ 5 = (1 / c / 5) ^ 5 * (n : ℝ) ^ 5 := by ring
  rw [hmul_pow] at h5
  exact div_le_div_of_nonneg_right h5 (by positivity)

/-- Divergence of the truncated reciprocal series `m ↦ if m ≤ m₀ then 0 else C_α / k_m` for
`0 < C_α`. -/
theorem not_summable_ite_div_evenLogSeq (m₀ : ℕ) {C_α : ℝ} (hCα_pos : 0 < C_α) :
    ¬ Summable (fun m : ℕ ↦ if m ≤ m₀ then (0 : ℝ) else C_α / (evenLogSeq m : ℝ)) := by
  intro hsum
  have hshift := (summable_nat_add_iff (m₀ + 1)).mpr hsum
  have heq : (fun n : ℕ ↦
      (if n + (m₀ + 1) ≤ m₀ then (0 : ℝ) else C_α / (evenLogSeq (n + (m₀ + 1)) : ℝ))) =
      fun n : ℕ ↦ C_α * (1 / (evenLogSeq (n + (m₀ + 1)) : ℝ)) := by
    ext n
    by_cases h : n + (m₀ + 1) ≤ m₀
    · omega
    · simp only [h, ↓reduceIte]
      exact div_eq_mul_one_div _ _
  rw [heq] at hshift
  have hmul := hshift.mul_left C_α⁻¹
  have heq2 : (fun n : ℕ ↦ C_α⁻¹ * (C_α * (1 / (evenLogSeq (n + (m₀ + 1)) : ℝ)))) =
      fun n : ℕ ↦ 1 / (evenLogSeq (m₀ + 1 + n) : ℝ) := by
    ext n
    rw [← mul_assoc, inv_mul_cancel₀ hCα_pos.ne', one_mul, Nat.add_comm n (m₀ + 1)]
  rw [heq2] at hmul
  exact not_summable_inv_evenLogSeq_shift m₀ hmul

/-- Divergence `logThresholdIdx c (evenLogSeq m) → +∞` as `m → ∞` for `0 < c`. -/
theorem tendsto_logThresholdIdx_evenLogSeq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m ↦ logThresholdIdx c (evenLogSeq m)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp evenLogSeq_tendsto
    (Nat.ceil (c * Real.log (max (B : ℝ) 1)) + 1)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hB_le : (B : ℝ) ≤ (logThresholdIdx c (evenLogSeq m) : ℝ) := by
    have hlog : c * Real.log (max (B : ℝ) 1) ≤ (evenLogSeq m : ℝ) := by
      have h1 := Nat.le_ceil (c * Real.log (max (B : ℝ) 1))
      have h2 : (Nat.ceil (c * Real.log (max (B : ℝ) 1)) : ℝ) + 1 ≤ (evenLogSeq m : ℝ) := by
        exact_mod_cast hM m hm
      linarith
    have hexp : max (B : ℝ) 1 ≤ Real.exp ((evenLogSeq m : ℝ) / c) := by
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
      exact Real.exp_le_exp.mpr ((le_div_iff₀ hc).mpr (by linarith))
    exact le_trans (le_max_left _ _) (le_trans hexp (Nat.le_ceil _))
  exact_mod_cast hB_le

end EvenLogSeq

/-! ### Nearest Even Integer Rounding -/

section EvenNear

/-- Nearest even integer rounding $y \mapsto 2 \lfloor y / 2 + 1 / 2 \rfloor$. -/
noncomputable def evenNear (y : ℝ) : ℤ :=
  2 * Int.floor (y / 2 + 1 / 2)

/-- Definitional unfolding of `evenNear`. -/
theorem evenNear_def (y : ℝ) :
    evenNear y = 2 * Int.floor (y / 2 + 1 / 2) :=
  rfl

/-- `evenNear y` is always an even integer. -/
theorem evenNear_even (y : ℝ) : Even (evenNear y) :=
  ⟨Int.floor (y / 2 + 1 / 2), by dsimp [evenNear]; ring⟩

/-- `evenNear y` lies within distance `1` of `y`. -/
theorem abs_evenNear_sub_le (y : ℝ) : |(evenNear y : ℝ) - y| ≤ 1 := by
  dsimp [evenNear]
  push_cast
  have h1 := Int.floor_le (y / 2 + 1 / 2)
  have h2 := Int.lt_floor_add_one (y / 2 + 1 / 2)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Two reals separated by at least `2` map to distinct even integers under `evenNear`. -/
theorem evenNear_ne_of_add_two_le {y₁ y₂ : ℝ} (h : y₁ + 2 ≤ y₂) :
    evenNear y₁ ≠ evenNear y₂ := by
  intro heq
  have h1 := Int.floor_le (y₁ / 2 + 1 / 2)
  have h2 := Int.lt_floor_add_one (y₂ / 2 + 1 / 2)
  have heq_r : (evenNear y₁ : ℝ) = (evenNear y₂ : ℝ) := by exact_mod_cast heq
  dsimp [evenNear] at heq_r
  push_cast at heq_r
  linarith

/-- Measurability of `evenNear : ℝ → ℤ`. -/
theorem measurable_evenNear : Measurable evenNear := by
  unfold evenNear
  exact measurable_const.mul
    (Int.measurable_floor.comp ((measurable_id.div_const 2).add_const (1 / 2)))

end EvenNear

/-! ### Measurability, Independence, and Running-Maximum Tools for Rademacher Walks -/

section WalkHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A finite weighted sum $\sum_{i \in A} f(i) X_i$ is measurable with respect to the cylinder
$\sigma$-algebra generated by $\{X_i : i \in S\}$ whenever $A \subseteq S$. -/
theorem measurable_sum_finset_iSup {X : ℕ → Ω → ℝ} (f : ℕ → ℝ) (A S : Finset ℕ)
    (hAS : A ⊆ S) :
    Measurable[⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance]
      (fun ω ↦ ∑ i ∈ A, f i * X i ω) := by
  refine Finset.measurable_sum A fun i hi ↦ ?_
  have hiS : i ∈ S := hAS hi
  have hXi : Measurable[⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance] (X i) :=
    (comap_measurable (X i)).mono
      (le_biSup (fun r ↦ MeasurableSpace.comap (X r) inferInstance) hiS) le_rfl
  exact (measurable_const_mul _).comp hXi

/-- Disjoint index sets generate independent coordinate $\sigma$-algebras for an i.i.d. Rademacher
sequence. -/
theorem indep_finset_iSup_rademacher {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRademacherSeq X P)
    {S T : Finset ℕ} (hST : Disjoint S T) :
    Indep (⨆ i ∈ S, MeasurableSpace.comap (X i) inferInstance)
      (⨆ i ∈ T, MeasurableSpace.comap (X i) inferInstance) P :=
  ProbabilityTheory.indep_iSup_of_disjoint
    (fun i ↦ (hX.1 i).comap_le) hX.2.1.iIndep (Finset.disjoint_coe.mpr hST)

/-- Uniform CLT lower bound for the running maximum of a shifted simple symmetric random walk:
for every $C > 0$, there exist $c_2 > 0$ and $N \in \mathbb{N}$ such that
$\mathbb{P}(\max_{1 \le d \le L} \sum_{j=0}^{d-1} X_{m+j} \ge C\sqrt{L}) \ge c_2$ for all $m$ and
all $L \ge N$. -/
theorem prob_srw_running_max_ge_const {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (C : ℝ) (hC : 0 < C) :
    ∃ (c₂ : ℝ) (N : ℕ), 0 < c₂ ∧ ∀ (m L : ℕ),
      N ≤ L → c₂ ≤ P.real {ω | ∃ d ∈ Finset.Icc 1 L, C * Real.sqrt L ≤ srwWalk X m d ω} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Φ_C : ℝ := ProbabilityTheory.cdf (gaussianReal 0 1) C
  have hΦ_lt1 : Φ_C < 1 := by
    dsimp [Φ_C]
    rw [cdf_eq_real]
    have hcompl : (gaussianReal 0 1).real (Set.Iic C) +
        (gaussianReal 0 1).real (Set.Ioi C) = 1 := by
      rw [← measureReal_union (μ := gaussianReal 0 1)
        (Set.disjoint_left.mpr fun _ hx hy ↦ not_le_of_gt hy hx)
        measurableSet_Ioi, Set.Iic_union_Ioi, probReal_univ]
    have hpos : 0 < (gaussianReal 0 1).real (Set.Ioi C) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      refine ⟨?_, lt_top_iff_ne_top.mpr (measure_ne_top (gaussianReal 0 1) (Set.Ioi C))⟩
      rw [gaussianReal_apply 0 (by norm_num) (Set.Ioi C),
        lintegral_pos_iff_support (measurable_gaussianPDF 0 1),
        support_gaussianPDF (by norm_num), Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    linarith
  let c₂ : ℝ := (2 - 2 * Φ_C) / 2
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; linarith
  have hclt := tendsto_prob_max_srw_ge isRademacherSeq_eval (L := fun n ↦ n) tendsto_id
    (y := fun n ↦ C * Real.sqrt n)
    (tendsto_const_nhds.pos_mul_atTop hC
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    hC (by
      have h_ev : ∀ᶠ n : ℕ in atTop, C * Real.sqrt n / Real.sqrt n = C := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        field_simp
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm))
  have h_ev := (tendsto_order.mp hclt).1 c₂ (by dsimp [c₂]; linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_ev
  refine ⟨c₂, max N₀ 1, hc₂_pos, fun m L hL ↦ ?_⟩
  have hshift : IsRademacherSeq (fun j ω ↦ X (m + j) ω) P :=
    hX.comp_injective fun _ _ h ↦ by omega
  let E₀ : Set (RademacherSeq ℕ) :=
    {ξ | ∃ d ∈ Finset.Icc 1 L, C * Real.sqrt L ≤ aWalk (fun _ ↦ 1) (fun j η ↦ η j) d ξ}
  have hE₀_meas : MeasurableSet E₀ := by
    have heq : E₀ = ⋃ d ∈ Finset.Icc 1 L,
        {ξ | C * Real.sqrt L ≤ aWalk (fun _ ↦ 1) (fun j η ↦ η j) d ξ} := by
      ext ξ; simp [E₀]
    rw [heq]
    exact MeasurableSet.biUnion (Finset.Icc 1 L).countable_toSet fun d _ ↦
      measurableSet_le measurable_const (measurable_aWalk _ (fun j ↦ measurable_pi_apply j) d)
  have hpre : {ω | ∃ d ∈ Finset.Icc 1 L, C * Real.sqrt L ≤ srwWalk X m d ω} =
      (fun ω (j : ℕ) ↦ X (m + j) ω) ⁻¹' E₀ := by
    ext ω; simp [E₀, srwWalk_def, aWalk_def]
  rw [hpre]
  exact (hN₀ L (le_trans (le_max_left _ _) hL)).le.trans_eq
    (hshift.hasLaw_rademacherSeq.measureReal_eq hE₀_meas).symm

private lemma srwWalk_eq_intCast {X : ℕ → Ω → ℝ} {m M t : ℕ} {ω : Ω}
    (hpm : ∀ j < M, X (m + j) ω = 1 ∨ X (m + j) ω = -1) (ht : t ≤ M) :
    ∃ z : ℤ, srwWalk X m t ω = (z : ℝ) := by
  induction t with
  | zero => exact ⟨0, by simp [srwWalk_def]⟩
  | succ t iht =>
      obtain ⟨z, hz⟩ := iht (by omega)
      have hst : srwWalk X m (t + 1) ω = srwWalk X m t ω + X (m + t) ω := by
        simp [srwWalk_def, Finset.sum_range_succ]
      rcases hpm t (by omega) with h1 | hm1
      · exact ⟨z + 1, by rw [hst, hz, h1]; push_cast; ring⟩
      · exact ⟨z - 1, by rw [hst, hz, hm1]; push_cast; ring⟩

private lemma srwWalk_exists_hit_before {X : ℕ → Ω → ℝ} {m M : ℕ} {ω : Ω}
    (hpm : ∀ j < M, X (m + j) ω = 1 ∨ X (m + j) ω = -1)
    {d : ℕ} (hdM : d ≤ M) {h : ℕ} (hh1 : 1 ≤ h) (hd_ge : (h : ℝ) ≤ srwWalk X m d ω) :
    ∃ g ≤ d, 1 ≤ g ∧ srwWalk X m g ω = (h : ℝ) := by
  induction d with
  | zero =>
      simp only [srwWalk_def, Finset.range_zero, Finset.sum_empty] at hd_ge
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      linarith
  | succ d ih =>
      have hstep : srwWalk X m (d + 1) ω = srwWalk X m d ω + X (m + d) ω := by
        simp [srwWalk_def, Finset.sum_range_succ]
      rcases le_or_gt (h : ℝ) (srwWalk X m d ω) with hprev | hlt
      · obtain ⟨g, hgd, hg1, hgeq⟩ := ih (by omega) hprev
        exact ⟨g, by omega, hg1, hgeq⟩
      · refine ⟨d + 1, le_rfl, by omega, ?_⟩
        obtain ⟨z, hz⟩ := srwWalk_eq_intCast hpm (by omega : d ≤ M)
        rcases hpm d (by omega) with h1 | hm1
        · rw [hstep, hz, h1] at hd_ge ⊢
          rw [hz] at hlt
          have hz_lt : z < (h : ℤ) := by exact_mod_cast hlt
          have hz_ge : (h : ℤ) ≤ z + 1 := by exact_mod_cast hd_ge
          have heq : z + 1 = (h : ℤ) := by omega
          exact_mod_cast heq
        · rw [hstep, hm1] at hd_ge
          linarith

/-- Discrete intermediate-value lemma for a `±1` simple random walk: if the running maximum over
`1 ≤ d ≤ M` reaches at least `k`, then there exist strictly increasing times
`1 ≤ g 0 < ... < g (k - 1) ≤ M` at which the walk equals `1, 2, ..., k`. -/
theorem srwWalk_upward_targets {X : ℕ → Ω → ℝ} {m M k : ℕ} {ω : Ω}
    (hpm : ∀ j < M, X (m + j) ω = 1 ∨ X (m + j) ω = -1)
    (hmax : ∃ d ∈ Finset.Icc 1 M, (k : ℝ) ≤ srwWalk X m d ω) :
    ∃ (g : ℕ → ℕ),
      (∀ ℓ < k, 1 ≤ g ℓ ∧ g ℓ ≤ M) ∧
      (∀ ℓ₁ < k, ∀ ℓ₂ < k, ℓ₁ < ℓ₂ → g ℓ₁ < g ℓ₂) ∧
      (∀ ℓ < k, srwWalk X m (g ℓ) ω = ((ℓ + 1 : ℕ) : ℝ)) := by
  classical
  have h_each : ∀ ℓ < k, ∃ g ≤ M, 1 ≤ g ∧ srwWalk X m g ω = ((ℓ + 1 : ℕ) : ℝ) := by
    intro ℓ hℓ
    obtain ⟨d, hdIcc, hd_ge⟩ := hmax
    obtain ⟨_, hdM⟩ := Finset.mem_Icc.mp hdIcc
    have hr_le : ((ℓ + 1 : ℕ) : ℝ) ≤ srwWalk X m d ω := by
      have : ((ℓ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show ℓ + 1 ≤ k by omega)
      linarith
    obtain ⟨g, hgd, hg1, hgeq⟩ := srwWalk_exists_hit_before hpm hdM (by omega) hr_le
    exact ⟨g, le_trans hgd hdM, hg1, hgeq⟩
  let g : ℕ → ℕ := fun ℓ ↦ if hℓ : ℓ < k then Nat.find (h_each ℓ hℓ) else 0
  have hg_eq_find : ∀ ℓ (hℓ : ℓ < k), g ℓ = Nat.find (h_each ℓ hℓ) := by
    intro ℓ hℓ; dsimp [g]; split_ifs; rfl
  have hg_spec : ∀ ℓ (hℓ : ℓ < k), g ℓ ≤ M ∧ 1 ≤ g ℓ ∧ srwWalk X m (g ℓ) ω = ((ℓ + 1 : ℕ) : ℝ) := by
    intro ℓ hℓ
    rw [hg_eq_find ℓ hℓ]
    exact Nat.find_spec (h_each ℓ hℓ)
  refine ⟨g, fun ℓ hℓ ↦ ⟨(hg_spec ℓ hℓ).2.1, (hg_spec ℓ hℓ).1⟩, ?_, fun ℓ hℓ ↦ (hg_spec ℓ hℓ).2.2⟩
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hlt
  by_contra hge
  have hle : g ℓ₂ ≤ g ℓ₁ := Nat.not_lt.mp hge
  rcases eq_or_lt_of_le hle with heq | hlt2
  · have h1 := (hg_spec ℓ₁ hℓ₁).2.2
    have h2 := (hg_spec ℓ₂ hℓ₂).2.2
    rw [heq] at h2
    have : ((ℓ₁ + 1 : ℕ) : ℝ) = ((ℓ₂ + 1 : ℕ) : ℝ) := h1.symm.trans h2
    have : ℓ₁ + 1 = ℓ₂ + 1 := by exact_mod_cast this
    omega
  · have hle_top : ((ℓ₁ + 1 : ℕ) : ℝ) ≤ srwWalk X m (g ℓ₂) ω := by
      rw [(hg_spec ℓ₂ hℓ₂).2.2]
      exact_mod_cast (show ℓ₁ + 1 ≤ ℓ₂ + 1 by omega)
    obtain ⟨g', hg'le, hg'1, hg'eq⟩ :=
      srwWalk_exists_hit_before hpm (hg_spec ℓ₂ hℓ₂).1 (by omega) hle_top
    have hg'_lt : g' < Nat.find (h_each ℓ₁ hℓ₁) := by
      have := hg_eq_find ℓ₁ hℓ₁
      omega
    exact Nat.find_min (h_each ℓ₁ hℓ₁) hg'_lt ⟨le_trans hg'le (hg_spec ℓ₂ hℓ₂).1, hg'1, hg'eq⟩

end WalkHelpers

/-! ### Bad-Event Summability via Azuma–Hoeffding -/

section BadEventSummability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Summable majorant sequence $\varepsilon_m$ bounding $\mathbb{P}(E_m^c)$ for `m ≥ m₀`. -/
noncomputable def logBadSeq (c : ℝ) (m₀ m : ℕ) : ℝ :=
  if m < m₀ then 1
  else 2 * Real.exp
    (-Real.exp (((evenLogSeq (m + 1) : ℝ) - ((evenLogSeq m + 1 : ℕ) : ℝ)) / c) / 4)

/-- Nonnegativity of `logBadSeq c m₀ m`. -/
theorem logBadSeq_nonneg (c : ℝ) (m₀ m : ℕ) : 0 ≤ logBadSeq c m₀ m := by
  dsimp [logBadSeq]
  split_ifs
  · norm_num
  · positivity

/-- Summability of `logBadSeq c m₀` whenever consecutive `evenLogSeq` gaps satisfy the
logarithmic lower bound from `m₀` onward. -/
theorem summable_logBadSeq {c : ℝ} (hc : 0 < c) {m₀ : ℕ}
    (hgap_all : ∀ m ≥ m₀,
      Real.log (evenLogSeq (m + 1)) / 3 ≤ (evenLogSeq (m + 1) : ℝ) - (evenLogSeq m : ℝ)) :
    Summable (logBadSeq c m₀) := by
  rw [← summable_nat_add_iff m₀]
  have htail : (fun n : ℕ ↦ logBadSeq c m₀ (n + m₀)) =
      fun n : ℕ ↦
        2 * Real.exp (-Real.exp (((evenLogSeq (n + m₀ + 1) : ℝ) -
          ((evenLogSeq (n + m₀) + 1 : ℕ) : ℝ)) / c) / 4) := by
    ext n
    dsimp [logBadSeq]
    split_ifs with h
    · omega
    · rfl
  rw [htail]
  have hM_exp : 2 < ((Nat.ceil (6 * c) + 2 : ℕ) : ℝ) * (1 / (3 * c)) := by
    have hceil := Nat.le_ceil (6 * c)
    push_cast
    have h1 : 6 * c * (1 / (3 * c)) = 2 := by field_simp; norm_num
    have h2 : (6 * c + 2) * (1 / (3 * c)) = 2 + 2 / (3 * c) := by field_simp; ring
    nlinarith [show 0 < 1 / (3 * c) by positivity, show 0 < 2 / (3 * c) by positivity]
  let M : ℕ := Nat.ceil (6 * c) + 2
  let α : ℝ := Real.exp (-1 / c) / 4
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hsum_pow : Summable fun n : ℕ ↦
      (2 * (M.factorial : ℝ) / α ^ M) *
        (((n + m₀ + 2 : ℕ) : ℝ) ^ (-((M : ℝ) * (1 / (3 * c))))) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -((M : ℝ) * (1 / (3 * c))) < -1)).comp_injective
      fun _ _ h ↦ by omega).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum_pow
  have hgap := hgap_all (n + m₀) (Nat.le_add_left _ _)
  have hk1_ge : ((n + m₀ + 2 : ℕ) : ℝ) ≤ (evenLogSeq (n + m₀ + 1) : ℝ) := by
    have hb := (evenLogSeq_bounds (n + m₀ + 1)).1
    have hx_ge4 : (4 : ℝ) ≤ ((n + m₀ + 1 : ℕ) + 3 : ℝ) := by
      push_cast; linarith [show (0 : ℝ) ≤ n + m₀ from by positivity]
    have hlog_ge : (4 / 3 : ℝ) ≤ Real.log ((n + m₀ + 1 : ℕ) + 3 : ℝ) :=
      le_trans four_thirds_le_log_four (Real.log_le_log (by norm_num) hx_ge4)
    simp only [Nat.cast_add, Nat.cast_one] at hb hlog_ge ⊢
    generalize hk1 : (evenLogSeq (n + m₀ + 1) : ℝ) = k1v at hb ⊢
    have hprod : ((n : ℝ) + (m₀ : ℝ) + 4) * (4 / 3 : ℝ) ≤
        ((n : ℝ) + (m₀ : ℝ) + 1 + 3) * Real.log ((n : ℝ) + (m₀ : ℝ) + 1 + 3) := by nlinarith
    push_cast
    linarith
  have h_u_ge : α * (((n + m₀ + 2 : ℕ) : ℝ) ^ (1 / (3 * c))) ≤
      Real.exp (((evenLogSeq (n + m₀ + 1) : ℝ) -
        ((evenLogSeq (n + m₀) + 1 : ℕ) : ℝ)) / c) / 4 := by
    have hlog_ge : Real.log ((n + m₀ + 2 : ℕ) : ℝ) ≤ Real.log (evenLogSeq (n + m₀ + 1)) :=
      Real.log_le_log (by positivity) hk1_ge
    have hexp_ge : ((n + m₀ + 2 : ℕ) : ℝ) ^ (1 / (3 * c)) ≤
        Real.exp (((evenLogSeq (n + m₀ + 1) : ℝ) - (evenLogSeq (n + m₀) : ℝ)) / c) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : Real.log (evenLogSeq (n + m₀ + 1)) / (3 * c) ≤
          ((evenLogSeq (n + m₀ + 1) : ℝ) - (evenLogSeq (n + m₀) : ℝ)) / c := by
        rw [div_le_div_iff₀ (by positivity) hc]
        have hmul_eq : Real.log (evenLogSeq (n + m₀ + 1)) * c =
            (Real.log (evenLogSeq (n + m₀ + 1)) / 3) * (3 * c) := by ring
        nlinarith
      have hdiv2 : Real.log ((n + m₀ + 2 : ℕ) : ℝ) * (1 / (3 * c)) ≤
          Real.log (evenLogSeq (n + m₀ + 1)) / (3 * c) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hlog_ge (by positivity)
      linarith
    have hshift_eq : Real.exp (((evenLogSeq (n + m₀ + 1) : ℝ) -
        ((evenLogSeq (n + m₀) + 1 : ℕ) : ℝ)) / c) / 4 =
        α * Real.exp (((evenLogSeq (n + m₀ + 1) : ℝ) - (evenLogSeq (n + m₀) : ℝ)) / c) := by
      dsimp [α]
      push_cast
      rw [show ((evenLogSeq (n + m₀ + 1) : ℝ) - ((evenLogSeq (n + m₀) : ℝ) + 1)) / c =
        (-1 / c) + ((evenLogSeq (n + m₀ + 1) : ℝ) - (evenLogSeq (n + m₀) : ℝ)) / c by ring,
        Real.exp_add]
      ring
    rw [hshift_eq]
    exact mul_le_mul_of_nonneg_left hexp_ge hα_pos.le
  let u : ℝ := Real.exp (((evenLogSeq (n + m₀ + 1) : ℝ) -
    ((evenLogSeq (n + m₀) + 1 : ℕ) : ℝ)) / c) / 4
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hexp_M : Real.exp (-u) ≤ (M.factorial : ℝ) / u ^ M := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu_pos M)]
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le (M + 1)
    have hterm := Finset.single_le_sum (f := fun j ↦ u ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self M))
    have hM_le : u ^ M / (M.factorial : ℝ) ≤ Real.exp u := le_trans hterm hsum
    have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos M))).mp hM_le
    linarith
  have hpow_u : α ^ M * (((n + m₀ + 2 : ℕ) : ℝ) ^ (1 / (3 * c))) ^ M ≤ u ^ M := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h_u_ge M
  have hpow_u_pos : 0 < α ^ M * (((n + m₀ + 2 : ℕ) : ℝ) ^ (1 / (3 * c))) ^ M := by positivity
  calc 2 * Real.exp (-Real.exp (((evenLogSeq (n + m₀ + 1) : ℝ) -
          ((evenLogSeq (n + m₀) + 1 : ℕ) : ℝ)) / c) / 4)
      = 2 * Real.exp (-u) := by dsimp [u]; rw [neg_div]
    _ ≤ 2 * ((M.factorial : ℝ) / u ^ M) := by gcongr
    _ ≤ 2 * ((M.factorial : ℝ) /
          (α ^ M * (((n + m₀ + 2 : ℕ) : ℝ) ^ (1 / (3 * c))) ^ M)) := by gcongr
    _ = (2 * (M.factorial : ℝ) / α ^ M) *
          (((n + m₀ + 2 : ℕ) : ℝ) ^ (-((M : ℝ) * (1 / (3 * c))))) := by
        rw [← Real.rpow_natCast (((n + m₀ + 2 : ℕ) : ℝ) ^ (1 / (3 * c))) M,
          ← Real.rpow_mul (by positivity), mul_comm (1 / (3 * c)),
          Real.rpow_neg (by positivity)]
        field_simp

/-- Azuma–Hoeffding upper bound on the complement of the conditioning event
$E_m = \{|S(i_{k_m + 1})| < k_{m+1}\sqrt{i_{k_{m+1}}}\}$. -/
theorem prob_compl_logGoodEvent_le {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {c : ℝ} (hc : 0 < c) (m₀ m : ℕ) :
    P.real ({ω | |aWalk (logWalkSeq c) X (logThresholdIdx c (evenLogSeq m + 1)) ω| <
      (evenLogSeq (m + 1) : ℝ) * Real.sqrt (logThresholdIdx c (evenLogSeq (m + 1)))})ᶜ ≤
      logBadSeq c m₀ m := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  dsimp [logBadSeq]
  split_ifs with hm
  · simp only [Measure.real]
    exact ENNReal.toReal_mono ENNReal.one_ne_top MeasureTheory.prob_le_one
  · let a := logWalkSeq c
    let k₁ : ℕ := evenLogSeq (m + 1)
    let k' : ℕ := evenLogSeq m + 1
    let ik := logThresholdIdx c
    have hk₁_ge2 : 2 ≤ k₁ := evenLogSeq_ge_two (m + 1)
    have hk'_le_k₁ : k' ≤ k₁ := by
      have hlt : evenLogSeq m < evenLogSeq (m + 1) := evenLogSeq_strictMono (Nat.lt_succ_self m)
      dsimp [k', k₁]
      omega
    have hvar_le : ∑ i ∈ Finset.range (ik k'), (a i) ^ 2 ≤ (k₁ : ℝ) ^ 2 * (ik k' : ℝ) := by
      calc ∑ i ∈ Finset.range (ik k'), (a i) ^ 2
          ≤ ∑ _i ∈ Finset.range (ik k'), (k₁ : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hle := logWalkSeq_le_of_lt_threshold hc k' i (Finset.mem_range.mp hi)
            have hnonneg := logWalkSeq_nonneg hc i
            have hk'_r : (k' : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk'_le_k₁
            nlinarith
        _ = (ik k' : ℝ) * (k₁ : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (k₁ : ℝ) ^ 2 * (ik k' : ℝ) := by ring
    have hcompl : ({ω | |aWalk a X (ik k') ω| < (k₁ : ℝ) * Real.sqrt (ik k₁)})ᶜ =
        {ω | (k₁ : ℝ) * Real.sqrt (ik k₁) ≤ |∑ i ∈ Finset.range (ik k'), a i * X i ω|} := by
      ext ω; simp [aWalk_def]
    rw [hcompl]
    have hA_pos : 0 < (k₁ : ℝ) * Real.sqrt (ik k₁) := by
      have : 1 ≤ ik k₁ := Nat.ceil_pos.mpr (Real.exp_pos _)
      positivity
    have hah := azuma_hoeffding_rademacher hX (Finset.range (ik k')) a hA_pos
    rw [neg_div] at hah
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.range (ik k')) ↦
        sq_nonneg (a i)) with hsum0 | hden_pos
    · have hall0 : ∀ i ∈ Finset.range (ik k'), a i = 0 := by
        intro i hi
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp hsum0.symm i hi
        exact sq_eq_zero_iff.mp this
      have hset0 : {ω | (k₁ : ℝ) * Real.sqrt (ik k₁) ≤
          |∑ i ∈ Finset.range (ik k'), a i * X i ω|} = ∅ := by
        ext ω
        have h0 : ∑ i ∈ Finset.range (ik k'), a i * X i ω = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [hall0 i hi]
        simp only [Set.mem_ofPred_eq, h0, abs_zero, Set.mem_empty_iff_false, iff_false, not_le]
        exact hA_pos
      rw [hset0, measureReal_empty]
      positivity
    · have hik'_pos : (0 : ℝ) < (ik k' : ℝ) := by
        have : 1 ≤ ik k' := Nat.ceil_pos.mpr (Real.exp_pos _)
        positivity
      have hratio_ik : Real.exp (((k₁ : ℝ) - (k' : ℝ)) / c) / 2 ≤ (ik k₁ : ℝ) / (ik k' : ℝ) := by
        have h1 : Real.exp ((k₁ : ℝ) / c) ≤ (ik k₁ : ℝ) := Nat.le_ceil _
        have h2 : (ik k' : ℝ) ≤ 2 * Real.exp ((k' : ℝ) / c) := by
          have hc1 : (ik k' : ℝ) ≤ Real.exp ((k' : ℝ) / c) + 1 :=
            (Nat.ceil_lt_add_one (Real.exp_nonneg ((k' : ℝ) / c))).le
          have he1 : 1 ≤ Real.exp ((k' : ℝ) / c) := Real.one_le_exp (by positivity)
          linarith
        have hdiv : Real.exp ((k₁ : ℝ) / c) / (2 * Real.exp ((k' : ℝ) / c)) ≤
            (ik k₁ : ℝ) / (ik k' : ℝ) :=
          div_le_div₀ (by positivity) h1 hik'_pos h2
        have heq : Real.exp ((k₁ : ℝ) / c) / (2 * Real.exp ((k' : ℝ) / c)) =
            Real.exp (((k₁ : ℝ) - (k' : ℝ)) / c) / 2 := by
          rw [sub_div, Real.exp_sub]; ring
        linarith
      have hexp_le : -(((k₁ : ℝ) * Real.sqrt (ik k₁)) ^ 2 /
          (2 * ∑ i ∈ Finset.range (ik k'), (a i) ^ 2)) ≤
          -Real.exp (((k₁ : ℝ) - (k' : ℝ)) / c) / 4 := by
        have hnum_eq : ((k₁ : ℝ) * Real.sqrt (ik k₁)) ^ 2 = (k₁ : ℝ) ^ 2 * (ik k₁ : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [hnum_eq]
        have hdiv1 : (k₁ : ℝ) ^ 2 * (ik k₁ : ℝ) / (2 * ((k₁ : ℝ) ^ 2 * (ik k' : ℝ))) ≤
            (k₁ : ℝ) ^ 2 * (ik k₁ : ℝ) / (2 * ∑ i ∈ Finset.range (ik k'), (a i) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
        have hdiv2 : (k₁ : ℝ) ^ 2 * (ik k₁ : ℝ) / (2 * ((k₁ : ℝ) ^ 2 * (ik k' : ℝ))) =
            ((ik k₁ : ℝ) / (ik k' : ℝ)) / 2 := by
          have hk1_sq_ne : (k₁ : ℝ) ^ 2 ≠ 0 := by positivity
          calc (k₁ : ℝ) ^ 2 * (ik k₁ : ℝ) / (2 * ((k₁ : ℝ) ^ 2 * (ik k' : ℝ)))
              = ((k₁ : ℝ) ^ 2 * (ik k₁ : ℝ)) / ((k₁ : ℝ) ^ 2 * (2 * (ik k' : ℝ))) := by ring
            _ = (ik k₁ : ℝ) / (2 * (ik k' : ℝ)) :=
                mul_div_mul_left _ _ hk1_sq_ne
            _ = ((ik k₁ : ℝ) / (ik k' : ℝ)) / 2 := by ring
        linarith
      calc P.real {ω | (k₁ : ℝ) * Real.sqrt (ik k₁) ≤
            |∑ i ∈ Finset.range (ik k'), a i * X i ω|}
          ≤ 2 * Real.exp (-(((k₁ : ℝ) * Real.sqrt (ik k₁)) ^ 2 /
              (2 * ∑ i ∈ Finset.range (ik k'), (a i) ^ 2))) := hah
        _ ≤ 2 * Real.exp (-Real.exp (((k₁ : ℝ) - (k' : ℝ)) / c) / 4) := by gcongr

end BadEventSummability

/-! ### Target-Tuple Predicates & Simple Random Walk Distributional Invariance -/

section TargetHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A strictly increasing `(k₁ - 1)`-tuple of stopping indices in `S₄` whose partial sums
starting from `b₃` remain bounded in `[-k₁^2 + 4, k₁^2 - 4]` and separated by at least `2`. -/
noncomputable def logValidTuple (c : ℝ) (k₁ : ℕ) (S₂ S₄ : Finset ℕ) (b₁ b₃ : ℕ)
    (Y : ℕ → Ω → ℝ) (τ : Fin (k₁ - 1) → S₄) (ω : Ω) : Prop :=
  StrictMono (fun ℓ ↦ (τ ℓ).1) ∧
  (∀ ℓ : Fin (k₁ - 1),
    |aWalk (logWalkSeq c) Y b₁ ω + (∑ i ∈ S₂, logWalkSeq c i * Y i ω) +
      (aWalk (logWalkSeq c) Y (τ ℓ).1 ω - aWalk (logWalkSeq c) Y b₃ ω)| ≤ (k₁ : ℝ) ^ 2 - 4) ∧
  (∀ ℓ₁ ℓ₂ : Fin (k₁ - 1), ℓ₁ < ℓ₂ →
    2 ≤ |(aWalk (logWalkSeq c) Y b₁ ω + (∑ i ∈ S₂, logWalkSeq c i * Y i ω) +
          (aWalk (logWalkSeq c) Y (τ ℓ₂).1 ω - aWalk (logWalkSeq c) Y b₃ ω)) -
        (aWalk (logWalkSeq c) Y b₁ ω + (∑ i ∈ S₂, logWalkSeq c i * Y i ω) +
          (aWalk (logWalkSeq c) Y (τ ℓ₁).1 ω - aWalk (logWalkSeq c) Y b₃ ω))|)

/-- The event that there exists a valid `(k₁ - 1)`-tuple of separated target levels in `S₄`. -/
noncomputable def logGoodTargets (c : ℝ) (k₁ : ℕ) (S₂ S₄ : Finset ℕ) (b₁ b₃ : ℕ)
    (Y : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ τ : Fin (k₁ - 1) → S₄, logValidTuple c k₁ S₂ S₄ b₁ b₃ Y τ ω}

/-- Definitional unfolding of `logGoodTargets`. -/
theorem logGoodTargets_def (c : ℝ) (k₁ : ℕ) (S₂ S₄ : Finset ℕ) (b₁ b₃ : ℕ)
    (Y : ℕ → Ω → ℝ) :
    logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y =
      {ω | ∃ τ : Fin (k₁ - 1) → S₄, logValidTuple c k₁ S₂ S₄ b₁ b₃ Y τ ω} :=
  rfl

/-- Measurability of `{ω | logValidTuple c k₁ S₂ S₄ b₁ b₃ Y τ ω}` with respect to `S₁ ∪ S₂ ∪ S₄`. -/
theorem measurableSet_logValidTuple (c : ℝ) (k₁ : ℕ) {S₁ S₂ S₄ : Finset ℕ} {b₁ b₃ L_a : ℕ}
    (hS₁ : S₁ = Finset.range b₁) (hS₄ : S₄ = Finset.Ico b₃ (b₃ + L_a + k₁ ^ 2 + 1))
    (Y : ℕ → Ω → ℝ) (τ : Fin (k₁ - 1) → S₄) :
    MeasurableSet[⨆ i ∈ S₁ ∪ S₂ ∪ S₄, MeasurableSpace.comap (Y i) inferInstance]
      {ω | logValidTuple c k₁ S₂ S₄ b₁ b₃ Y τ ω} := by
  let a := logWalkSeq c
  let K_tgt := k₁ - 1
  let S₁Y : Ω → ℝ := aWalk a Y b₁
  let S₂Y : Ω → ℝ := fun ω ↦ ∑ i ∈ S₂, a i * Y i ω
  have hS1 : Measurable[⨆ i ∈ S₁ ∪ S₂ ∪ S₄, MeasurableSpace.comap (Y i) inferInstance] S₁Y := by
    dsimp [S₁Y, aWalk_def]
    refine measurable_sum_finset_iSup a (Finset.range b₁) (S₁ ∪ S₂ ∪ S₄) ?_
    rw [← hS₁]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hS2 : Measurable[⨆ i ∈ S₁ ∪ S₂ ∪ S₄, MeasurableSpace.comap (Y i) inferInstance] S₂Y :=
    measurable_sum_finset_iSup a S₂ (S₁ ∪ S₂ ∪ S₄)
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have h_inc : ∀ u ∈ S₄,
      Measurable[⨆ i ∈ S₁ ∪ S₂ ∪ S₄, MeasurableSpace.comap (Y i) inferInstance]
        (fun ω ↦ aWalk a Y u ω - aWalk a Y b₃ ω) := by
    intro u hu
    rw [hS₄] at hu
    have hu_bounds := Finset.mem_Ico.mp hu
    have heq_fn : (fun ω ↦ aWalk a Y u ω - aWalk a Y b₃ ω) =
        fun ω ↦ ∑ i ∈ Finset.Ico b₃ u, a i * Y i ω := by
      ext ω; dsimp [aWalk_def]
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ a i * Y i ω) hu_bounds.1]; ring
    rw [heq_fn]
    refine measurable_sum_finset_iSup a (Finset.Ico b₃ u) (S₁ ∪ S₂ ∪ S₄) ?_
    intro i hi; rw [Finset.mem_Ico] at hi
    rw [hS₄]; exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hi.1, by omega⟩)
  have heq : {ω | logValidTuple c k₁ S₂ S₄ b₁ b₃ Y τ ω} =
      {ω | StrictMono (fun ℓ ↦ (τ ℓ).1)} ∩
      (⋂ ℓ : Fin K_tgt, {ω | |S₁Y ω + S₂Y ω + (aWalk a Y (τ ℓ).1 ω - aWalk a Y b₃ ω)| ≤
        (k₁ : ℝ) ^ 2 - 4}) ∩
      (⋂ (ℓ₁ : Fin K_tgt) (ℓ₂ : Fin K_tgt) (_ : ℓ₁ < ℓ₂),
        {ω | 2 ≤ |(S₁Y ω + S₂Y ω + (aWalk a Y (τ ℓ₂).1 ω - aWalk a Y b₃ ω)) -
          (S₁Y ω + S₂Y ω + (aWalk a Y (τ ℓ₁).1 ω - aWalk a Y b₃ ω))|}) := by
    ext ω; simp [logValidTuple, S₁Y, S₂Y, a, K_tgt, and_assoc]
  rw [heq]
  let m124 : MeasurableSpace Ω :=
    ⨆ i ∈ S₁ ∪ S₂ ∪ S₄, MeasurableSpace.comap (Y i) inferInstance
  have hconst_meas : MeasurableSet[m124] {ω | StrictMono (fun ℓ ↦ (τ ℓ).1)} := by
    by_cases h : StrictMono (fun ℓ ↦ (τ ℓ).1)
    · have hset : {ω : Ω | StrictMono (fun ℓ ↦ (τ ℓ).1)} = Set.univ := by ext; simp [h]
      rw [hset]; exact @MeasurableSet.univ Ω m124
    · have hset : {ω : Ω | StrictMono (fun ℓ ↦ (τ ℓ).1)} = ∅ := by ext; simp [h]
      rw [hset]; exact @MeasurableSet.empty Ω m124
  refine (hconst_meas.inter (MeasurableSet.iInter (m := m124) fun ℓ ↦ ?_)).inter
    (MeasurableSet.iInter (m := m124) fun ℓ₁ ↦
      MeasurableSet.iInter (m := m124) fun ℓ₂ ↦
        MeasurableSet.iInter (m := m124) fun _ ↦ ?_)
  · exact (((hS1.add hS2).add (h_inc (τ ℓ).1 (τ ℓ).2)).norm) measurableSet_Iic
  · exact (((hS1.add hS2).add (h_inc (τ ℓ₂).1 (τ ℓ₂).2)).sub
      ((hS1.add hS2).add (h_inc (τ ℓ₁).1 (τ ℓ₁).2))).norm measurableSet_Ici

/-- Measurability of `logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y` with respect to `S₁ ∪ S₂ ∪ S₄`. -/
theorem measurableSet_logGoodTargets (c : ℝ) (k₁ : ℕ) {S₁ S₂ S₄ : Finset ℕ} {b₁ b₃ L_a : ℕ}
    (hS₁ : S₁ = Finset.range b₁) (hS₄ : S₄ = Finset.Ico b₃ (b₃ + L_a + k₁ ^ 2 + 1))
    (Y : ℕ → Ω → ℝ) :
    MeasurableSet[⨆ i ∈ S₁ ∪ S₂ ∪ S₄, MeasurableSpace.comap (Y i) inferInstance]
      (logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y) := by
  let m124 : MeasurableSpace Ω :=
    ⨆ i ∈ S₁ ∪ S₂ ∪ S₄, MeasurableSpace.comap (Y i) inferInstance
  have heq : logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y =
      ⋃ τ : Fin (k₁ - 1) → S₄, {ω | logValidTuple c k₁ S₂ S₄ b₁ b₃ Y τ ω} := by
    ext ω; simp [logGoodTargets]
  rw [heq]
  exact MeasurableSet.iUnion (m := m124) fun τ ↦ measurableSet_logValidTuple c k₁ hS₁ hS₄ Y τ

/-- Sign-reversal symmetry of `logGoodTargets`. -/
theorem logGoodTargets_neg (c : ℝ) (k₁ : ℕ) (S₂ S₄ : Finset ℕ) (b₁ b₃ : ℕ)
    (X : ℕ → Ω → ℝ) :
    logGoodTargets c k₁ S₂ S₄ b₁ b₃ (fun i ω ↦ -X i ω) = logGoodTargets c k₁ S₂ S₄ b₁ b₃ X := by
  have h_imp : ∀ Y : ℕ → Ω → ℝ,
      logGoodTargets c k₁ S₂ S₄ b₁ b₃ (fun i ω ↦ -Y i ω) ⊆
        logGoodTargets c k₁ S₂ S₄ b₁ b₃ Y := by
    intro Y ω hω
    simp only [logGoodTargets, logValidTuple, Set.mem_ofPred_eq, aWalk_def, mul_neg,
      Finset.sum_neg_distrib] at hω ⊢
    obtain ⟨τ, hτ_mono, hτ_bnd, hτ_sep⟩ := hω
    refine ⟨τ, hτ_mono, fun ℓ ↦ ?_, fun ℓ₁ ℓ₂ hlt ↦ ?_⟩
    · have h1 := hτ_bnd ℓ
      have habs_eq : |-∑ i ∈ Finset.range b₁, logWalkSeq c i * Y i ω +
          -∑ i ∈ S₂, logWalkSeq c i * Y i ω +
          (-∑ i ∈ Finset.range (τ ℓ).1, logWalkSeq c i * Y i ω -
            -∑ i ∈ Finset.range b₃, logWalkSeq c i * Y i ω)| =
          |∑ i ∈ Finset.range b₁, logWalkSeq c i * Y i ω +
          ∑ i ∈ S₂, logWalkSeq c i * Y i ω +
          (∑ i ∈ Finset.range (τ ℓ).1, logWalkSeq c i * Y i ω -
            ∑ i ∈ Finset.range b₃, logWalkSeq c i * Y i ω)| := by
        rw [← abs_neg]; congr 1; ring
      rwa [habs_eq] at h1
    · have h1 := hτ_sep ℓ₁ ℓ₂ hlt
      have habs_eq : |(-∑ i ∈ Finset.range b₁, logWalkSeq c i * Y i ω +
          -∑ i ∈ S₂, logWalkSeq c i * Y i ω +
          (-∑ i ∈ Finset.range (τ ℓ₂).1, logWalkSeq c i * Y i ω -
            -∑ i ∈ Finset.range b₃, logWalkSeq c i * Y i ω)) -
          (-∑ i ∈ Finset.range b₁, logWalkSeq c i * Y i ω +
          -∑ i ∈ S₂, logWalkSeq c i * Y i ω +
          (-∑ i ∈ Finset.range (τ ℓ₁).1, logWalkSeq c i * Y i ω -
            -∑ i ∈ Finset.range b₃, logWalkSeq c i * Y i ω))| =
          |(∑ i ∈ Finset.range b₁, logWalkSeq c i * Y i ω +
          ∑ i ∈ S₂, logWalkSeq c i * Y i ω +
          (∑ i ∈ Finset.range (τ ℓ₂).1, logWalkSeq c i * Y i ω -
            ∑ i ∈ Finset.range b₃, logWalkSeq c i * Y i ω)) -
          (∑ i ∈ Finset.range b₁, logWalkSeq c i * Y i ω +
          ∑ i ∈ S₂, logWalkSeq c i * Y i ω +
          (∑ i ∈ Finset.range (τ ℓ₁).1, logWalkSeq c i * Y i ω -
            ∑ i ∈ Finset.range b₃, logWalkSeq c i * Y i ω))| := by
        rw [← abs_neg]; congr 1; ring
      rwa [habs_eq] at h1
  refine Set.Subset.antisymm (h_imp X) ?_
  simpa using h_imp (fun i ω ↦ -X i ω)

/-- Distributional invariance of simple random walk running-maximum exceedance probabilities
across two i.i.d. Rademacher sequences `X` and `Y`. -/
theorem prob_srwWalk_exists_ge_eq {P : Measure Ω} {X Y : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) (hY : IsRademacherSeq Y P) (m₁ m₂ L : ℕ) (thr : ℝ) :
    P.real {ω | ∃ d ∈ Finset.Icc 1 L, thr ≤ srwWalk Y m₁ d ω} =
      P.real {ω | ∃ d ∈ Finset.Icc 1 L, thr ≤ srwWalk X m₂ d ω} := by
  have hshiftY : IsRademacherSeq (fun j ω ↦ Y (m₁ + j) ω) P :=
    hY.comp_injective fun _ _ h ↦ by omega
  have hshiftX : IsRademacherSeq (fun j ω ↦ X (m₂ + j) ω) P :=
    hX.comp_injective fun _ _ h ↦ by omega
  let E₀ : Set (RademacherSeq ℕ) :=
    {ξ | ∃ d ∈ Finset.Icc 1 L, thr ≤ aWalk (fun _ ↦ 1) (fun j η ↦ η j) d ξ}
  have hE₀_meas : MeasurableSet E₀ := by
    have heq : E₀ = ⋃ d ∈ Finset.Icc 1 L,
        {ξ | thr ≤ aWalk (fun _ ↦ 1) (fun j η ↦ η j) d ξ} := by ext ξ; simp [E₀]
    rw [heq]
    exact MeasurableSet.biUnion (Finset.Icc 1 L).countable_toSet fun d _ ↦
      measurableSet_le measurable_const (measurable_aWalk _ (fun j ↦ measurable_pi_apply j) d)
  have hpreY : {ω | ∃ d ∈ Finset.Icc 1 L, thr ≤ srwWalk Y m₁ d ω} =
      (fun ω (j : ℕ) ↦ Y (m₁ + j) ω) ⁻¹' E₀ := by ext ω; simp [E₀, srwWalk_def, aWalk_def]
  have hpreX : {ω | ∃ d ∈ Finset.Icc 1 L, thr ≤ srwWalk X m₂ d ω} =
      (fun ω (j : ℕ) ↦ X (m₂ + j) ω) ⁻¹' E₀ := by ext ω; simp [E₀, srwWalk_def, aWalk_def]
  calc P.real {ω | ∃ d ∈ Finset.Icc 1 L, thr ≤ srwWalk Y m₁ d ω}
      = P.real ((fun ω (j : ℕ) ↦ Y (m₁ + j) ω) ⁻¹' E₀) := by rw [hpreY]
    _ = (rademacherSeqMeasure ℕ).real E₀ :=
        hshiftY.hasLaw_rademacherSeq.measureReal_eq hE₀_meas
    _ = P.real ((fun ω (j : ℕ) ↦ X (m₂ + j) ω) ⁻¹' E₀) :=
        (hshiftX.hasLaw_rademacherSeq.measureReal_eq hE₀_meas).symm
    _ = P.real {ω | ∃ d ∈ Finset.Icc 1 L, thr ≤ srwWalk X m₂ d ω} := by rw [hpreX]

end TargetHelpers

end Papers.arxiv_2205_14996
