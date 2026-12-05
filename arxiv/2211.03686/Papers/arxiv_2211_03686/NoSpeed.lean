module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Line Search for an Oblivious Moving Target", arXiv:2211.03686,
   https://arxiv.org/abs/2211.03686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2211_03686.Defs

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_03686.FullKnowledge

/-!
# The `NoSpeed` Model (Section 4)

Formalizes Section 4 (`sec:no_speed`) of
*Line Search for an Oblivious Moving Target* (`arXiv:2211.03686`), where the robot knows the
target's initial distance `d` but not its speed `v` or initial side:

- Section 4.1 (`sec:no_speed_away`):
  - Algorithm 5 (`alg:no_speed_away`, `noSpeedAwayAlg`): alternating excursion search guessing
    speeds `v_i = 1 - 2^{-f_i}` for a strictly increasing sequence `f : ℕ → ℕ` with `f 0 = 1`.
  - Lemma 9 (`lm:no_speed_upper_1`, `noSpeedAwayAlg_cr_le_five`): competitive ratio at most `5`
    for `v ≤ 1 / 2`.
  - Lemma 10 (`lm:no_speed_upper_2`, `noSpeedAwayAlg_cr_le_of_gt_half`): competitive ratio at most
    `1 + 2^(1 + ∑_{j=0}^k f_j) * 4^(k+1)` for `1 / 2 < v < 1` and first `k` with `v_k ≥ v`.
  - Theorem 11 (`thm:no_speed_away_upper`, `noSpeedAwayAlg_pow_two_cr_le`): for `f_j = 2^j`,
    competitive ratio at most `5` if `v ≤ 1 / 2` and `1 + 16 * (log_2 (1 / (1 - v)))^2 / (1 - v)^4`
    otherwise.
  - Remark 2 (line 766, `noSpeedAway_cr_ge`): `1 + 2 / (1 - v)` lower bound inherited from
    `FullKnowledge/Away`.
- Section 4.2 (`sec:no_speed_toward`):
  - Algorithm 6 (`alg:full_knowledge_toward1`, `noSpeedTowardAlg`) and Theorem 12
    (`thm:no_speed_toward_upper`, `noSpeedToward_optimal_cr`): optimal competitive ratio `3`.
-/

public section

namespace Papers.arxiv_2211_03686

open scoped ENNReal

/-! ### Section 4.1: Algorithm 5 and `NoSpeed/Away` -/

/-- Round-`i` speed guess `v_i = 1 - 2^{-f_i}` used by Algorithms 5 and 7. -/
noncomputable def speedGuess (f : ℕ → ℕ) (i : ℕ) : ℝ :=
  1 - 1 / (2 : ℝ) ^ (f i)

theorem speedGuess_nonneg (f : ℕ → ℕ) (i : ℕ) : 0 ≤ speedGuess f i := by
  simp only [speedGuess, sub_nonneg]
  exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)

theorem speedGuess_lt_one (f : ℕ → ℕ) (i : ℕ) : speedGuess f i < 1 := by
  simp only [speedGuess]
  have : (0 : ℝ) < 1 / (2 : ℝ) ^ (f i) := by positivity
  linarith

theorem one_sub_speedGuess (f : ℕ → ℕ) (i : ℕ) :
    1 - speedGuess f i = 1 / (2 : ℝ) ^ (f i) := by
  simp only [speedGuess]
  ring

theorem half_le_speedGuess {f : ℕ → ℕ} {i : ℕ} (hf : 1 ≤ f i) :
    1 / 2 ≤ speedGuess f i := by
  simp only [speedGuess]
  have h2 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (f i) := pow_le_pow_right₀ (by norm_num) hf
  have hdiv : 1 / (2 : ℝ) ^ (f i) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) (by simpa using h2)
  linarith

theorem speedGuess_strictMono {f : ℕ → ℕ} (hf : StrictMono f) :
    StrictMono (speedGuess f) := by
  intro i j hij
  simp only [speedGuess]
  have hpow : (2 : ℝ) ^ (f i) < (2 : ℝ) ^ (f j) :=
    pow_lt_pow_right₀ (by norm_num) (hf hij)
  have hdiv : 1 / (2 : ℝ) ^ (f j) < 1 / (2 : ℝ) ^ (f i) :=
    div_lt_div_of_pos_left zero_lt_one (by positivity) hpow
  linarith

/-- Cumulative excursion distance `∑_{j < i} x_j` in Algorithm 5 (`alg:no_speed_away`). -/
noncomputable def noSpeedAwaySum (d : ℝ) (f : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
    noSpeedAwaySum d f i + (2 : ℝ) ^ (f i) * (d + 2 * speedGuess f i * noSpeedAwaySum d f i)

/-- Excursion distance `x_i = 2^{f_i} * (d + 2 * v_i * ∑_{j < i} x_j)` for round `i` of
Algorithm 5 (`alg:no_speed_away`, eq. (663)). -/
noncomputable def noSpeedAwayDist (d : ℝ) (f : ℕ → ℕ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (f i) * (d + 2 * speedGuess f i * noSpeedAwaySum d f i)

theorem noSpeedAwaySum_nonneg {d : ℝ} (hd : 0 ≤ d) (f : ℕ → ℕ) (i : ℕ) :
    0 ≤ noSpeedAwaySum d f i := by
  induction i with
  | zero => simp [noSpeedAwaySum]
  | succ i ih =>
    simp only [noSpeedAwaySum]
    have hv := speedGuess_nonneg f i
    positivity

theorem noSpeedAwayDist_nonneg {d : ℝ} (hd : 0 ≤ d) (f : ℕ → ℕ) (i : ℕ) :
    0 ≤ noSpeedAwayDist d f i := by
  simp only [noSpeedAwayDist]
  have hv := speedGuess_nonneg f i
  have hs := noSpeedAwaySum_nonneg hd f i
  positivity

theorem noSpeedAwaySum_eq_sum (d : ℝ) (f : ℕ → ℕ) (i : ℕ) :
    noSpeedAwaySum d f i = ∑ j ∈ Finset.range i, noSpeedAwayDist d f j := by
  induction i with
  | zero => simp [noSpeedAwaySum]
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem noSpeedAway_startTime (d : ℝ) (f : ℕ → ℕ) (i : ℕ) :
    alternatingStartTime (noSpeedAwayDist d f) i = 2 * noSpeedAwaySum d f i := by
  rw [alternatingStartTime_eq_two_mul_sum, noSpeedAwaySum_eq_sum]

/-- Algorithm 5 (`alg:no_speed_away`): online search trajectory knowing `d ≥ 0` and using speed
schedule `f : ℕ → ℕ`. -/
noncomputable def noSpeedAwayAlg (d : ℝ) (hd : 0 ≤ d) (f : ℕ → ℕ) : RobotTrajectory :=
  alternatingTrajectory (noSpeedAwayDist d f) (noSpeedAwayDist_nonneg hd f)

/-- Whenever `v ≤ v_k` and round `k` searches side `s`, Algorithm 5 catches the target in round `k`
with ratio at most `1 + 2 * (∑_{j < k} x_j) / d`. -/
private lemma noSpeedAwayAlg_catch_of_le {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1)
    {f : ℕ → ℕ} {s : Side} {k : ℕ} (hsign : (-1 : ℝ) ^ k = s.sign) (hvle : v ≤ speedGuess f k) :
    instanceRatio (noSpeedAwayAlg d hd.le f) (awayTarget s d v) ≤
      ENNReal.ofReal (1 + 2 * noSpeedAwaySum d f k / d) := by
  have hT := noSpeedAway_startTime d f k
  have hreach : d + v * (alternatingStartTime (noSpeedAwayDist d f) k + noSpeedAwayDist d f k) ≤
      noSpeedAwayDist d f k := by
    rw [hT]
    have hnonneg : 0 ≤ 2 * noSpeedAwaySum d f k + noSpeedAwayDist d f k := by
      linarith [noSpeedAwaySum_nonneg hd.le f k, noSpeedAwayDist_nonneg hd.le f k]
    have hmono : v * (2 * noSpeedAwaySum d f k + noSpeedAwayDist d f k) ≤
        speedGuess f k * (2 * noSpeedAwaySum d f k + noSpeedAwayDist d f k) :=
      mul_le_mul_of_nonneg_right hvle hnonneg
    have hdef : noSpeedAwayDist d f k =
        (2 : ℝ) ^ (f k) * (d + 2 * speedGuess f k * noSpeedAwaySum d f k) := rfl
    have heq : d + speedGuess f k * (2 * noSpeedAwaySum d f k + noSpeedAwayDist d f k) =
        noSpeedAwayDist d f k := by
      have h1 : (1 - speedGuess f k) * noSpeedAwayDist d f k =
          d + 2 * speedGuess f k * noSpeedAwaySum d f k := by
        rw [one_sub_speedGuess, hdef]
        field_simp
      linarith
    linarith
  have hcat := alternatingTrajectory_away_catch (noSpeedAwayDist_nonneg hd.le f)
    hd hv0 hv1 hsign hreach
  simpa [noSpeedAwayAlg, hT] using hcat

/-- Lemma 9 (`lm:no_speed_upper_1`): for `NoSpeed/Away`, if `f 0 = 1`, `f` is strictly increasing,
and `0 ≤ v ≤ 1 / 2`, then Algorithm 5 has competitive ratio at most `5`. -/
theorem noSpeedAwayAlg_cr_le_five {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv_half : v ≤ 1 / 2)
    {f : ℕ → ℕ} (hf0 : f 0 = 1) (hf_mono : StrictMono f) :
    crFullKnowledgeAway (noSpeedAwayAlg d hd.le f) d v ≤ ENNReal.ofReal 5 := by
  have hv1 : v < 1 := by linarith
  rw [crFullKnowledgeAway_le_iff]
  intro s
  cases s with
  | right =>
    have hv_le0 : v ≤ speedGuess f 0 := by
      have := half_le_speedGuess (f := f) (i := 0) (by omega)
      linarith
    have hcat := noSpeedAwayAlg_catch_of_le hd hv0 hv1 (s := .right) (k := 0) (by simp) hv_le0
    refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
    simp only [noSpeedAwaySum, mul_zero, zero_div, add_zero]
    norm_num
  | left =>
    have hf1 : 1 ≤ f 1 := by
      have : f 0 < f 1 := hf_mono zero_lt_one
      omega
    have hv_le1 : v ≤ speedGuess f 1 := le_trans hv_half (half_le_speedGuess hf1)
    have hcat := noSpeedAwayAlg_catch_of_le hd hv0 hv1 (s := .left) (k := 1) (by simp) hv_le1
    refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
    have hsum1 : noSpeedAwaySum d f 1 = 2 * d := by
      simp [noSpeedAwaySum, hf0]
    rw [hsum1]
    have hval : 1 + 2 * (2 * d) / d = 5 := by field_simp; ring
    exact hval.le

/-- Inductive recurrence bound `x_i ≤ 2^(∑_{j=0}^i f_j) * 4^i * d` (eq. (707) in the proof of
Lemma 10). -/
private lemma noSpeedAwayDist_le {d : ℝ} (hd : 0 < d) {f : ℕ → ℕ}
    (hf0 : f 0 = 1) (hf_mono : StrictMono f) (i : ℕ) :
    noSpeedAwayDist d f i ≤
      (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) * (4 : ℝ) ^ i * d := by
  have hge1 : ∀ j, 1 ≤ f j := fun j ↦ by
    cases j with
    | zero => omega
    | succ m =>
      have : f 0 < f (m + 1) := hf_mono (Nat.succ_pos m)
      omega
  have hstep : ∀ n : ℕ, noSpeedAwayDist d f (n + 1) ≤
      (2 : ℝ) ^ (f (n + 1)) * 4 * noSpeedAwayDist d f n := by
    intro n
    set vn := speedGuess f n
    set vn1 := speedGuess f (n + 1)
    have hvn_ge : 1 / 2 ≤ vn := half_le_speedGuess (hge1 n)
    have hvn1_ge : 1 / 2 ≤ vn1 := half_le_speedGuess (hge1 (n + 1))
    have hvn_pos : 0 < vn := by linarith
    have hvn1_pos : 0 < vn1 := by linarith
    have hvn_lt : vn < vn1 := speedGuess_strictMono hf_mono (Nat.lt_succ_self n)
    have hvn1_lt1 : vn1 < 1 := speedGuess_lt_one f (n + 1)
    have hS_n : noSpeedAwaySum d f n =
        (noSpeedAwayDist d f n - (2 : ℝ) ^ (f n) * d) / ((2 : ℝ) ^ (f n) * 2 * vn) := by
      have hdef : noSpeedAwayDist d f n =
          (2 : ℝ) ^ (f n) * (d + 2 * vn * noSpeedAwaySum d f n) := rfl
      rw [hdef]
      have h2ne : (2 : ℝ) ^ (f n) ≠ 0 := by positivity
      field_simp
      ring
    have hS_succ : noSpeedAwaySum d f (n + 1) =
        noSpeedAwaySum d f n + noSpeedAwayDist d f n := rfl
    have hdef1 : noSpeedAwayDist d f (n + 1) =
        (2 : ℝ) ^ (f (n + 1)) * (d + 2 * vn1 * noSpeedAwaySum d f (n + 1)) := rfl
    have hx_nonneg : 0 ≤ noSpeedAwayDist d f n := noSpeedAwayDist_nonneg hd.le f n
    have hsub_nonpos : d * (1 - vn1 / vn) ≤ 0 := by
      have h1 : 1 ≤ vn1 / vn := (one_le_div hvn_pos).mpr hvn_lt.le
      nlinarith
    have hcoeff : 2 * vn1 * (1 + 1 / ((2 : ℝ) ^ (f n) * 2 * vn)) ≤ 4 := by
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (f n) := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hge1 n))
      have hden : (2 : ℝ) ≤ (2 : ℝ) ^ (f n) * 2 * vn := by nlinarith
      have hinv : 1 / ((2 : ℝ) ^ (f n) * 2 * vn) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
      nlinarith
    have hexact : noSpeedAwayDist d f (n + 1) =
        (2 : ℝ) ^ (f (n + 1)) *
          (2 * vn1 * (1 + 1 / ((2 : ℝ) ^ (f n) * 2 * vn)) * noSpeedAwayDist d f n +
            d * (1 - vn1 / vn)) := by
      rw [hdef1, hS_succ, hS_n]
      have h2n : (2 : ℝ) ^ (f n) ≠ 0 := by positivity
      field_simp
      ring
    rw [hexact]
    have h1 : 2 * vn1 * (1 + 1 / ((2 : ℝ) ^ (f n) * 2 * vn)) * noSpeedAwayDist d f n +
        d * (1 - vn1 / vn) ≤ 4 * noSpeedAwayDist d f n := by
      nlinarith [mul_le_mul_of_nonneg_right hcoeff hx_nonneg]
    have h2 : (2 : ℝ) ^ (f (n + 1)) *
        (2 * vn1 * (1 + 1 / ((2 : ℝ) ^ (f n) * 2 * vn)) * noSpeedAwayDist d f n +
          d * (1 - vn1 / vn)) ≤ (2 : ℝ) ^ (f (n + 1)) * (4 * noSpeedAwayDist d f n) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  induction i with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, noSpeedAwayDist, noSpeedAwaySum,
      mul_zero, add_zero]
    exact le_rfl
  | succ n ih =>
    calc
      noSpeedAwayDist d f (n + 1) ≤ (2 : ℝ) ^ (f (n + 1)) * 4 * noSpeedAwayDist d f n := hstep n
      _ ≤ (2 : ℝ) ^ (f (n + 1)) * 4 *
            ((2 : ℝ) ^ (∑ j ∈ Finset.range (n + 1), f j) * (4 : ℝ) ^ n * d) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 : ℝ) ^ (∑ j ∈ Finset.range (n + 2), f j) * (4 : ℝ) ^ (n + 1) * d := by
        conv_rhs => rw [Finset.sum_range_succ, pow_add, pow_succ]
        ring

/-- Existence of a round `k` with `v ≤ speedGuess f k` for any strictly increasing `f : ℕ → ℕ` and
`v < 1`. -/
theorem exists_speedGuess_ge {f : ℕ → ℕ} (hf_mono : StrictMono f) {v : ℝ} (hv1 : v < 1) :
    ∃ k : ℕ, v ≤ speedGuess f k := by
  have h1v : 0 < 1 - v := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - v))
  refine ⟨k, ?_⟩
  have hfk : k ≤ f k := hf_mono.id_le k
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ (f k) := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ 2 ^ (f k) := Nat.pow_le_pow_right (by norm_num) hfk
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hpow : 1 / (1 - v) < (2 : ℝ) ^ (f k) := lt_trans hk hk_lt_pow
  have hinv : 1 / (2 : ℝ) ^ (f k) < 1 - v := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ h1v).mp hpow
    linarith
  simp only [speedGuess]
  linarith

/-- General form of Lemma 10 (`lm:no_speed_upper_2`): for any `k` with `v ≤ speedGuess f k`,
Algorithm 5 has competitive ratio at most `1 + 2^(1 + ∑_{j=0}^k f_j) * 4^(k+1)`. -/
theorem noSpeedAwayAlg_cr_le_of_speedGuess_ge {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1)
    {f : ℕ → ℕ} (hf0 : f 0 = 1) (hf_mono : StrictMono f) {k : ℕ} (hk : v ≤ speedGuess f k) :
    crFullKnowledgeAway (noSpeedAwayAlg d hd.le f) d v ≤
      ENNReal.ofReal (1 + (2 : ℝ) ^ (1 + ∑ j ∈ Finset.range (k + 1), f j) * (4 : ℝ) ^ (k + 1)) := by
  have hsum_bound : 2 * noSpeedAwaySum d f (k + 1) / d ≤
      (2 : ℝ) ^ (1 + ∑ j ∈ Finset.range (k + 1), f j) * (4 : ℝ) ^ (k + 1) := by
    have hf_ge1 : 1 ≤ f (k + 1) := by
      have : f 0 < f (k + 1) := hf_mono (Nat.succ_pos k)
      omega
    have hvk1_ge : 1 / 2 ≤ speedGuess f (k + 1) := half_le_speedGuess hf_ge1
    have hvk1_pos : 0 < speedGuess f (k + 1) := by linarith
    have hdef : noSpeedAwayDist d f (k + 1) =
        (2 : ℝ) ^ (f (k + 1)) * (d + 2 * speedGuess f (k + 1) * noSpeedAwaySum d f (k + 1)) := rfl
    have hx_le := noSpeedAwayDist_le hd hf0 hf_mono (k + 1)
    have hS_le : 2 * noSpeedAwaySum d f (k + 1) ≤
        noSpeedAwayDist d f (k + 1) / ((2 : ℝ) ^ (f (k + 1)) * speedGuess f (k + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (2 : ℝ) ^ (f (k + 1)) * (2 * speedGuess f (k + 1) * noSpeedAwaySum d f (k + 1)) ≤
          noSpeedAwayDist d f (k + 1) := by
        rw [hdef]
        have : 0 ≤ (2 : ℝ) ^ (f (k + 1)) * d := by positivity
        linarith
      linarith
    have hstep1 : 2 * noSpeedAwaySum d f (k + 1) / d ≤
        noSpeedAwayDist d f (k + 1) / (d * (2 : ℝ) ^ (f (k + 1)) * speedGuess f (k + 1)) := by
      have := div_le_div_of_nonneg_right hS_le hd.le
      have hrw : noSpeedAwayDist d f (k + 1) / ((2 : ℝ) ^ (f (k + 1)) * speedGuess f (k + 1)) / d =
          noSpeedAwayDist d f (k + 1) / (d * (2 : ℝ) ^ (f (k + 1)) * speedGuess f (k + 1)) := by
        ring
      rwa [hrw] at this
    have hstep2 :
        noSpeedAwayDist d f (k + 1) / (d * (2 : ℝ) ^ (f (k + 1)) * speedGuess f (k + 1)) ≤
          (1 / speedGuess f (k + 1)) *
            (2 : ℝ) ^ (∑ j ∈ Finset.range (k + 1), f j) * (4 : ℝ) ^ (k + 1) := by
      have hdiv := div_le_div_of_nonneg_right hx_le
        (show 0 ≤ d * (2 : ℝ) ^ (f (k + 1)) * speedGuess f (k + 1) by positivity)
      have hrw :
          (2 : ℝ) ^ (∑ j ∈ Finset.range (k + 2), f j) * (4 : ℝ) ^ (k + 1) * d /
              (d * (2 : ℝ) ^ (f (k + 1)) * speedGuess f (k + 1)) =
            (1 / speedGuess f (k + 1)) *
              (2 : ℝ) ^ (∑ j ∈ Finset.range (k + 1), f j) * (4 : ℝ) ^ (k + 1) := by
        rw [Finset.sum_range_succ, pow_add]
        have h2ne : (2 : ℝ) ^ (f (k + 1)) ≠ 0 := by positivity
        field_simp
      rwa [hrw] at hdiv
    have hinv_le : 1 / speedGuess f (k + 1) ≤ 2 := by
      rw [div_le_iff₀ hvk1_pos]
      linarith
    have hstep3 :
        (1 / speedGuess f (k + 1)) *
            (2 : ℝ) ^ (∑ j ∈ Finset.range (k + 1), f j) * (4 : ℝ) ^ (k + 1) ≤
          (2 : ℝ) ^ (1 + ∑ j ∈ Finset.range (k + 1), f j) * (4 : ℝ) ^ (k + 1) := by
      rw [pow_add (2 : ℝ) 1, pow_one]
      have hpos : 0 ≤ (2 : ℝ) ^ (∑ j ∈ Finset.range (k + 1), f j) * (4 : ℝ) ^ (k + 1) := by
        positivity
      nlinarith
    exact le_trans hstep1 (le_trans hstep2 hstep3)
  rw [crFullKnowledgeAway_le_iff]
  intro s
  by_cases hsign : (-1 : ℝ) ^ k = s.sign
  · have hcat := noSpeedAwayAlg_catch_of_le hd hv0 hv1 hsign hk
    refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
    have hmono : noSpeedAwaySum d f k ≤ noSpeedAwaySum d f (k + 1) := by
      change noSpeedAwaySum d f k ≤ noSpeedAwaySum d f k + noSpeedAwayDist d f k
      linarith [noSpeedAwayDist_nonneg hd.le f k]
    have hdiv_mono : 2 * noSpeedAwaySum d f k / d ≤ 2 * noSpeedAwaySum d f (k + 1) / d :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    linarith
  · have hsign1 : (-1 : ℝ) ^ (k + 1) = s.sign := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h1 : (-1 : ℝ) ^ k = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
        cases s with
        | right => exact absurd h1 hsign
        | left => rw [pow_succ, h1]; norm_num
      · have h1 : (-1 : ℝ) ^ k = -1 := by rw [hm, pow_succ, pow_mul]; norm_num
        cases s with
        | left => exact absurd h1 hsign
        | right => rw [pow_succ, h1]; norm_num
    have hk1 : v ≤ speedGuess f (k + 1) :=
      le_trans hk (speedGuess_strictMono hf_mono (Nat.lt_succ_self k)).le
    have hcat := noSpeedAwayAlg_catch_of_le hd hv0 hv1 hsign1 hk1
    refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
    linarith

/-- The first round index `k` whose speed guess satisfies `v ≤ speedGuess f k`. -/
noncomputable def firstSpeedGuessRound {f : ℕ → ℕ} (hf_mono : StrictMono f) {v : ℝ}
    (hv1 : v < 1) : ℕ := by
  classical
  exact Nat.find (exists_speedGuess_ge hf_mono hv1)

/-- The speed guess at `firstSpeedGuessRound` is at least `v`. -/
theorem speedGuess_firstSpeedGuessRound_ge {f : ℕ → ℕ} (hf_mono : StrictMono f) {v : ℝ}
    (hv1 : v < 1) :
    v ≤ speedGuess f (firstSpeedGuessRound hf_mono hv1) := by
  classical
  exact Nat.find_spec (exists_speedGuess_ge hf_mono hv1)

/-- Every earlier round `m < firstSpeedGuessRound` has speed guess strictly less than `v`. -/
theorem speedGuess_lt_of_lt_firstSpeedGuessRound {f : ℕ → ℕ} (hf_mono : StrictMono f) {v : ℝ}
    (hv1 : v < 1) {m : ℕ} (hm : m < firstSpeedGuessRound hf_mono hv1) :
    speedGuess f m < v := by
  classical
  exact lt_of_not_ge (Nat.find_min (exists_speedGuess_ge hf_mono hv1) hm)

/-- Lemma 10 (`lm:no_speed_upper_2`): for `1 / 2 < v < 1`, letting `k = firstSpeedGuessRound`
be the first index with `v ≤ speedGuess f k`, Algorithm 5 achieves competitive ratio at most
`1 + 2^(1 + ∑_{j=0}^k f_j) * 4^(k+1)`. -/
theorem noSpeedAwayAlg_cr_le_of_gt_half {d v : ℝ} (hd : 0 < d) (hv_half : 1 / 2 < v) (hv1 : v < 1)
    {f : ℕ → ℕ} (hf0 : f 0 = 1) (hf_mono : StrictMono f) :
    crFullKnowledgeAway (noSpeedAwayAlg d hd.le f) d v ≤
      ENNReal.ofReal
        (1 + (2 : ℝ) ^ (1 + ∑ j ∈ Finset.range (firstSpeedGuessRound hf_mono hv1 + 1), f j) *
          (4 : ℝ) ^ (firstSpeedGuessRound hf_mono hv1 + 1)) :=
  noSpeedAwayAlg_cr_le_of_speedGuess_ge hd (by linarith) hv1 hf0 hf_mono
    (speedGuess_firstSpeedGuessRound_ge hf_mono hv1)

/-- Theorem 11 (`thm:no_speed_away_upper`): for `NoSpeed/Away`, Algorithm 5 with `f_j = 2^j`
achieves competitive ratio at most `5` when `v ≤ 1 / 2` and at most
`1 + 16 * (log_2 (1 / (1 - v)))^2 / (1 - v)^4` when `1 / 2 < v < 1`. -/
theorem noSpeedAwayAlg_pow_two_cr_le {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    crFullKnowledgeAway (noSpeedAwayAlg d hd.le (fun j ↦ 2 ^ j)) d v ≤
      ENNReal.ofReal
        (if v ≤ 1 / 2 then 5
         else 1 + 16 * (Real.logb 2 (1 / (1 - v))) ^ 2 / (1 - v) ^ 4) := by
  classical
  have hf0 : (fun j : ℕ ↦ 2 ^ j) 0 = 1 := rfl
  have hf_mono : StrictMono (fun j : ℕ ↦ 2 ^ j) :=
    fun _ _ hab ↦ Nat.pow_lt_pow_right (by norm_num) hab
  by_cases hv_half : v ≤ 1 / 2
  · simp only [hv_half, ↓reduceIte]
    exact noSpeedAwayAlg_cr_le_five hd hv0 hv_half hf0 hf_mono
  · simp only [hv_half, ↓reduceIte]
    push Not at hv_half
    have h1v : 0 < 1 - v := by linarith
    have hex := exists_speedGuess_ge hf_mono hv1
    set k := Nat.find hex
    have hk_spec : v ≤ speedGuess (fun j ↦ 2 ^ j) k := Nat.find_spec hex
    have hbase := noSpeedAwayAlg_cr_le_of_speedGuess_ge hd hv0 hv1 hf0 hf_mono hk_spec
    refine le_trans hbase (ENNReal.ofReal_le_ofReal ?_)
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec
      simp only [speedGuess, pow_zero, pow_one] at hk_spec
      linarith
    set m := k - 1
    have hkm : k = m + 1 := by omega
    have hm_lt : ¬ v ≤ speedGuess (fun j ↦ 2 ^ j) m := Nat.find_min hex (by omega)
    push Not at hm_lt
    simp only [speedGuess] at hm_lt
    have hpow_lt : (2 : ℝ) ^ (2 ^ m) < 1 / (1 - v) := by
      rw [lt_div_iff₀ h1v]
      have h1 : 1 - v < 1 / (2 : ℝ) ^ (2 ^ m) := by linarith
      have h2 := (lt_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ (2 ^ m) by positivity)).mp h1
      linarith
    have hlog_lt : ((2 ^ m : ℕ) : ℝ) < Real.logb 2 (1 / (1 - v)) := by
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ m) := by positivity
      have hlog_eq : Real.logb 2 ((2 : ℝ) ^ (2 ^ m)) = ((2 ^ m : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [← hlog_eq]
      exact Real.logb_lt_logb (by norm_num) h2m_pos hpow_lt
    have hsum_pow : 1 + ∑ j ∈ Finset.range (k + 1), 2 ^ j = 2 ^ (k + 1) := by
      clear hk_spec hbase hk_pos hkm hm_lt hpow_lt hlog_lt
      induction k with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
        omega
    rw [hsum_pow, hkm]
    have hpow4 : (2 : ℝ) ^ (2 ^ (m + 1 + 1)) = ((2 : ℝ) ^ (2 ^ m)) ^ 4 := by
      rw [← pow_mul]
      congr 1
      ring
    have hfour : (4 : ℝ) ^ (m + 1 + 1) = 16 * (((2 ^ m : ℕ) : ℝ)) ^ 2 := by
      push_cast
      have h1 : (4 : ℝ) ^ (m + 1 + 1) = 16 * (4 : ℝ) ^ m := by
        rw [pow_succ, pow_succ]; ring
      have h2 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h1, h2]
    rw [hpow4, hfour]
    have hA : ((2 : ℝ) ^ (2 ^ m)) ^ 4 ≤ (1 / (1 - v)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hpow_lt.le 4
    have hB : (((2 ^ m : ℕ) : ℝ)) ^ 2 ≤ (Real.logb 2 (1 / (1 - v))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_lt.le 2
    have hprod : ((2 : ℝ) ^ (2 ^ m)) ^ 4 * (16 * (((2 ^ m : ℕ) : ℝ)) ^ 2) ≤
        (1 / (1 - v)) ^ 4 * (16 * (Real.logb 2 (1 / (1 - v))) ^ 2) :=
      mul_le_mul hA (mul_le_mul_of_nonneg_left hB (by norm_num)) (by positivity) (by positivity)
    have hrhs : (1 / (1 - v)) ^ 4 * (16 * (Real.logb 2 (1 / (1 - v))) ^ 2) =
        16 * (Real.logb 2 (1 / (1 - v))) ^ 2 / (1 - v) ^ 4 := by
      rw [one_div, inv_pow]
      ring
    linarith

/-- Remark 2 (Section 4.1, line 766): the `1 + 2 / (1 - v)` lower bound from `FullKnowledge/Away`
applies to any trajectory in `NoSpeed/Away`. -/
theorem noSpeedAway_cr_ge (X : RobotTrajectory) {d v : ℝ}
    (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ENNReal.ofReal (1 + 2 / (1 - v)) ≤ crFullKnowledgeAway X d v :=
  fullKnowledgeAway_cr_ge X hd hv0 hv1

/-! ### Section 4.2: Algorithm 6 and `NoSpeed/Toward` (Theorem 12) -/

/-- Algorithm 6 (`alg:full_knowledge_toward1`): move right for time `d` and then reverse direction
forever. -/
def noSpeedTowardAlg (d : ℝ) (hd : 0 < d) : RobotTrajectory :=
  oneTurnTrajectory d hd.le

/-- Upper bound of Theorem 12 (`thm:no_speed_toward_upper`): Algorithm 6 achieves competitive ratio
at most `3` in `NoSpeed/Toward`. -/
theorem noSpeedTowardAlg_cr_le {d : ℝ} (hd : 0 < d) :
    crNoSpeedToward (noSpeedTowardAlg d hd) d ≤ ENNReal.ofReal 3 := by
  rw [crNoSpeedToward_le_iff]
  intro s v hv
  have h1v : 0 < 1 + v := by linarith
  cases s with
  | right =>
    set t := d / (1 + v)
    have ht_le : t ≤ d := div_le_self hd.le (by linarith)
    have ht0 : 0 ≤ t := div_nonneg hd.le h1v.le
    have heq : (noSpeedTowardAlg d hd).pos t = Side.right.sign * (d - v * t) := by
      rw [noSpeedTowardAlg, oneTurnTrajectory_pos_of_le _ ht_le]
      simp only [Side.sign_right, one_mul, t]
      field_simp
      ring
    refine instanceRatio_toward_le_of_eq hd hv.le ht0 heq ?_
    have hval : t * (1 + v) / d = 1 := by simp only [t]; field_simp
    linarith
  | left =>
    by_cases hv2 : v ≤ 2
    · set t := 3 * d / (1 + v)
      have hge : d ≤ t := by
        rw [le_div_iff₀ h1v]
        nlinarith
      have ht0 : 0 ≤ t := le_trans hd.le hge
      have heq : (noSpeedTowardAlg d hd).pos t = Side.left.sign * (d - v * t) := by
        rw [noSpeedTowardAlg, oneTurnTrajectory_pos_of_ge _ hge]
        simp only [Side.sign_left, neg_one_mul, t]
        field_simp
        ring
      refine instanceRatio_toward_le_of_eq hd hv.le ht0 heq ?_
      have hval : t * (1 + v) / d = 3 := by simp only [t]; field_simp
      exact hval.le
    · push Not at hv2
      set t := d / (v - 1)
      have hv_sub : 0 < v - 1 := by linarith
      have ht_le : t ≤ d := div_le_self hd.le (by linarith)
      have ht0 : 0 ≤ t := div_nonneg hd.le hv_sub.le
      have heq : (noSpeedTowardAlg d hd).pos t = Side.left.sign * (d - v * t) := by
        rw [noSpeedTowardAlg, oneTurnTrajectory_pos_of_le _ ht_le]
        simp only [Side.sign_left, neg_one_mul, t]
        field_simp
        ring
      refine instanceRatio_toward_le_of_eq hd hv.le ht0 heq ?_
      have hval : t * (1 + v) / d = (1 + v) / (v - 1) := by simp only [t]; field_simp
      rw [hval, div_le_iff₀ hv_sub]
      linarith

/-- Lower bound of Theorem 12 (`thm:no_speed_toward_upper`): every trajectory has competitive ratio
at least `3` in `NoSpeed/Toward`. -/
theorem noSpeedToward_cr_ge (X : RobotTrajectory) {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal 3 ≤ crNoSpeedToward X d := by
  by_cases htop : crNoSpeedToward X d = ⊤
  · rw [htop]; exact le_top
  set C := (crNoSpeedToward X d).toReal
  have hcr : crNoSpeedToward X d ≤ ENNReal.ofReal C := by rw [ENNReal.ofReal_toReal htop]
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  suffices hC : 3 ≤ C by
    exact le_trans (ENNReal.ofReal_le_ofReal hC) (by rw [ENNReal.ofReal_toReal htop])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set v := min (1 / 2) (ε / 2)
  have hv_pos : 0 < v := lt_min (by norm_num) (by linarith)
  have hv1 : v ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hge := le_trans (fullKnowledgeToward_cr_ge_of_lt_one X hd hv_pos.le hv1)
    (le_trans (crFullKnowledgeToward_le_crNoSpeedToward X d hv_pos) hcr)
  have hleC : 1 + 2 / (1 + v) ≤ C := (ENNReal.ofReal_le_ofReal_iff hC0).mp hge
  have hgap : 3 - ε ≤ 1 + 2 / (1 + v) := by
    have h1 : 2 - 2 * v ≤ 2 / (1 + v) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hv_le : v ≤ ε / 2 := min_le_right _ _
    linarith
  linarith

/-- Theorem 12 (`thm:no_speed_toward_upper`): Algorithm 6 achieves the exact optimal competitive
ratio `3` in `NoSpeed/Toward`. -/
theorem noSpeedToward_optimal_cr {d : ℝ} (hd : 0 < d) :
    crNoSpeedToward (noSpeedTowardAlg d hd) d = ENNReal.ofReal 3 ∧
      (⨅ X : RobotTrajectory, crNoSpeedToward X d) = ENNReal.ofReal 3 :=
  ⟨le_antisymm (noSpeedTowardAlg_cr_le hd) (noSpeedToward_cr_ge _ hd),
   le_antisymm
     (iInf_le_of_le (noSpeedTowardAlg d hd) (noSpeedTowardAlg_cr_le hd))
     (le_iInf fun X ↦ noSpeedToward_cr_ge X hd)⟩

end Papers.arxiv_2211_03686
