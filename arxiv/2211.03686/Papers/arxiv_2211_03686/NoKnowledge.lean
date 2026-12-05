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
public import Papers.arxiv_2211_03686.NoDistance

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2211_03686.FullKnowledge
import Papers.arxiv_2211_03686.NoSpeed

/-!
# The `NoKnowledge` Model (Section 5)

Formalizes Section 5 (`sec:no_knowledge`) of
*Line Search for an Oblivious Moving Target* (`arXiv:2211.03686`), where the robot knows neither
the target's initial distance `d ≥ 1` nor its speed `v > 0` nor its initial side:

- Section 5.1 (`sec:no_knowledge_away`):
  - Algorithm 7 (`alg:no_knowledge_away`, `noKnowledgeAwayAlg`): alternating excursion search
    guessing distances `2^{g_i}` and speeds `1 - 2^{-f_i}`.
  - Lemma 13 (`lm:no_knowledge_upper_2fg`, `noKnowledgeAwayAlg_cr_le_of_catch`): if Algorithm 7
    catches the target in round `i + 1`, its competitive ratio is at most
    `1 + (2 * (i + 2) / d) * 2^{g_{i+1}} * 2^(∑_{j=0}^i f_j) * 4^{i+1}`.
  - Theorem 14 (`thm:no_knowledge_away_upper_alt`):
    - Counterexample `noKnowledgeAwayAlg_literal_bound_false`: for `d = 1` and `v = 1 / 16`
      (where `max(d, 1 / (1 - v)) = 16 / 15 < 2^{1/8}`), the literal formula is strictly less than
      `1` while Algorithm 7 attains ratio `9`.
    - Repaired sharp bound `noKnowledgeAwayAlg_pow_two_cr_le`: for `f_i = g_i = 2^i`, the
      competitive ratio is at most `1 + 8 / d ≤ 9` when `max(d, 1 / (1 - v)) ≤ 2`, and at most
      the exact formula of Theorem 14 when `max(d, 1 / (1 - v)) ≥ 2`.
  - Remark 3 (line 996, `noKnowledgeAway_cr_ge`): `1 + 8 * (1 + v) / (1 - v)^2` lower bound
    inherited from `NoDistance/Away`.
- Section 5.2 (`sec:no_knowledge_toward`):
  - Theorem 15 (`thm:no_knowledge_toward`): the waiting algorithm achieves `1 + 1 / v` for all
    `v > 0`, whereas every non-waiting trajectory `X` (`∃ t ≥ 0, X.pos t ≠ 0`) has an adversarial
    instance `(s, d, v)` with `d ≥ 1, v > 0` strictly worse than `1 + 1 / v`
    (`noKnowledgeToward_nonwaiting_strictly_worse`), making `waitingTrajectory` the unique
    trajectory achieving `∀ v > 0, crNoDistanceToward X v ≤ 1 + 1 / v`
    (`noKnowledgeToward_waiting_unique_optimal`). Also records the fixed-`v` remark
    `noDistanceTowardAlg_cr_lt_waiting_of_lt_one_third` showing why universal quantification over
    unknown `v` is required.
-/

public section

namespace Papers.arxiv_2211_03686

open scoped ENNReal

/-! ### Section 5.1: Algorithm 7 and `NoKnowledge/Away` -/

/-- Cumulative excursion distance `∑_{j < i} x_j` in Algorithm 7 (`alg:no_knowledge_away`). -/
noncomputable def noKnowledgeAwaySum (f g : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
    noKnowledgeAwaySum f g i +
      (2 : ℝ) ^ (f i) * ((2 : ℝ) ^ (g i) + 2 * speedGuess f i * noKnowledgeAwaySum f g i)

/-- Excursion distance `x_i = 2^{f_i} * (2^{g_i} + 2 * v_i * ∑_{j < i} x_j)` for round `i` of
Algorithm 7 (`alg:no_knowledge_away`, eq. (878)). -/
noncomputable def noKnowledgeAwayDist (f g : ℕ → ℕ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (f i) * ((2 : ℝ) ^ (g i) + 2 * speedGuess f i * noKnowledgeAwaySum f g i)

theorem noKnowledgeAwaySum_nonneg (f g : ℕ → ℕ) (i : ℕ) :
    0 ≤ noKnowledgeAwaySum f g i := by
  induction i with
  | zero => simp [noKnowledgeAwaySum]
  | succ i ih =>
    simp only [noKnowledgeAwaySum]
    have hv := speedGuess_nonneg f i
    positivity

theorem noKnowledgeAwayDist_nonneg (f g : ℕ → ℕ) (i : ℕ) :
    0 ≤ noKnowledgeAwayDist f g i := by
  simp only [noKnowledgeAwayDist]
  have hv := speedGuess_nonneg f i
  have hs := noKnowledgeAwaySum_nonneg f g i
  positivity

theorem noKnowledgeAwaySum_eq_sum (f g : ℕ → ℕ) (i : ℕ) :
    noKnowledgeAwaySum f g i = ∑ j ∈ Finset.range i, noKnowledgeAwayDist f g j := by
  induction i with
  | zero => simp [noKnowledgeAwaySum]
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem noKnowledgeAway_startTime (f g : ℕ → ℕ) (i : ℕ) :
    alternatingStartTime (noKnowledgeAwayDist f g) i = 2 * noKnowledgeAwaySum f g i := by
  rw [alternatingStartTime_eq_two_mul_sum, noKnowledgeAwaySum_eq_sum]

/-- Algorithm 7 (`alg:no_knowledge_away`): online search trajectory knowing neither `d` nor `v`,
parameterized by increasing schedules `f, g : ℕ → ℕ`. -/
noncomputable def noKnowledgeAwayAlg (f g : ℕ → ℕ) : RobotTrajectory :=
  alternatingTrajectory (noKnowledgeAwayDist f g) (noKnowledgeAwayDist_nonneg f g)

/-- Predicate stating that round `r` of Algorithm 7 searches side `s` and reaches the target
`(s, d, v)` by its turning point. -/
def NoKnowledgeAwayCatchesInRound (f g : ℕ → ℕ) (s : Side) (d v : ℝ) (r : ℕ) : Prop :=
  (-1 : ℝ) ^ r = s.sign ∧
    d + v * (alternatingStartTime (noKnowledgeAwayDist f g) r + noKnowledgeAwayDist f g r) ≤
      noKnowledgeAwayDist f g r

/-- Whenever `(-1)^r = s.sign`, `d ≤ 2^{g_r}`, and `v ≤ 1 - 2^{-f_r}`, Algorithm 7 catches the
target in round `r`. -/
theorem noKnowledgeAwayCatchesInRound_of_guesses {f g : ℕ → ℕ} {s : Side} {d v : ℝ}
    {r : ℕ} (hsign : (-1 : ℝ) ^ r = s.sign)
    (hd_le : d ≤ (2 : ℝ) ^ (g r)) (hv_le : v ≤ 1 - 1 / (2 : ℝ) ^ (f r)) :
    NoKnowledgeAwayCatchesInRound f g s d v r := by
  refine ⟨hsign, ?_⟩
  rw [noKnowledgeAway_startTime]
  have hnonneg : 0 ≤ 2 * noKnowledgeAwaySum f g r + noKnowledgeAwayDist f g r := by
    linarith [noKnowledgeAwaySum_nonneg f g r, noKnowledgeAwayDist_nonneg f g r]
  have hv_le' : v ≤ speedGuess f r := by linarith [one_sub_speedGuess f r]
  have hmono : v * (2 * noKnowledgeAwaySum f g r + noKnowledgeAwayDist f g r) ≤
      speedGuess f r * (2 * noKnowledgeAwaySum f g r + noKnowledgeAwayDist f g r) :=
    mul_le_mul_of_nonneg_right hv_le' hnonneg
  have hdef : noKnowledgeAwayDist f g r =
      (2 : ℝ) ^ (f r) * ((2 : ℝ) ^ (g r) + 2 * speedGuess f r * noKnowledgeAwaySum f g r) := rfl
  have heq : (2 : ℝ) ^ (g r) +
      speedGuess f r * (2 * noKnowledgeAwaySum f g r + noKnowledgeAwayDist f g r) =
      noKnowledgeAwayDist f g r := by
    have h1 : (1 - speedGuess f r) * noKnowledgeAwayDist f g r =
        (2 : ℝ) ^ (g r) + 2 * speedGuess f r * noKnowledgeAwaySum f g r := by
      rw [one_sub_speedGuess, hdef]
      field_simp
    linarith
  linarith

/-- Inductive bound `x_n ≤ ∑_{k=0}^n 2^{g_k + ∑_{j=k}^n f_j} * 4^{n - k}`
(eq. (936) in Lemma 13). -/
private lemma noKnowledgeAwayDist_le {f g : ℕ → ℕ} (hf0 : 1 ≤ f 0) (hf_mono : StrictMono f)
    (n : ℕ) :
    noKnowledgeAwayDist f g n ≤
      ∑ k ∈ Finset.range (n + 1),
        (2 : ℝ) ^ (g k + ∑ j ∈ Finset.Icc k n, f j) * (4 : ℝ) ^ (n - k) := by
  have hge1 : ∀ j, 1 ≤ f j := fun j ↦ by
    cases j with
    | zero => exact hf0
    | succ m =>
      have : f 0 < f (m + 1) := hf_mono (Nat.succ_pos m)
      omega
  have hstep : ∀ m : ℕ, noKnowledgeAwayDist f g (m + 1) ≤
      (2 : ℝ) ^ (f (m + 1)) * 4 * noKnowledgeAwayDist f g m +
        (2 : ℝ) ^ (f (m + 1) + g (m + 1)) := by
    intro m
    set vm := speedGuess f m
    set vm1 := speedGuess f (m + 1)
    have hvm_ge : 1 / 2 ≤ vm := half_le_speedGuess (hge1 m)
    have hvm1_ge : 1 / 2 ≤ vm1 := half_le_speedGuess (hge1 (m + 1))
    have hvm_pos : 0 < vm := by linarith
    have hvm1_pos : 0 < vm1 := by linarith
    have hvm1_lt1 : vm1 < 1 := speedGuess_lt_one f (m + 1)
    have hS_m : noKnowledgeAwaySum f g m =
        (noKnowledgeAwayDist f g m - (2 : ℝ) ^ (f m) * (2 : ℝ) ^ (g m)) /
          ((2 : ℝ) ^ (f m) * 2 * vm) := by
      have hdef : noKnowledgeAwayDist f g m =
          (2 : ℝ) ^ (f m) * ((2 : ℝ) ^ (g m) + 2 * vm * noKnowledgeAwaySum f g m) := rfl
      rw [hdef]
      have h2ne : (2 : ℝ) ^ (f m) ≠ 0 := by positivity
      field_simp
      ring
    have hS_succ : noKnowledgeAwaySum f g (m + 1) =
        noKnowledgeAwaySum f g m + noKnowledgeAwayDist f g m := rfl
    have hdef1 : noKnowledgeAwayDist f g (m + 1) =
        (2 : ℝ) ^ (f (m + 1)) *
          ((2 : ℝ) ^ (g (m + 1)) + 2 * vm1 * noKnowledgeAwaySum f g (m + 1)) := rfl
    have hx_nonneg : 0 ≤ noKnowledgeAwayDist f g m := noKnowledgeAwayDist_nonneg f g m
    have hcoeff : 2 * vm1 * (1 + 1 / ((2 : ℝ) ^ (f m) * 2 * vm)) ≤ 4 := by
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (f m) := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hge1 m))
      have hden : (2 : ℝ) ≤ (2 : ℝ) ^ (f m) * 2 * vm := by nlinarith
      have hinv : 1 / ((2 : ℝ) ^ (f m) * 2 * vm) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
      nlinarith
    have hexact : noKnowledgeAwayDist f g (m + 1) =
        (2 : ℝ) ^ (f (m + 1)) *
          (2 * vm1 * (1 + 1 / ((2 : ℝ) ^ (f m) * 2 * vm)) * noKnowledgeAwayDist f g m +
            (2 : ℝ) ^ (g (m + 1)) - (2 : ℝ) ^ (g m) * (vm1 / vm)) := by
      rw [hdef1, hS_succ, hS_m]
      have h2m : (2 : ℝ) ^ (f m) ≠ 0 := by positivity
      field_simp
      ring
    rw [hexact, pow_add]
    have hsub_pos : 0 ≤ (2 : ℝ) ^ (g m) * (vm1 / vm) := by positivity
    have h1 : 2 * vm1 * (1 + 1 / ((2 : ℝ) ^ (f m) * 2 * vm)) * noKnowledgeAwayDist f g m +
        (2 : ℝ) ^ (g (m + 1)) - (2 : ℝ) ^ (g m) * (vm1 / vm) ≤
        4 * noKnowledgeAwayDist f g m + (2 : ℝ) ^ (g (m + 1)) := by
      nlinarith [mul_le_mul_of_nonneg_right hcoeff hx_nonneg]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (f (m + 1)) by positivity)
    linarith
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.Icc_self, Nat.sub_self,
      pow_zero, mul_one, noKnowledgeAwayDist, noKnowledgeAwaySum, mul_zero, add_zero, pow_add]
    exact le_of_eq (by ring)
  | succ m ih =>
    calc
      noKnowledgeAwayDist f g (m + 1) ≤
          (2 : ℝ) ^ (f (m + 1)) * 4 * noKnowledgeAwayDist f g m +
            (2 : ℝ) ^ (f (m + 1) + g (m + 1)) := hstep m
      _ ≤ (2 : ℝ) ^ (f (m + 1)) * 4 *
            (∑ k ∈ Finset.range (m + 1),
              (2 : ℝ) ^ (g k + ∑ j ∈ Finset.Icc k m, f j) * (4 : ℝ) ^ (m - k)) +
            (2 : ℝ) ^ (f (m + 1) + g (m + 1)) := by
        linarith [mul_le_mul_of_nonneg_left ih
          (show (0 : ℝ) ≤ (2 : ℝ) ^ (f (m + 1)) * 4 by positivity)]
      _ = ∑ k ∈ Finset.range (m + 2),
            (2 : ℝ) ^ (g k + ∑ j ∈ Finset.Icc k (m + 1), f j) * (4 : ℝ) ^ (m + 1 - k) := by
        conv_rhs => rw [Finset.sum_range_succ]
        rw [Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hIcc : Finset.Icc k (m + 1) = insert (m + 1) (Finset.Icc k m) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnotmem : m + 1 ∉ Finset.Icc k m := by
            simp only [Finset.mem_Icc, not_and, not_le]
            omega
          have hsub : m + 1 - k = (m - k) + 1 := by omega
          rw [hIcc, Finset.sum_insert hnotmem, hsub, pow_succ]
          have hexp : g k + (f (m + 1) + ∑ j ∈ Finset.Icc k m, f j) =
              f (m + 1) + (g k + ∑ j ∈ Finset.Icc k m, f j) := by omega
          rw [hexp, pow_add]
          ring
        · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one]
          rw [add_comm (f (m + 1)) (g (m + 1))]

/-- Lemma 13 (`lm:no_knowledge_upper_2fg`): for strictly increasing `f, g : ℕ → ℕ` with `1 ≤ f 0`,
if Algorithm 7 catches the target `(s, d, v)` in round `i + 1`, its competitive ratio is at most
`1 + (2 * (i + 2) / d) * 2^{g_{i+1}} * 2^(∑_{j=0}^i f_j) * 4^{i+1}`. -/
theorem noKnowledgeAwayAlg_cr_le_of_catch {f g : ℕ → ℕ}
    (hf0 : 1 ≤ f 0) (hf_mono : StrictMono f) (hg_mono : StrictMono g)
    {s : Side} {d v : ℝ} (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) {i : ℕ}
    (hcatch : NoKnowledgeAwayCatchesInRound f g s d v (i + 1)) :
    instanceRatio (noKnowledgeAwayAlg f g) (awayTarget s d v) ≤
      ENNReal.ofReal
        (1 + 2 * ((i + 2 : ℕ) : ℝ) / d * (2 : ℝ) ^ (g (i + 1)) *
          (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) * (4 : ℝ) ^ (i + 1)) := by
  have hcat := alternatingTrajectory_away_catch (noKnowledgeAwayDist_nonneg f g)
    hd hv0 hv1 hcatch.1 hcatch.2
  rw [noKnowledgeAway_startTime] at hcat
  refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
  have hf_ge1 : 1 ≤ f (i + 1) := by
    have : f 0 < f (i + 1) := hf_mono (Nat.succ_pos i)
    omega
  have hvi1_ge : 1 / 2 ≤ speedGuess f (i + 1) := half_le_speedGuess hf_ge1
  have hvi1_pos : 0 < speedGuess f (i + 1) := by linarith
  have hS_le : 2 * noKnowledgeAwaySum f g (i + 1) ≤
      noKnowledgeAwayDist f g (i + 1) / ((2 : ℝ) ^ (f (i + 1)) * speedGuess f (i + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have hdef : noKnowledgeAwayDist f g (i + 1) =
        (2 : ℝ) ^ (f (i + 1)) *
          ((2 : ℝ) ^ (g (i + 1)) + 2 * speedGuess f (i + 1) * noKnowledgeAwaySum f g (i + 1)) := rfl
    have h1 : (2 : ℝ) ^ (f (i + 1)) * (2 * speedGuess f (i + 1) * noKnowledgeAwaySum f g (i + 1)) ≤
        noKnowledgeAwayDist f g (i + 1) := by
      rw [hdef]
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (f (i + 1)) * (2 : ℝ) ^ (g (i + 1)) := by positivity
      linarith
    linarith
  have hx_le := noKnowledgeAwayDist_le (g := g) hf0 hf_mono (i + 1)
  have hterm_le : ∀ k ∈ Finset.range (i + 2),
      (2 : ℝ) ^ (g k + ∑ j ∈ Finset.Icc k (i + 1), f j) * (4 : ℝ) ^ (i + 1 - k) /
          (2 : ℝ) ^ (f (i + 1)) ≤
        (2 : ℝ) ^ (g (i + 1)) * (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) *
          (4 : ℝ) ^ (i + 1) := by
    intro k hk
    have hki : k ≤ i + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hIcc : Finset.Icc k (i + 1) = insert (i + 1) (Finset.Icc k i) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : i + 1 ∉ Finset.Icc k i := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    have hdiv_eq :
        (2 : ℝ) ^ (g k + ∑ j ∈ Finset.Icc k (i + 1), f j) * (4 : ℝ) ^ (i + 1 - k) /
            (2 : ℝ) ^ (f (i + 1)) =
          (2 : ℝ) ^ (g k) * (2 : ℝ) ^ (∑ j ∈ Finset.Icc k i, f j) * (4 : ℝ) ^ (i + 1 - k) := by
      rw [hIcc, Finset.sum_insert hnotmem]
      have hexp : g k + (f (i + 1) + ∑ j ∈ Finset.Icc k i, f j) =
          (g k + ∑ j ∈ Finset.Icc k i, f j) + f (i + 1) := by omega
      rw [hexp, pow_add, pow_add]
      have h2ne : (2 : ℝ) ^ (f (i + 1)) ≠ 0 := by positivity
      field_simp
    rw [hdiv_eq]
    have hg_le : (2 : ℝ) ^ (g k) ≤ (2 : ℝ) ^ (g (i + 1)) :=
      pow_le_pow_right₀ (by norm_num) (hg_mono.monotone hki)
    have hf_sub : Finset.Icc k i ⊆ Finset.range (i + 1) := by
      intro x hx
      simp only [Finset.mem_Icc] at hx
      exact Finset.mem_range.mpr (by omega)
    have hf_le : (2 : ℝ) ^ (∑ j ∈ Finset.Icc k i, f j) ≤
        (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) :=
      pow_le_pow_right₀ (by norm_num) (Finset.sum_le_sum_of_subset hf_sub)
    have h4_le : (4 : ℝ) ^ (i + 1 - k) ≤ (4 : ℝ) ^ (i + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have h12 : (2 : ℝ) ^ (g k) * (2 : ℝ) ^ (∑ j ∈ Finset.Icc k i, f j) ≤
        (2 : ℝ) ^ (g (i + 1)) * (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) :=
      mul_le_mul hg_le hf_le (by positivity) (by positivity)
    exact mul_le_mul h12 h4_le (by positivity) (by positivity)
  have hsum_div : noKnowledgeAwayDist f g (i + 1) / (2 : ℝ) ^ (f (i + 1)) ≤
      ((i + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (g (i + 1)) *
        (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) * (4 : ℝ) ^ (i + 1)) := by
    calc
      noKnowledgeAwayDist f g (i + 1) / (2 : ℝ) ^ (f (i + 1)) ≤
          (∑ k ∈ Finset.range (i + 2),
            (2 : ℝ) ^ (g k + ∑ j ∈ Finset.Icc k (i + 1), f j) * (4 : ℝ) ^ (i + 1 - k)) /
              (2 : ℝ) ^ (f (i + 1)) :=
        div_le_div_of_nonneg_right hx_le (by positivity)
      _ = ∑ k ∈ Finset.range (i + 2),
            (2 : ℝ) ^ (g k + ∑ j ∈ Finset.Icc k (i + 1), f j) * (4 : ℝ) ^ (i + 1 - k) /
              (2 : ℝ) ^ (f (i + 1)) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        simp_rw [← div_eq_mul_inv]
      _ ≤ ∑ _k ∈ Finset.range (i + 2),
            ((2 : ℝ) ^ (g (i + 1)) * (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) *
              (4 : ℝ) ^ (i + 1)) := Finset.sum_le_sum hterm_le
      _ = ((i + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (g (i + 1)) *
            (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) * (4 : ℝ) ^ (i + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hinv : 1 / speedGuess f (i + 1) ≤ 2 := by rw [div_le_iff₀ hvi1_pos]; linarith
  have hS_bound : 2 * noKnowledgeAwaySum f g (i + 1) ≤
      2 * ((i + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (g (i + 1)) *
        (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) * (4 : ℝ) ^ (i + 1)) := by
    have hsplit : noKnowledgeAwayDist f g (i + 1) /
        ((2 : ℝ) ^ (f (i + 1)) * speedGuess f (i + 1)) =
        (1 / speedGuess f (i + 1)) * (noKnowledgeAwayDist f g (i + 1) / (2 : ℝ) ^ (f (i + 1))) := by
      field_simp
    have h1 : (1 / speedGuess f (i + 1)) *
        (noKnowledgeAwayDist f g (i + 1) / (2 : ℝ) ^ (f (i + 1))) ≤
        2 * (((i + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (g (i + 1)) *
          (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) * (4 : ℝ) ^ (i + 1))) :=
      mul_le_mul hinv hsum_div (div_nonneg (noKnowledgeAwayDist_nonneg f g (i + 1)) (by positivity))
        (by norm_num)
    linarith
  have hdiv : 2 * noKnowledgeAwaySum f g (i + 1) / d ≤
      2 * ((i + 2 : ℕ) : ℝ) / d * (2 : ℝ) ^ (g (i + 1)) *
        (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) * (4 : ℝ) ^ (i + 1) := by
    have h := div_le_div_of_nonneg_right hS_bound hd.le
    have hrw : 2 * ((i + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (g (i + 1)) *
          (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) * (4 : ℝ) ^ (i + 1)) / d =
        2 * ((i + 2 : ℕ) : ℝ) / d * (2 : ℝ) ^ (g (i + 1)) *
          (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), f j) * (4 : ℝ) ^ (i + 1) := by ring
    rwa [hrw] at h
  linarith

/-- Literal upper-bound formula stated in Theorem 14 (`thm:no_knowledge_away_upper_alt`,
`main.tex:976`). -/
noncomputable def noKnowledgeAwayFormula (d v : ℝ) : ℝ :=
  let M := max d (1 / (1 - v))
  1 + 16 / d * (Real.logb 2 (Real.logb 2 M) + 3) * M ^ 8 * (Real.logb 2 M) ^ 2

/-- Counterexample to the unrestricted literal statement of Theorem 14
(`thm:no_knowledge_away_upper_alt`, `main.tex:973-980`): for `d = 1` and `v = 1 / 16` (so
`max(d, 1 / (1 - v)) = 16 / 15 < 2^{1/8}`), `noKnowledgeAwayFormula 1 (1 / 16) < 1`, whereas every
trajectory has competitive ratio at least `1` and Algorithm 7 with `f_i = g_i = 2^i` strictly
exceeds the claimed bound. -/
theorem noKnowledgeAwayAlg_literal_bound_false :
    noKnowledgeAwayFormula 1 (1 / 16) < 1 ∧
      ENNReal.ofReal (noKnowledgeAwayFormula 1 (1 / 16)) <
        crFullKnowledgeAway (noKnowledgeAwayAlg (fun j ↦ 2 ^ j) (fun j ↦ 2 ^ j)) 1 (1 / 16) := by
  have hM : max (1 : ℝ) (1 / (1 - (1 : ℝ) / 16)) = 16 / 15 := by norm_num
  have hM_gt1 : (1 : ℝ) < 16 / 15 := by norm_num
  have hlogM_pos : 0 < Real.logb 2 (16 / 15) := Real.logb_pos (by norm_num) hM_gt1
  have hpow8 : ((16 : ℝ) / 15) ^ 8 < 2 := by norm_num
  have hlogM_lt : Real.logb 2 (16 / 15) < ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by
    have h1 : Real.logb 2 (((16 : ℝ) / 15) ^ 8) < Real.logb 2 2 :=
      Real.logb_lt_logb (by norm_num) (by positivity) hpow8
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    have h2 : ((2 : ℝ) ^ (3 : ℕ))⁻¹ = 1 / 8 := by norm_num
    rw [h2]
    linarith
  have hloglog_lt : Real.logb 2 (Real.logb 2 (16 / 15)) < -3 := by
    have h1 : Real.logb 2 (Real.logb 2 (16 / 15)) < Real.logb 2 (((2 : ℝ) ^ (3 : ℕ))⁻¹) :=
      Real.logb_lt_logb (by norm_num) hlogM_pos hlogM_lt
    have h2 : Real.logb 2 (((2 : ℝ) ^ (3 : ℕ))⁻¹) = -3 := by
      rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    linarith
  have hlt1 : noKnowledgeAwayFormula 1 (1 / 16) < 1 := by
    simp only [noKnowledgeAwayFormula, hM]
    have hneg : Real.logb 2 (Real.logb 2 (16 / 15)) + 3 < 0 := by linarith
    have hpos : 0 < 16 / (1 : ℝ) * ((16 / 15 : ℝ) ^ 8 * (Real.logb 2 (16 / 15)) ^ 2) := by
      positivity
    nlinarith
  refine ⟨hlt1, ?_⟩
  have h1_le : (1 : ℝ≥0∞) ≤
      crFullKnowledgeAway (noKnowledgeAwayAlg (fun j ↦ 2 ^ j) (fun j ↦ 2 ^ j)) 1 (1 / 16) := by
    refine le_trans ?_ (le_crFullKnowledgeAway _ .right 1 (1 / 16))
    exact one_le_instanceRatio _ (optimalTime_awayTarget .right zero_lt_one (by norm_num)
      (by norm_num)) (by norm_num)
  have hlt_one : ENNReal.ofReal (noKnowledgeAwayFormula 1 (1 / 16)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt1
  exact lt_of_lt_of_le hlt_one h1_le

/-- Base-case bound for Theorem 14: when `max(d, 1 / (1 - v)) ≤ 2` (i.e. `d ≤ 2` and `v ≤ 1 / 2`),
Algorithm 7 with `f_i = g_i = 2^i` terminates by round `1` with ratio at most `1 + 8 / d`
(and at most `9` for `d ≥ 1`). -/
theorem noKnowledgeAwayAlg_pow_two_cr_le_of_le_two {d v : ℝ}
    (hd : 0 < d) (hv0 : 0 ≤ v) (hv1 : v < 1) (hM : max d (1 / (1 - v)) ≤ 2) :
    crFullKnowledgeAway (noKnowledgeAwayAlg (fun j ↦ 2 ^ j) (fun j ↦ 2 ^ j)) d v ≤
      ENNReal.ofReal (1 + 8 / d) := by
  have hd2 : d ≤ 2 := le_trans (le_max_left _ _) hM
  have hv_half : v ≤ 1 / 2 := by
    have h1 : 1 / (1 - v) ≤ 2 := le_trans (le_max_right _ _) hM
    have h2 := (div_le_iff₀ (show 0 < 1 - v by linarith)).mp h1
    linarith
  rw [crFullKnowledgeAway_le_iff]
  intro s
  cases s with
  | right =>
    have hcatch : NoKnowledgeAwayCatchesInRound (fun j ↦ 2 ^ j) (fun j ↦ 2 ^ j) .right d v 0 :=
      noKnowledgeAwayCatchesInRound_of_guesses (by simp) (by simpa using hd2)
        (by norm_num; linarith)
    have hcat := alternatingTrajectory_away_catch (noKnowledgeAwayDist_nonneg _ _)
      hd hv0 hv1 hcatch.1 hcatch.2
    refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
    simp only [alternatingStartTime_zero, zero_div, add_zero]
    have : 0 ≤ 8 / d := by positivity
    linarith
  | left =>
    have hcatch : NoKnowledgeAwayCatchesInRound (fun j ↦ 2 ^ j) (fun j ↦ 2 ^ j) .left d v 1 :=
      noKnowledgeAwayCatchesInRound_of_guesses (by simp) (by norm_num; linarith)
        (by norm_num; linarith)
    have hcat := alternatingTrajectory_away_catch (noKnowledgeAwayDist_nonneg _ _)
      hd hv0 hv1 hcatch.1 hcatch.2
    refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
    have hT1 :
        alternatingStartTime (noKnowledgeAwayDist (fun j ↦ 2 ^ j) (fun j ↦ 2 ^ j)) 1 = 8 := by
      rw [alternatingStartTime_one]
      simp [noKnowledgeAwayDist, noKnowledgeAwaySum]
      norm_num
    rw [hT1]

/-- Sharp repaired Theorem 14 (`thm:no_knowledge_away_upper_alt`): for `d ≥ 1` and `0 ≤ v < 1`,
Algorithm 7 with `f_i = g_i = 2^i` satisfies the exact formula `noKnowledgeAwayFormula d v`
whenever `max(d, 1 / (1 - v)) ≥ 2`, and `1 + 8 / d ≤ 9` whenever `max(d, 1 / (1 - v)) ≤ 2`. -/
theorem noKnowledgeAwayAlg_pow_two_cr_le {d v : ℝ} (hd : 1 ≤ d) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    crFullKnowledgeAway (noKnowledgeAwayAlg (fun j ↦ 2 ^ j) (fun j ↦ 2 ^ j)) d v ≤
      ENNReal.ofReal
        (if max d (1 / (1 - v)) ≤ 2 then 1 + 8 / d else noKnowledgeAwayFormula d v) := by
  classical
  have hd_pos : 0 < d := by linarith
  have h1v : 0 < 1 - v := by linarith
  by_cases hM2 : max d (1 / (1 - v)) ≤ 2
  · simp only [hM2, ↓reduceIte]
    exact noKnowledgeAwayAlg_pow_two_cr_le_of_le_two hd_pos hv0 hv1 hM2
  · simp only [hM2, ↓reduceIte]
    push Not at hM2
    set M := max d (1 / (1 - v))
    have hM_gt2 : 2 < M := hM2
    have hlogM_gt1 : 1 < Real.logb 2 M := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_lt_logb (by norm_num) zero_lt_two hM_gt2
    have hloglog_pos : 0 < Real.logb 2 (Real.logb 2 M) := Real.logb_pos (by norm_num) hlogM_gt1
    have hform_ge : 1 + 8 / d ≤ noKnowledgeAwayFormula d v := by
      simp only [noKnowledgeAwayFormula]
      have hM8 : (256 : ℝ) ≤ M ^ 8 := by
        have h1 : (2 : ℝ) ^ 8 ≤ M ^ 8 := pow_le_pow_left₀ zero_le_two hM_gt2.le 8
        norm_num at h1
        exact h1
      have hlog2 : (1 : ℝ) ≤ (Real.logb 2 M) ^ 2 := by nlinarith
      have hterm : 16 / d * 3 * 256 * 1 ≤
          16 / d * (Real.logb 2 (Real.logb 2 M) + 3) * M ^ 8 * (Real.logb 2 M) ^ 2 := by
        have h1 : 16 / d * 3 ≤ 16 / d * (Real.logb 2 (Real.logb 2 M) + 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : 16 / d * 3 * 256 ≤
            16 / d * (Real.logb 2 (Real.logb 2 M) + 3) * M ^ 8 :=
          mul_le_mul h1 hM8 (by norm_num) (by positivity)
        exact mul_le_mul h2 hlog2 zero_le_one (by positivity)
      have h8d : 8 / d ≤ 16 / d * 3 * 256 * 1 := by
        have hpos : (0 : ℝ) < 8 / d := by positivity
        have heq : 16 / d * 3 * 256 * 1 = 1536 * (8 / d) := by ring
        linarith
      linarith
    have hf0 : 1 ≤ (fun j : ℕ ↦ 2 ^ j) 0 := by norm_num
    have hf_mono : StrictMono (fun j : ℕ ↦ 2 ^ j) :=
      fun _ _ hab ↦ Nat.pow_lt_pow_right (by norm_num) hab
    rw [crFullKnowledgeAway_le_iff]
    intro s
    have hex : ∃ r : ℕ, (-1 : ℝ) ^ r = s.sign ∧
        d ≤ (2 : ℝ) ^ (2 ^ r) ∧ v ≤ 1 - 1 / (2 : ℝ) ^ (2 ^ r) := by
      obtain ⟨n, hn⟩ := exists_nat_gt M
      have hn_pow : M < (2 : ℝ) ^ (2 ^ n) := by
        have h1 : n < 2 ^ n := Nat.lt_two_pow_self
        have h2 : 2 ^ n < 2 ^ (2 ^ n) := Nat.lt_two_pow_self
        have h3 : (n : ℝ) < (2 : ℝ) ^ (2 ^ n) := by exact_mod_cast lt_trans h1 h2
        linarith
      set r := match s with | .right => 2 * n | .left => 2 * n + 1
      have hsign : (-1 : ℝ) ^ r = s.sign := by
        cases s <;> simp [r, pow_succ, pow_mul]
      have hr_ge : n ≤ r := by cases s <;> simp only [r] <;> omega
      have hpow_ge : (2 : ℝ) ^ (2 ^ n) ≤ (2 : ℝ) ^ (2 ^ r) :=
        pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr_ge)
      have hM_lt : M < (2 : ℝ) ^ (2 ^ r) := lt_of_lt_of_le hn_pow hpow_ge
      have hd_le : d ≤ (2 : ℝ) ^ (2 ^ r) := le_trans (le_max_left _ _) hM_lt.le
      have hv_le : v ≤ 1 - 1 / (2 : ℝ) ^ (2 ^ r) := by
        have h1 : 1 / (1 - v) ≤ (2 : ℝ) ^ (2 ^ r) := le_trans (le_max_right _ _) hM_lt.le
        have h2 : 1 / (2 : ℝ) ^ (2 ^ r) ≤ 1 - v := by
          rw [div_le_iff₀ (by positivity)]
          have := (div_le_iff₀ h1v).mp h1
          linarith
        linarith
      exact ⟨r, hsign, hd_le, hv_le⟩
    set r := Nat.find hex
    have hr_spec : (-1 : ℝ) ^ r = s.sign ∧
        d ≤ (2 : ℝ) ^ (2 ^ r) ∧ v ≤ 1 - 1 / (2 : ℝ) ^ (2 ^ r) := Nat.find_spec hex
    have hcatch := noKnowledgeAwayCatchesInRound_of_guesses hr_spec.1 hr_spec.2.1 hr_spec.2.2
    cases hr0 : r with
    | zero =>
      rw [hr0] at hcatch
      have hcat := alternatingTrajectory_away_catch (noKnowledgeAwayDist_nonneg _ _)
        hd_pos hv0 hv1 hcatch.1 hcatch.2
      refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
      simp only [alternatingStartTime_zero, zero_div, add_zero]
      have : 0 ≤ 8 / d := by positivity
      linarith
    | succ r1 =>
      cases hr1 : r1 with
      | zero =>
        rw [hr0, hr1, zero_add] at hcatch
        have hcat := alternatingTrajectory_away_catch (noKnowledgeAwayDist_nonneg _ _)
          hd_pos hv0 hv1 hcatch.1 hcatch.2
        refine le_trans hcat (ENNReal.ofReal_le_ofReal ?_)
        have hT1 :
            alternatingStartTime (noKnowledgeAwayDist (fun j ↦ 2 ^ j) (fun j ↦ 2 ^ j)) 1 = 8 := by
          rw [alternatingStartTime_one]
          simp [noKnowledgeAwayDist, noKnowledgeAwaySum]
          norm_num
        rw [hT1]
        exact hform_ge
      | succ m =>
        -- Here r = m + 2 = (m + 1) + 1, so round m had the same parity and failed a guess
        set i := m + 1
        have hri : r = i + 1 := by omega
        rw [hri] at hcatch
        have hlm := noKnowledgeAwayAlg_cr_le_of_catch hf0 hf_mono hf_mono hd_pos hv0 hv1 hcatch
        refine le_trans hlm (ENNReal.ofReal_le_ofReal ?_)
        have hm_lt : m < r := by omega
        have hm_sign : (-1 : ℝ) ^ m = s.sign := by
          have h := hr_spec.1
          rw [hr0, hr1, pow_succ, pow_succ] at h
          linarith
        have hm_not : ¬ (d ≤ (2 : ℝ) ^ (2 ^ m) ∧ v ≤ 1 - 1 / (2 : ℝ) ^ (2 ^ m)) := by
          intro hbad
          exact Nat.find_min hex hm_lt ⟨hm_sign, hbad⟩
        have hpow_lt_M : (2 : ℝ) ^ (2 ^ m) < M := by
          by_cases hd_bad : (2 : ℝ) ^ (2 ^ m) < d
          · exact lt_of_lt_of_le hd_bad (le_max_left _ _)
          · push Not at hd_bad
            have hv_bad : ¬ v ≤ 1 - 1 / (2 : ℝ) ^ (2 ^ m) := fun hv' ↦ hm_not ⟨hd_bad, hv'⟩
            push Not at hv_bad
            have h1 : 1 - v < 1 / (2 : ℝ) ^ (2 ^ m) := by linarith
            have h2 : (2 : ℝ) ^ (2 ^ m) < 1 / (1 - v) := by
              rw [lt_div_iff₀ h1v]
              have := (lt_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ (2 ^ m) by positivity)).mp h1
              linarith
            exact lt_of_lt_of_le h2 (le_max_right _ _)
        have hlogM_gt : ((2 ^ m : ℕ) : ℝ) < Real.logb 2 M := by
          have hlog_eq : Real.logb 2 ((2 : ℝ) ^ (2 ^ m)) = ((2 ^ m : ℕ) : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          rw [← hlog_eq]
          exact Real.logb_lt_logb (by norm_num) (by positivity) hpow_lt_M
        have hm_lt_loglog : (m : ℝ) < Real.logb 2 (Real.logb 2 M) := by
          have hlog_eq : Real.logb 2 ((2 : ℝ) ^ m) = (m : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
          rw [← hlog_eq]
          have hpow_eq : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
          rw [hpow_eq] at hlogM_gt
          exact Real.logb_lt_logb (by norm_num) (by positivity) hlogM_gt
        have hsum_pow : ∑ j ∈ Finset.range (i + 1), 2 ^ j = 2 ^ (i + 1) - 1 := by
          have h1 : 1 + ∑ j ∈ Finset.range (i + 1), 2 ^ j = 2 ^ (i + 1) := by
            clear hcatch hlm hri
            induction i with
            | zero => simp
            | succ n ih =>
              rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
              omega
          omega
        simp only [noKnowledgeAwayFormula]
        have hrewrite :
            2 * ((i + 2 : ℕ) : ℝ) / d * (2 : ℝ) ^ (2 ^ (i + 1)) *
                (2 : ℝ) ^ (∑ j ∈ Finset.range (i + 1), 2 ^ j) * (4 : ℝ) ^ (i + 1) =
              16 / d * ((m : ℝ) + 3) * ((2 : ℝ) ^ (2 ^ m)) ^ 8 *
                (((2 ^ m : ℕ) : ℝ)) ^ 2 := by
          rw [hsum_pow]
          have hi_eq : i = m + 1 := rfl
          rw [hi_eq]
          have hcast : ((m + 1 + 2 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
          rw [hcast]
          have hpow_sub : (2 : ℝ) * (2 : ℝ) ^ (2 ^ (m + 1 + 1) - 1) =
              (2 : ℝ) ^ (2 ^ (m + 1 + 1)) := by
            have hge : 1 ≤ 2 ^ (m + 1 + 1) := Nat.one_le_pow _ _ zero_lt_two
            rw [← pow_succ', Nat.sub_add_cancel hge]
          have hpow8 : (2 : ℝ) ^ (2 ^ (m + 1 + 1)) * (2 : ℝ) ^ (2 ^ (m + 1 + 1)) =
              ((2 : ℝ) ^ (2 ^ m)) ^ 8 := by
            rw [← pow_add, ← pow_mul]
            congr 1
            ring
          have hfour : (4 : ℝ) ^ (m + 1 + 1) = 16 * (((2 ^ m : ℕ) : ℝ)) ^ 2 := by
            push_cast
            have h1 : (4 : ℝ) ^ (m + 1 + 1) = 16 * (4 : ℝ) ^ m := by
              rw [pow_succ, pow_succ]; ring
            have h2 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h1, h2]
          rw [hfour]
          calc
            2 * ((m : ℝ) + 3) / d * (2 : ℝ) ^ (2 ^ (m + 1 + 1)) *
                (2 : ℝ) ^ (2 ^ (m + 1 + 1) - 1) * (16 * (((2 ^ m : ℕ) : ℝ)) ^ 2)
              = 16 / d * ((m : ℝ) + 3) *
                  ((2 : ℝ) ^ (2 ^ (m + 1 + 1)) * ((2 : ℝ) * (2 : ℝ) ^ (2 ^ (m + 1 + 1) - 1))) *
                  (((2 ^ m : ℕ) : ℝ)) ^ 2 := by ring
            _ = 16 / d * ((m : ℝ) + 3) * ((2 : ℝ) ^ (2 ^ m)) ^ 8 *
                  (((2 ^ m : ℕ) : ℝ)) ^ 2 := by rw [hpow_sub, hpow8]
        rw [hrewrite]
        have hA : 16 / d * ((m : ℝ) + 3) ≤ 16 / d * (Real.logb 2 (Real.logb 2 M) + 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hB : ((2 : ℝ) ^ (2 ^ m)) ^ 8 ≤ M ^ 8 :=
          pow_le_pow_left₀ (by positivity) hpow_lt_M.le 8
        have hC : (((2 ^ m : ℕ) : ℝ)) ^ 2 ≤ (Real.logb 2 M) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlogM_gt.le 2
        have hAB : 16 / d * ((m : ℝ) + 3) * ((2 : ℝ) ^ (2 ^ m)) ^ 8 ≤
            16 / d * (Real.logb 2 (Real.logb 2 M) + 3) * M ^ 8 :=
          mul_le_mul hA hB (by positivity) (by positivity)
        have hABC : 16 / d * ((m : ℝ) + 3) * ((2 : ℝ) ^ (2 ^ m)) ^ 8 *
              (((2 ^ m : ℕ) : ℝ)) ^ 2 ≤
            16 / d * (Real.logb 2 (Real.logb 2 M) + 3) * M ^ 8 * (Real.logb 2 M) ^ 2 :=
          mul_le_mul hAB hC (by positivity) (by positivity)
        linarith

/-- Remark 3 (Section 5.1, line 996): the `1 + 8 * (1 + v) / (1 - v)^2` lower bound from
`NoDistance/Away` applies to every trajectory in `NoKnowledge/Away`. -/
theorem noKnowledgeAway_cr_ge (X : RobotTrajectory) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ENNReal.ofReal (1 + 8 * (1 + v) / (1 - v) ^ 2) ≤ crNoDistanceAway X v :=
  noDistanceAway_cr_ge X hv0 hv1

/-! ### Section 5.2: `NoKnowledge/Toward` (Theorem 15) -/

/-- Core adversarial lower bound of Theorem 15 (`thm:no_knowledge_toward`): if a trajectory `X`
does not remain at the origin for all `t ≥ 0`, then there exist a valid target side `s`, initial
distance `d ≥ 1`, and speed `v > 0` such that `X` achieves ratio strictly larger than `1 + 1 / v`
on `(s, d, v)`. -/
theorem noKnowledgeToward_nonwaiting_strictly_worse {X : RobotTrajectory}
    (hne : ∃ t ≥ 0, X.pos t ≠ 0) :
    ∃ (s : Side) (d v : ℝ), 1 ≤ d ∧ 0 < v ∧
      ENNReal.ofReal (1 + 1 / v) < instanceRatio X (towardTarget s d v) := by
  have hpos_case : ∀ Y : RobotTrajectory, (∃ t₁ ≥ 0, 0 < Y.pos t₁) →
      ∃ (d v : ℝ), 1 ≤ d ∧ 0 < v ∧
        ENNReal.ofReal (1 + 1 / v) < instanceRatio Y (towardTarget .left d v) := by
    intro Y ⟨t₁, ht₁0, hYt₁⟩
    have ht₁_pos : 0 < t₁ := by
      rcases lt_or_eq_of_le ht₁0 with hlt | heq
      · exact hlt
      · rw [← heq, Y.pos_zero] at hYt₁
        exact absurd hYt₁ (lt_irrefl _)
    let S : Set ℝ := Set.Icc 0 t₁ ∩ Y.pos ⁻¹' Set.Iic 0
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁0⟩, by simp [Y.pos_zero]⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun u hu ↦ hu.1.2⟩
    have hS_closed : IsClosed S := by
      have hcont : ContinuousOn Y.pos (Set.Icc 0 t₁) :=
        Y.continuousOn.mono (fun u hu ↦ hu.1)
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set t₀ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_ge0 : 0 ≤ t₀ := ht₀_mem.1.1
    have ht₀_le : t₀ ≤ t₁ := ht₀_mem.1.2
    have hYt₀ : Y.pos t₀ ≤ 0 := ht₀_mem.2
    have ht₀_lt : t₀ < t₁ := by
      rcases lt_or_eq_of_le ht₀_le with hlt | heq
      · exact hlt
      · rw [heq] at hYt₀
        linarith
    have hgap : 0 < 1 - t₀ / t₁ := by
      have : t₀ / t₁ < 1 := (div_lt_one ht₁_pos).mpr ht₀_lt
      linarith
    set d := max 1 ((t₁ + 1) / (1 - t₀ / t₁))
    have hd1 : 1 ≤ d := le_max_left _ _
    have hd_pos : 0 < d := by linarith
    set v := d / t₁
    have hv_pos : 0 < v := div_pos hd_pos ht₁_pos
    have h1v : 0 < 1 + v := by linarith
    refine ⟨d, v, hd1, hv_pos, ?_⟩
    refine lt_instanceRatio_of_forall_eq (by positivity)
      (optimalTime_towardTarget .left hd_pos hv_pos.le) (div_pos hd_pos h1v) ?_
    intro ts hts0 heq
    simp only [towardTarget_pos, Side.sign_left, neg_one_mul] at heq
    have hts_gt : t₁ < ts := by
      by_contra hle
      push Not at hle
      have hlt_pos : -(d - v * ts) < Y.pos ts := by
        by_cases h1 : ts ≤ t₀
        · have hY_lo : -t₁ ≤ Y.pos ts := by
            linarith [neg_le_abs (Y.pos ts), Y.abs_pos_le hts0]
          have hd_ge : (t₁ + 1) / (1 - t₀ / t₁) ≤ d := le_max_right _ _
          have hmul : t₁ + 1 ≤ d * (1 - t₀ / t₁) := (div_le_iff₀ hgap).mp hd_ge
          have hvt : v * ts ≤ d * (t₀ / t₁) := by
            have : v * ts = d * (ts / t₁) := by simp only [v]; ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 ht₁_pos.le) hd_pos.le
          linarith
        · push Not at h1
          have hY_pos : 0 < Y.pos ts := by
            by_contra hnonpos
            push Not at hnonpos
            have hmem : ts ∈ S := ⟨⟨hts0, hle⟩, hnonpos⟩
            have := le_csSup hS_bdd hmem
            linarith
          have hvt : v * ts ≤ d := by
            have : v * ts = d * (ts / t₁) := by simp only [v]; ring
            rw [this]
            have : ts / t₁ ≤ 1 := (div_le_one ht₁_pos).mpr hle
            nlinarith
          linarith
      linarith
    have hlip := Y.sub_le_of_le ht₁0 hts_gt.le
    rw [heq] at hlip
    have hvt₁ : v * t₁ = d := div_mul_cancel₀ d ht₁_pos.ne'
    have hbound : Y.pos t₁ ≤ (1 + v) * (ts - t₁) := by linarith
    have hopt_val : (1 + 1 / v) * (d / (1 + v)) = t₁ := by
      simp only [v]
      field_simp
      ring
    rw [hopt_val]
    nlinarith
  obtain ⟨t₁, ht₁0, hne_val⟩ := hne
  rcases lt_or_gt_of_ne hne_val with hneg | hpos
  · obtain ⟨d, v, hd1, hv, hlt⟩ := hpos_case X.neg ⟨t₁, ht₁0, by simp; linarith⟩
    refine ⟨.right, d, v, hd1, hv, ?_⟩
    have hflip : towardTarget .left d v = (towardTarget .right d v).flip :=
      (towardTarget_flip .right d v).symm
    rwa [hflip, instanceRatio_neg_flip] at hlt
  · obtain ⟨d, v, hd1, hv, hlt⟩ := hpos_case X ⟨t₁, ht₁0, hpos⟩
    exact ⟨.left, d, v, hd1, hv, hlt⟩

/-- Theorem 15 (`thm:no_knowledge_toward`, uniqueness & optimality of waiting): the waiting
algorithm achieves `crNoDistanceToward waitingTrajectory v = 1 + 1 / v` for every `v > 0`, and
it is the unique trajectory (on `[0, ∞)`) satisfying `∀ v > 0, crNoDistanceToward X v ≤ 1 + 1 / v`.
Equivalently, every trajectory `X` satisfies
`1 ≤ ⨆ v > 0, crNoDistanceToward X v / ENNReal.ofReal (1 + 1 / v)`, with equality iff `X` waits
at the origin for all `t ≥ 0`. -/
theorem noKnowledgeToward_waiting_unique_optimal (X : RobotTrajectory) :
    (∀ v > 0, crNoDistanceToward X v ≤ ENNReal.ofReal (1 + 1 / v)) ↔
      (∀ t ≥ 0, X.pos t = 0) := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨s, d, v, hd1, hv, hlt⟩ := noKnowledgeToward_nonwaiting_strictly_worse hnot
    have hle := le_trans (le_crNoDistanceToward X s hd1 v) (hall v hv)
    exact not_lt_of_ge hle hlt
  · intro hwait v hv
    have heq : crNoDistanceToward X v = crNoDistanceToward waitingTrajectory v := by
      have hir : ∀ s d, instanceRatio X (towardTarget s d v) =
          instanceRatio waitingTrajectory (towardTarget s d v) :=
        fun s d ↦ instanceRatio_congr_on_nonneg _ (fun t ht ↦ by simp [hwait t ht])
      apply le_antisymm
      · rw [crNoDistanceToward_le_iff]
        intro s d hd
        rw [hir s d]
        exact le_crNoDistanceToward waitingTrajectory s hd v
      · rw [crNoDistanceToward_le_iff]
        intro s d hd
        rw [← hir s d]
        exact le_crNoDistanceToward X s hd v
    rw [heq, waitingTrajectory_crNoDistanceToward hv]

/-- Clarifying fixed-`v` witness for Section 5.2: at any single fixed speed `0 < v < 1 / 3`,
Algorithm 4 specialized to `v` is a single trajectory whose `NoDistance/Toward` ratio at that
specific `v` is strictly smaller than `1 + 1 / v` (at the cost of exceeding `1 + 1 / v'` at larger
speeds `v'`). -/
theorem noDistanceTowardAlg_cr_lt_waiting_of_lt_one_third {v : ℝ}
    (hv0 : 0 < v) (hv3 : v < 1 / 3) :
    crNoDistanceToward (noDistanceTowardAlg v hv0.le) v < ENNReal.ofReal (1 + 1 / v) := by
  have h1v : 0 < 1 + v := by linarith
  have hle := noDistanceTowardAlg_cr_le hv0
  have hnot : ¬ (1 / 3 ≤ v) := by linarith
  simp only [hnot, ↓reduceIte] at hle
  refine lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
  have hdiff : 8 * (1 - v) / (1 + v) ^ 2 < 1 / v := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos h1v) hv0]
    have hsq : 0 < (1 - 3 * v) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  linarith

end Papers.arxiv_2211_03686
