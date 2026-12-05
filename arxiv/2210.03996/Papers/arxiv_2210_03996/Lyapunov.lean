module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Some Tribonacci
   Conjectures", arXiv:2210.03996v1, https://arxiv.org/abs/2210.03996v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.GeomSumRoot
public import PaperLib.Data.Nat.Tribonacci
public import PaperLib.Combinatorics.Words.TribonacciWord

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sqrt-Free Pisot–Lyapunov Bounds for Tribonacci Companion-Matrix Automata

This module establishes the irrationality and exponential contraction bounds needed to show that
synchronized Tribonacci automata computing `D`, `E`, `F`, `X`, and `Y` reject every word whose
companion-state discrepancy escapes a bounded window in `ℤ × ℤ × ℤ`.

Let `r := Real.geomSumRoot 3` (`r + r ^ 2 + r ^ 3 = 1`) and `ψ := r⁻¹` (`ψ ^ 3 = ψ ^ 2 + ψ + 1`).
Using the rational-coefficient positive definite quadratic Lyapunov form
`Q(a, b) := a ^ 2 + ψ * (ψ - 1) * a * b + ψ * b ^ 2` along the companion-error sequence
`u_0 = 1`, `u_1 = 1 - ψ`, and `u_{k + 2} = T_{k + 3} - ψ * T_{k + 2}` (`k ≥ 0`), we prove the
two-term recurrence `u_{n + 2} = -(ψ - 1) * u_{n + 1} - r * u_n`, the exact contraction law
`Q(u_n, u_{n + 1}) = r ^ n`, and the uniform bound `|u_n| ≤ (5 / 4) * (3 / 4) ^ n` for all
`n : ℕ`. Separating the prefix `k < 10` via verified rational intervals in `ℚ` and bounding the
remaining tail geometrically yields uniform Pisot escape bounds for `D`, `E`, `F`, `X`, and `Y`.

## Main declarations

* `Papers.arxiv_2210_03996.tribRoot`, `Papers.arxiv_2210_03996.tribPisot`: the cubic root
  `r = Real.geomSumRoot 3` and dominant Tribonacci Pisot constant `ψ = r⁻¹`.
* `Papers.arxiv_2210_03996.tribRoot_mem_Ioo`,
  `Papers.arxiv_2210_03996.tribPisot_mem_Ioo`,
  `Papers.arxiv_2210_03996.tribRoot_tight_mem_Ioo`,
  `Papers.arxiv_2210_03996.tribPisot_tight_mem_Ioo`: decimal brackets for `r` and `ψ`.
* `Papers.arxiv_2210_03996.tribErr`, `Papers.arxiv_2210_03996.lyapunovQ`,
  `Papers.arxiv_2210_03996.abs_tribErr_le`: companion error sequence, Lyapunov contraction, and
  exponential decay `|tribErr n| ≤ (5 / 4) * (3 / 4) ^ n`.
* `Papers.arxiv_2210_03996.pisotDot`, `Papers.arxiv_2210_03996.tribValDot`,
  `Papers.arxiv_2210_03996.invTribStep`, `Papers.arxiv_2210_03996.pisotDot_tribState_le`,
  `Papers.arxiv_2210_03996.tribRoot_mul_pisotDot_tribState_len_one`,
  `Papers.arxiv_2210_03996.tribRoot_sq_mul_pisotDot_tribState_len_two`: Pisot and integer linear
  functionals, companion matrix inverse step, and `No111` tail bounds.
* `Papers.arxiv_2210_03996.pisotSlope`, `Papers.arxiv_2210_03996.phiDot`,
  `Papers.arxiv_2210_03996.unitVec`, `Papers.arxiv_2210_03996.phiDot_tribState_bounds`,
  `Papers.arxiv_2210_03996.phiDot_tribState_add_step_bounds`: shifted error decomposition and
  uniform `K = 10` rational bounds on `Φ(tribState w)` and `Φ(M tribState w + tribState w)`.

## Source correspondence

Supports the verification of the synchronized automata in Sections 2 and 3 of Jeffrey Shallit,
*Some Tribonacci Conjectures*, `arXiv:2210.03996v1` (2022-10-08).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_03996

/-! ### 1. Cubic root, Pisot constant, and polynomial identities -/

/-- The unique positive real root `r` of `r + r ^ 2 + r ^ 3 = 1` (`Real.geomSumRoot 3`). -/
noncomputable def tribRoot : ℝ :=
  Real.geomSumRoot 3

/-- Definitional expansion of `tribRoot`. -/
theorem tribRoot_def : tribRoot = Real.geomSumRoot 3 := rfl

/-- The Tribonacci Pisot constant `ψ := (Real.geomSumRoot 3)⁻¹`. -/
noncomputable def tribPisot : ℝ :=
  tribRoot⁻¹

/-- Definitional expansion of `tribPisot`. -/
theorem tribPisot_def : tribPisot = tribRoot⁻¹ := rfl

/-- Positivity of `tribRoot`. -/
theorem tribRoot_pos : 0 < tribRoot :=
  Real.geomSumRoot_pos (by decide)

/-- Nonzero witness for `tribRoot`. -/
theorem tribRoot_ne_zero : tribRoot ≠ 0 :=
  tribRoot_pos.ne'

/-- Positivity of `tribPisot`. -/
theorem tribPisot_pos : 0 < tribPisot :=
  inv_pos.mpr tribRoot_pos

/-- Nonzero witness for `tribPisot`. -/
theorem tribPisot_ne_zero : tribPisot ≠ 0 :=
  tribPisot_pos.ne'

/-- Reciprocal identity `tribPisot * tribRoot = 1`. -/
@[simp]
theorem tribPisot_mul_tribRoot : tribPisot * tribRoot = 1 :=
  inv_mul_cancel₀ tribRoot_ne_zero

/-- Reciprocal identity `tribRoot * tribPisot = 1`. -/
@[simp]
theorem tribRoot_mul_tribPisot : tribRoot * tribPisot = 1 :=
  mul_inv_cancel₀ tribRoot_ne_zero

/-- Cubic identity `tribRoot + tribRoot ^ 2 + tribRoot ^ 3 = 1`. -/
theorem tribRoot_add_sq_add_cube : tribRoot + tribRoot ^ 2 + tribRoot ^ 3 = 1 := by
  have h := Real.geomSum_geomSumRoot (n := 3) (by decide)
  rw [Real.geomSum_succ, Real.geomSum_succ, Real.geomSum_one] at h
  exact h

/-- Characteristic polynomial identity `tribPisot ^ 3 = tribPisot ^ 2 + tribPisot + 1`. -/
theorem tribPisot_cube : tribPisot ^ 3 = tribPisot ^ 2 + tribPisot + 1 := by
  have h := Real.inv_geomSumRoot_pow_eq_sum (n := 3) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    at h
  simpa only [tribPisot_def, tribRoot_def, zero_add, pow_zero, pow_one] using h.trans (by ring)

/-- Reduction `tribPisot = 1 + tribRoot + tribRoot ^ 2`. -/
theorem tribPisot_eq_one_add_root_add_sq : tribPisot = 1 + tribRoot + tribRoot ^ 2 := by
  have hc := tribRoot_add_sq_add_cube
  have hr := tribRoot_mul_tribPisot
  calc
    tribPisot = tribPisot * (tribRoot + tribRoot ^ 2 + tribRoot ^ 3) := by rw [hc, mul_one]
    _ = (tribRoot * tribPisot) * (1 + tribRoot + tribRoot ^ 2) := by ring
    _ = 1 + tribRoot + tribRoot ^ 2 := by rw [hr, one_mul]

/-- Reduction `tribPisot ^ 2 = 2 + 2 * tribRoot + tribRoot ^ 2`. -/
theorem tribPisot_sq_eq : tribPisot ^ 2 = 2 + 2 * tribRoot + tribRoot ^ 2 := by
  have hp := tribPisot_eq_one_add_root_add_sq
  have hr := tribRoot_mul_tribPisot
  calc
    tribPisot ^ 2 = tribPisot * tribPisot := pow_two _
    _ = tribPisot * (1 + tribRoot + tribRoot ^ 2) := by rw [hp]
    _ = tribPisot + (tribRoot * tribPisot) * (1 + tribRoot) := by ring
    _ = (1 + tribRoot + tribRoot ^ 2) + 1 * (1 + tribRoot) := by rw [hr]; linarith [hp]
    _ = 2 + 2 * tribRoot + tribRoot ^ 2 := by ring

/-- Tight decimal bracket `(5436 / 10000 : ℝ) < tribRoot ∧ tribRoot < (5437 / 10000 : ℝ)`. -/
theorem tribRoot_mem_Ioo :
    (5436 / 10000 : ℝ) < tribRoot ∧ tribRoot < (5437 / 10000 : ℝ) := by
  constructor
  · refine (Real.geomSum_lt_one_iff (by decide) (by norm_num)).mp ?_
    rw [Real.geomSum_succ, Real.geomSum_succ, Real.geomSum_one]
    norm_num
  · refine (Real.one_lt_geomSum_iff (by decide) (by norm_num)).mp ?_
    rw [Real.geomSum_succ, Real.geomSum_succ, Real.geomSum_one]
    norm_num

/-- Sharp six-digit rational bracket for `tribRoot`. -/
theorem tribRoot_tight_mem_Ioo :
    (543689 / 1000000 : ℝ) < tribRoot ∧ tribRoot < (543690 / 1000000 : ℝ) := by
  constructor
  · refine (Real.geomSum_lt_one_iff (by decide) (by norm_num)).mp ?_
    rw [Real.geomSum_succ, Real.geomSum_succ, Real.geomSum_one]
    norm_num
  · refine (Real.one_lt_geomSum_iff (by decide) (by norm_num)).mp ?_
    rw [Real.geomSum_succ, Real.geomSum_succ, Real.geomSum_one]
    norm_num

/-- Sharp upper bound `tribRoot < 9 / 16` used in Lyapunov contraction. -/
theorem tribRoot_lt_nine_sixteenths : tribRoot < (9 / 16 : ℝ) :=
  lt_trans tribRoot_mem_Ioo.2 (by norm_num)

/-- Tight rational bracket `(18392 / 10000 : ℝ) < tribPisot ∧ tribPisot < (18396 / 10000 : ℝ)`. -/
theorem tribPisot_mem_Ioo :
    (18392 / 10000 : ℝ) < tribPisot ∧ tribPisot < (18396 / 10000 : ℝ) := by
  have ⟨hl, hu⟩ := tribRoot_mem_Ioo
  have hp := tribPisot_pos
  have hr := tribRoot_mul_tribPisot
  have h1 : (5436 / 10000 : ℝ) * tribPisot < 1 := by nlinarith
  have h2 : 1 < (5437 / 10000 : ℝ) * tribPisot := by nlinarith
  constructor <;> linarith

/-- Sharp five-digit rational bracket for `tribPisot`. -/
theorem tribPisot_tight_mem_Ioo :
    (183928 / 100000 : ℝ) < tribPisot ∧ tribPisot < (183929 / 100000 : ℝ) := by
  have ⟨hl, hu⟩ := tribRoot_tight_mem_Ioo
  have hp := tribPisot_pos
  have hr := tribRoot_mul_tribPisot
  have h1 : (543689 / 1000000 : ℝ) * tribPisot < 1 := by nlinarith
  have h2 : 1 < (543690 / 1000000 : ℝ) * tribPisot := by nlinarith
  constructor <;> linarith

/-- Tight rational bracket
`(33826 / 10000 : ℝ) < tribPisot ^ 2 ∧ tribPisot ^ 2 < (33842 / 10000 : ℝ)`. -/
theorem tribPisot_sq_mem_Ioo :
    (33826 / 10000 : ℝ) < tribPisot ^ 2 ∧ tribPisot ^ 2 < (33842 / 10000 : ℝ) := by
  have ⟨hl, hu⟩ := tribPisot_mem_Ioo
  constructor <;> nlinarith

/-! ### 2. Companion error sequence and sqrt-free quadratic Lyapunov form -/

/-- Shifted Tribonacci companion error sequence indexed by `n : ℕ`:
`tribErr 0 = 1`, `tribErr 1 = 1 - ψ`, and `tribErr (k + 2) = T_{k + 3} - ψ * T_{k + 2}`
for `k ≥ 0`. -/
noncomputable def tribErr : ℕ → ℝ
  | 0 => 1
  | 1 => 1 - tribPisot
  | k + 2 => (Nat.trib (k + 3) : ℝ) - tribPisot * (Nat.trib (k + 2) : ℝ)

@[simp] theorem tribErr_zero : tribErr 0 = 1 := rfl
@[simp] theorem tribErr_one : tribErr 1 = 1 - tribPisot := rfl

/-- Formula for `tribErr (k + 2)`. -/
theorem tribErr_add_two (k : ℕ) :
    tribErr (k + 2) = (Nat.trib (k + 3) : ℝ) - tribPisot * (Nat.trib (k + 2) : ℝ) := rfl

/-- Initial value `tribErr 2 = 2 - tribPisot`. -/
theorem tribErr_two : tribErr 2 = 2 - tribPisot := by
  rw [tribErr_add_two, Nat.trib_three, Nat.trib_two]
  push_cast
  ring

/-- Initial value `tribErr 3 = 4 - 2 * tribPisot`. -/
theorem tribErr_three : tribErr 3 = 4 - 2 * tribPisot := by
  rw [tribErr_add_two, Nat.trib_four, Nat.trib_three]
  push_cast
  ring

/-- Third-order recurrence `tribErr (n + 3) = tribErr (n + 2) + tribErr (n + 1) + tribErr n`. -/
theorem tribErr_recurrence (n : ℕ) :
    tribErr (n + 3) = tribErr (n + 2) + tribErr (n + 1) + tribErr n := by
  rcases n with _ | _ | k
  · rw [tribErr_zero, tribErr_one, tribErr_two, tribErr_three]; ring
  · rw [tribErr_one, tribErr_two, tribErr_three, tribErr_add_two, Nat.trib_five, Nat.trib_four]
    push_cast
    ring
  · change (Nat.trib (k + 6) : ℝ) - tribPisot * Nat.trib (k + 5) =
      (Nat.trib (k + 5) - tribPisot * Nat.trib (k + 4)) +
        (Nat.trib (k + 4) - tribPisot * Nat.trib (k + 3)) +
        (Nat.trib (k + 3) - tribPisot * Nat.trib (k + 2))
    have h3 : (Nat.trib (k + 6) : ℝ) =
        Nat.trib (k + 5) + Nat.trib (k + 4) + Nat.trib (k + 3) := by
      exact_mod_cast Nat.trib_add_three (k + 3)
    have h1 : (Nat.trib (k + 5) : ℝ) =
        Nat.trib (k + 4) + Nat.trib (k + 3) + Nat.trib (k + 2) := by
      exact_mod_cast Nat.trib_add_three (k + 2)
    rw [h3, h1]
    ring

/-- Annihilating two-term recurrence:
`tribErr (n + 2) = -(ψ - 1) * tribErr (n + 1) - r * tribErr n`. -/
theorem tribErr_two_term (n : ℕ) :
    tribErr (n + 2) = -(tribPisot - 1) * tribErr (n + 1) - tribRoot * tribErr n := by
  induction n with
  | zero =>
    rw [tribErr_zero, tribErr_one, tribErr_two]
    have hp := tribPisot_sq_eq
    have hq := tribPisot_eq_one_add_root_add_sq
    linear_combination -hp + hq
  | succ n ih =>
    have hrec := tribErr_recurrence n
    have hp := tribPisot_sq_eq
    have hq := tribPisot_eq_one_add_root_add_sq
    have hr := tribRoot_mul_tribPisot
    have hsq : tribPisot ^ 2 - tribPisot - tribRoot - 1 = 0 := by linear_combination hp - hq
    linear_combination hrec + tribPisot * ih - tribErr (n + 1) * hsq - tribErr n * hr

/-- Sqrt-free quadratic Lyapunov form `Q(a, b) := a^2 + ψ(ψ - 1)ab + ψb^2`. -/
noncomputable def lyapunovQ (a b : ℝ) : ℝ :=
  a ^ 2 + tribPisot * (tribPisot - 1) * a * b + tribPisot * b ^ 2

/-- Definitional expansion of `lyapunovQ`. -/
theorem lyapunovQ_def (a b : ℝ) :
    lyapunovQ a b = a ^ 2 + tribPisot * (tribPisot - 1) * a * b + tribPisot * b ^ 2 := rfl

/-- Positivity of `lyapunovQ`: `(16 / 25 : ℝ) * a ^ 2 ≤ lyapunovQ a b`. -/
theorem sixteen_twentyfifths_sq_le_lyapunovQ (a b : ℝ) :
    (16 / 25 : ℝ) * a ^ 2 ≤ lyapunovQ a b := by
  have ⟨hl, hu⟩ := tribPisot_mem_Ioo
  have hp : (0 : ℝ) < tribPisot := tribPisot_pos
  have hsq : 0 ≤ tribPisot * (b + (tribPisot - 1) * a / 2) ^ 2 :=
    mul_nonneg hp.le (sq_nonneg _)
  have hquad : (16 / 25 : ℝ) ≤ 1 - tribPisot * (tribPisot - 1) ^ 2 / 4 := by
    have hb1 : (tribPisot - 1) ^ 2 ≤ ((18396 - 10000) / 10000 : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ tribPisot - 1 := by linarith
      nlinarith
    have hb2 : tribPisot * (tribPisot - 1) ^ 2 ≤ (18396 / 10000 : ℝ) *
        ((8396 / 10000 : ℝ) ^ 2) := by
      have h0 : 0 ≤ (tribPisot - 1) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  have hid : lyapunovQ a b =
      tribPisot * (b + (tribPisot - 1) * a / 2) ^ 2 +
        (1 - tribPisot * (tribPisot - 1) ^ 2 / 4) * a ^ 2 := by
    rw [lyapunovQ_def]
    ring
  rw [hid]
  nlinarith [sq_nonneg a]

/-- Exact base value `lyapunovQ (tribErr 0) (tribErr 1) = 1`. -/
theorem lyapunovQ_zero : lyapunovQ (tribErr 0) (tribErr 1) = 1 := by
  rw [lyapunovQ_def, tribErr_zero, tribErr_one]
  ring

private lemma lyapunovQ_step (a b c : ℝ) (hc : c = -(tribPisot - 1) * b - tribRoot * a) :
    lyapunovQ b c = tribRoot * lyapunovQ a b := by
  rw [lyapunovQ_def, lyapunovQ_def, hc]
  have hr : tribPisot * tribRoot = 1 := tribPisot_mul_tribRoot
  have h1 : tribPisot * tribRoot * ((tribPisot - 1) * a * b) = (tribPisot - 1) * a * b := by
    rw [hr, one_mul]
  have h2 : tribPisot * tribRoot * (tribRoot * a ^ 2) = tribRoot * a ^ 2 := by
    rw [hr, one_mul]
  have h3 : tribRoot * tribPisot * b ^ 2 = b ^ 2 := by
    rw [tribRoot_mul_tribPisot, one_mul]
  have h4 : tribRoot * tribPisot * ((tribPisot - 1) * a * b) = (tribPisot - 1) * a * b := by
    rw [tribRoot_mul_tribPisot, one_mul]
  calc
    b ^ 2 + tribPisot * (tribPisot - 1) * b * (-(tribPisot - 1) * b - tribRoot * a) +
        tribPisot * (-(tribPisot - 1) * b - tribRoot * a) ^ 2
        = b ^ 2 + (tribPisot * tribRoot * ((tribPisot - 1) * a * b)) +
            (tribPisot * tribRoot * (tribRoot * a ^ 2)) := by ring
    _ = b ^ 2 + (tribPisot - 1) * a * b + tribRoot * a ^ 2 := by rw [h1, h2]
    _ = (tribRoot * tribPisot * b ^ 2) + (tribRoot * tribPisot * ((tribPisot - 1) * a * b)) +
          tribRoot * a ^ 2 := by rw [h3, h4]
    _ = tribRoot * (a ^ 2 + tribPisot * (tribPisot - 1) * a * b + tribPisot * b ^ 2) := by ring

/-- Exact Lyapunov contraction `lyapunovQ (tribErr n) (tribErr (n + 1)) = tribRoot ^ n`. -/
theorem lyapunovQ_tribErr (n : ℕ) :
    lyapunovQ (tribErr n) (tribErr (n + 1)) = tribRoot ^ n := by
  induction n with
  | zero => simpa using lyapunovQ_zero
  | succ n ih =>
    rw [lyapunovQ_step (tribErr n) (tribErr (n + 1)) (tribErr (n + 2)) (tribErr_two_term n), ih,
      pow_succ']

/-- Exponential decay bound `|tribErr n| ≤ (5 / 4 : ℝ) * (3 / 4) ^ n` for all `n : ℕ`. -/
theorem abs_tribErr_le (n : ℕ) :
    |tribErr n| ≤ (5 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
  have hQ : (16 / 25 : ℝ) * tribErr n ^ 2 ≤ tribRoot ^ n := by
    rw [← lyapunovQ_tribErr n]
    exact sixteen_twentyfifths_sq_le_lyapunovQ (tribErr n) (tribErr (n + 1))
  have hrpow : tribRoot ^ n ≤ (9 / 16 : ℝ) ^ n :=
    pow_le_pow_left₀ tribRoot_pos.le tribRoot_lt_nine_sixteenths.le n
  have hsq : tribErr n ^ 2 ≤ ((5 / 4 : ℝ) * (3 / 4 : ℝ) ^ n) ^ 2 := by
    have h916 : ((3 / 4 : ℝ) ^ n) ^ 2 = (9 / 16 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    nlinarith
  have hpos : (0 : ℝ) ≤ (5 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by positivity
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hpos)

/-! ### 3. Pisot linear form, companion decomposition, and No111 tail bounds -/

/-- Dominant left-eigenvector linear functional `P(s) = ψ ^ 2 * s₀ + ψ * s₁ + s₂` on
`ℤ × ℤ × ℤ`. -/
noncomputable def pisotDot (s : ℤ × ℤ × ℤ) : ℝ :=
  tribPisot ^ 2 * s.1 + tribPisot * s.2.1 + s.2.2

/-- Definitional expansion of `pisotDot`. -/
theorem pisotDot_def (s : ℤ × ℤ × ℤ) :
    pisotDot s = tribPisot ^ 2 * s.1 + tribPisot * s.2.1 + s.2.2 := rfl

/-- Integer value functional `N(s) = 2 * s₀ + s₁ + s₂` on `ℤ × ℤ × ℤ`. -/
def tribValDot (s : ℤ × ℤ × ℤ) : ℤ :=
  2 * s.1 + s.2.1 + s.2.2

/-- Definitional expansion of `tribValDot`. -/
theorem tribValDot_def (s : ℤ × ℤ × ℤ) : tribValDot s = 2 * s.1 + s.2.1 + s.2.2 := rfl

@[simp] theorem pisotDot_zero : pisotDot (0, 0, 0) = 0 := by
  simp [pisotDot_def]

@[simp] theorem tribValDot_zero : tribValDot (0, 0, 0) = 0 := rfl

/-- Additivity of `pisotDot` on `ℤ × ℤ × ℤ`. -/
theorem pisotDot_add (s t : ℤ × ℤ × ℤ) : pisotDot (s + t) = pisotDot s + pisotDot t := by
  simp only [pisotDot_def, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

/-- Negation law for `pisotDot`. -/
theorem pisotDot_neg (s : ℤ × ℤ × ℤ) : pisotDot (-s) = -pisotDot s := by
  simp only [pisotDot_def, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

/-- Subtraction law for `pisotDot`. -/
theorem pisotDot_sub (s t : ℤ × ℤ × ℤ) : pisotDot (s - t) = pisotDot s - pisotDot t := by
  rw [sub_eq_add_neg, pisotDot_add, pisotDot_neg, sub_eq_add_neg]

/-- Additivity of `tribValDot` on `ℤ × ℤ × ℤ`. -/
theorem tribValDot_add (s t : ℤ × ℤ × ℤ) :
    tribValDot (s + t) = tribValDot s + tribValDot t := by
  simp only [tribValDot_def, Prod.fst_add, Prod.snd_add]
  omega

/-- Subtraction law for `tribValDot`. -/
theorem tribValDot_sub (s t : ℤ × ℤ × ℤ) :
    tribValDot (s - t) = tribValDot s - tribValDot t := by
  simp only [tribValDot_def, Prod.fst_sub, Prod.snd_sub]
  omega

/-- Left-eigenvector law `P(tribStep s false) = tribPisot * P(s)`. -/
theorem pisotDot_tribStep_false (s : ℤ × ℤ × ℤ) :
    pisotDot (List.tribStep s false) = tribPisot * pisotDot s := by
  simp only [pisotDot_def, List.tribStep_def, Bool.false_eq_true, ↓reduceIte, add_zero,
    Int.cast_add]
  have hc := tribPisot_cube
  linear_combination -(s.1 : ℝ) * hc

/-- Affine step law `P(tribStep s true) = tribPisot * P(s) + tribPisot`. -/
theorem pisotDot_tribStep_true (s : ℤ × ℤ × ℤ) :
    pisotDot (List.tribStep s true) = tribPisot * pisotDot s + tribPisot := by
  simp only [pisotDot_def, List.tribStep_def, ↓reduceIte, Int.cast_add, Int.cast_one]
  have hc := tribPisot_cube
  linear_combination -(s.1 : ℝ) * hc

/-- Exact `false`-step recurrence for `pisotDot` under `b : Bool`. -/
theorem pisotDot_tribStep (s : ℤ × ℤ × ℤ) (b : Bool) :
    pisotDot (List.tribStep s b) = tribPisot * pisotDot s + if b then tribPisot else 0 := by
  cases b
  · simpa using pisotDot_tribStep_false s
  · simpa using pisotDot_tribStep_true s

/-- Iterated `false`-step law `P(M^k s) = ψ^k * P(s)`. -/
theorem pisotDot_iterate_tribStep_false (k : ℕ) (s : ℤ × ℤ × ℤ) :
    pisotDot ((fun v ↦ List.tribStep v false)^[k] s) = tribPisot ^ k * pisotDot s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pisotDot_tribStep_false, ih, pow_succ]
    ring

/-- Integer inverse companion matrix step `M⁻¹(s₀, s₁, s₂) = (s₂, s₀ - s₂, s₁ - s₂)`. -/
def invTribStep (s : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (s.2.2, s.1 - s.2.2, s.2.1 - s.2.2)

/-- Definitional expansion of `invTribStep`. -/
theorem invTribStep_def (s : ℤ × ℤ × ℤ) :
    invTribStep s = (s.2.2, s.1 - s.2.2, s.2.1 - s.2.2) := rfl

/-- Left inverse identity `invTribStep (tribStep s false) = s`. -/
@[simp]
theorem invTribStep_tribStep_false (s : ℤ × ℤ × ℤ) :
    invTribStep (List.tribStep s false) = s := by
  simp only [invTribStep_def, List.tribStep_def, Bool.false_eq_true, ↓reduceIte, add_zero]
  exact Prod.ext rfl (Prod.ext (by ring) (by ring))

/-- Right inverse identity `tribStep (invTribStep s) false = s`. -/
@[simp]
theorem tribStep_invTribStep_false (s : ℤ × ℤ × ℤ) :
    List.tribStep (invTribStep s) false = s := by
  simp only [invTribStep_def, List.tribStep_def, Bool.false_eq_true, ↓reduceIte, add_zero]
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

/-- Additivity of `invTribStep`. -/
theorem invTribStep_add (s t : ℤ × ℤ × ℤ) :
    invTribStep (s + t) = invTribStep s + invTribStep t := by
  simp only [invTribStep_def, Prod.fst_add, Prod.snd_add]
  exact Prod.ext rfl (Prod.ext (by change s.1 + t.1 - (s.2.2 + t.2.2) =
    (s.1 - s.2.2) + (t.1 - t.2.2); ring)
    (by change s.2.1 + t.2.1 - (s.2.2 + t.2.2) = (s.2.1 - s.2.2) + (t.2.1 - t.2.2); ring))

/-- Subtraction compatibility of `invTribStep`. -/
theorem invTribStep_sub (s t : ℤ × ℤ × ℤ) :
    invTribStep (s - t) = invTribStep s - invTribStep t := by
  simp only [invTribStep_def, Prod.fst_sub, Prod.snd_sub]
  exact Prod.ext rfl (Prod.ext (by change s.1 - t.1 - (s.2.2 - t.2.2) =
    (s.1 - s.2.2) - (t.1 - t.2.2); ring)
    (by change s.2.1 - t.2.1 - (s.2.2 - t.2.2) = (s.2.1 - s.2.2) - (t.2.1 - t.2.2); ring))

/-- Eigenvalue action of `invTribStep`: `P(M⁻¹ s) = r * P(s)`. -/
theorem pisotDot_invTribStep (s : ℤ × ℤ × ℤ) :
    pisotDot (invTribStep s) = tribRoot * pisotDot s := by
  have h := pisotDot_tribStep_false (invTribStep s)
  rw [tribStep_invTribStep_false] at h
  have hr := tribRoot_mul_tribPisot
  calc
    pisotDot (invTribStep s) = (tribRoot * tribPisot) * pisotDot (invTribStep s) := by
      rw [hr, one_mul]
    _ = tribRoot * (tribPisot * pisotDot (invTribStep s)) := mul_assoc _ _ _
    _ = tribRoot * pisotDot s := by rw [← h]

/-- Nonnegativity of `pisotDot (List.tribState w)` on every word `w`. -/
theorem pisotDot_tribState_nonneg (w : List Bool) : 0 ≤ pisotDot (List.tribState w) := by
  obtain ⟨h1, h2, h3⟩ := List.tribState_nonneg w
  rw [pisotDot_def]
  have hp := tribPisot_pos.le
  positivity

/-- Folding `List.tribStep · false` over `k` `false` bits equals `k`-fold iteration. -/
theorem foldl_tribStep_false_eq_iterate (k : ℕ) (s : ℤ × ℤ × ℤ) :
    (List.replicate k false).foldl List.tribStep s = (fun v ↦ List.tribStep v false)^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons, Function.iterate_succ_apply]
    exact ih (List.tribStep s false)

/-- Exact weighted tail bound `0 ≤ r ^ w.length * P(tribState w) ≤ tribPisot` for every
`No111` word `w`. -/
theorem pisotDot_tribState_le :
    ∀ {w : List Bool}, w.No111 →
      0 ≤ tribRoot ^ w.length * pisotDot (List.tribState w) ∧
        tribRoot ^ w.length * pisotDot (List.tribState w) ≤ tribPisot
  | w, hw => by
    have hnonneg : 0 ≤ tribRoot ^ w.length * pisotDot (List.tribState w) :=
      mul_nonneg (pow_nonneg tribRoot_pos.le _) (pisotDot_tribState_nonneg w)
    refine ⟨hnonneg, ?_⟩
    match w with
    | [] =>
      simp only [List.length_nil, pow_zero, List.tribState_nil, pisotDot_zero, mul_zero]
      exact tribPisot_pos.le
    | false :: u =>
      have hu := (pisotDot_tribState_le hw.of_cons).2
      rw [List.length_cons, List.tribState_false_cons, pow_succ', mul_assoc]
      have h1 : tribRoot * tribPisot = 1 := tribRoot_mul_tribPisot
      have h2 : (1 : ℝ) ≤ tribPisot := by linarith [tribPisot_mem_Ioo.1]
      nlinarith [tribRoot_pos]
    | [true] =>
      have h1 : List.tribState [true] = (0, 1, 0) := by decide
      rw [h1]
      simp [pisotDot_def]
      linarith [tribPisot_mem_Ioo.1]
    | true :: false :: u =>
      have hu := (pisotDot_tribState_le ((List.no111_cons_true_false u).mp hw)).2
      have hsplit : true :: false :: u = [true, false] ++ u := rfl
      rw [hsplit, List.tribState_append]
      have hbase : List.tribState [true, false] = (1, 0, 0) := by decide
      have hrep : ([true, false] ++ List.replicate u.length false).tribState =
          (fun v ↦ List.tribStep v false)^[u.length] (1, 0, 0) := by
        rw [List.tribState_def, List.foldl_append, ← List.tribState_def, hbase,
          foldl_tribStep_false_eq_iterate]
      rw [pisotDot_add, hrep, pisotDot_iterate_tribStep_false]
      have hp1 : pisotDot (1, 0, 0) = tribPisot ^ 2 := by
        simp [pisotDot_def]
      rw [hp1, List.length_append, show ([true, false] : List Bool).length = 2 from rfl,
        add_comm 2 u.length, pow_add, mul_add]
      have hre : tribRoot ^ u.length * tribRoot ^ 2 * (tribPisot ^ u.length * tribPisot ^ 2) =
          1 := by
        have hrp : tribRoot * tribPisot = 1 := tribRoot_mul_tribPisot
        have hpow : tribRoot ^ u.length * tribPisot ^ u.length = 1 := by
          rw [← mul_pow, hrp, one_pow]
        calc
          tribRoot ^ u.length * tribRoot ^ 2 * (tribPisot ^ u.length * tribPisot ^ 2)
              = (tribRoot ^ u.length * tribPisot ^ u.length) * (tribRoot * tribPisot) ^ 2 := by
                  ring
          _ = 1 := by rw [hpow, hrp]; ring
      rw [hre]
      have htail : tribRoot ^ u.length * tribRoot ^ 2 * pisotDot (List.tribState u) ≤
          tribRoot ^ 2 * tribPisot := by
        have hpos2 : 0 ≤ tribRoot ^ 2 := pow_nonneg tribRoot_pos.le 2
        nlinarith
      have hid : 1 + tribRoot ^ 2 * tribPisot = tribPisot - tribRoot ^ 2 := by
        have hp := tribPisot_eq_one_add_root_add_sq
        have hrp : tribRoot * tribPisot = 1 := tribRoot_mul_tribPisot
        have h1r : tribRoot ^ 2 * tribPisot = tribRoot := by
          calc tribRoot ^ 2 * tribPisot = tribRoot * (tribRoot * tribPisot) := by ring
            _ = tribRoot := by rw [hrp, mul_one]
        rw [h1r]
        linarith [hp]
      have hsq : 0 ≤ tribRoot ^ 2 := sq_nonneg _
      linarith
    | [true, true] =>
      have h2 : List.tribState [true, true] = (1, 1, 0) := by decide
      rw [h2]
      simp only [List.length_cons, List.length_nil, zero_add, pisotDot_def, Int.cast_one,
        Int.cast_zero, mul_one, add_zero]
      have h1 : tribRoot ^ 2 * (tribPisot ^ 2 + tribPisot) = 1 + tribRoot := by
        have hrp : tribRoot * tribPisot = 1 := tribRoot_mul_tribPisot
        calc
          tribRoot ^ 2 * (tribPisot ^ 2 + tribPisot)
              = (tribRoot * tribPisot) ^ 2 + tribRoot * (tribRoot * tribPisot) := by ring
          _ = 1 + tribRoot := by rw [hrp]; ring
      rw [h1]
      have hp := tribPisot_eq_one_add_root_add_sq
      have hpos2 : 0 ≤ tribRoot ^ 2 := pow_nonneg tribRoot_pos.le 2
      linarith
    | true :: true :: false :: u =>
      have hu := (pisotDot_tribState_le ((List.no111_cons_true_true_false u).mp hw)).2
      have hsplit : true :: true :: false :: u = [true, true, false] ++ u := rfl
      rw [hsplit, List.tribState_append]
      have hbase : List.tribState [true, true, false] = (2, 1, 1) := by decide
      have hrep : ([true, true, false] ++ List.replicate u.length false).tribState =
          (fun v ↦ List.tribStep v false)^[u.length] (2, 1, 1) := by
        rw [List.tribState_def, List.foldl_append, ← List.tribState_def, hbase,
          foldl_tribStep_false_eq_iterate]
      rw [pisotDot_add, hrep, pisotDot_iterate_tribStep_false]
      have hp1 : pisotDot (2, 1, 1) = 2 * tribPisot ^ 2 + tribPisot + 1 := by
        simp only [pisotDot_def, Int.cast_ofNat, Int.cast_one]
        ring
      rw [hp1, List.length_append, show ([true, true, false] : List Bool).length = 3 from rfl,
        add_comm 3 u.length, pow_add, mul_add]
      have hinv : tribRoot ^ u.length * tribRoot ^ 3 * (tribPisot ^ u.length *
          (2 * tribPisot ^ 2 + tribPisot + 1)) = 1 + tribRoot := by
        have hrp : tribRoot * tribPisot = 1 := tribRoot_mul_tribPisot
        have hc := tribRoot_add_sq_add_cube
        have hpow : tribRoot ^ u.length * tribPisot ^ u.length = 1 := by
          rw [← mul_pow, hrp, one_pow]
        calc
          tribRoot ^ u.length * tribRoot ^ 3 * (tribPisot ^ u.length *
              (2 * tribPisot ^ 2 + tribPisot + 1))
              = (tribRoot ^ u.length * tribPisot ^ u.length) *
                  (2 * tribRoot * (tribRoot * tribPisot) ^ 2 +
                    tribRoot ^ 2 * (tribRoot * tribPisot) + tribRoot ^ 3) := by ring
          _ = 2 * tribRoot + tribRoot ^ 2 + tribRoot ^ 3 := by rw [hpow, hrp]; ring
          _ = 1 + tribRoot := by linear_combination hc
      rw [hinv]
      have htail : tribRoot ^ u.length * tribRoot ^ 3 * pisotDot (List.tribState u) ≤
          tribRoot ^ 3 * tribPisot := by
        have hpos3 : 0 ≤ tribRoot ^ 3 := pow_nonneg tribRoot_pos.le 3
        nlinarith
      have hid : 1 + tribRoot + tribRoot ^ 3 * tribPisot = tribPisot := by
        have hp := tribPisot_eq_one_add_root_add_sq
        have hrp : tribRoot * tribPisot = 1 := tribRoot_mul_tribPisot
        linear_combination -hp + tribRoot ^ 2 * hrp
      linarith
    | true :: true :: true :: u =>
      exact absurd hw (List.no111_cons_true_true_true u)
termination_by w => w.length

/-- Sharp length-1 bound for `tribRoot * P(tribState v) ≤ 1`. -/
theorem tribRoot_mul_pisotDot_tribState_len_one {v : List Bool} (hv : v.length = 1) :
    tribRoot * pisotDot (List.tribState v) ≤ 1 := by
  rcases List.length_eq_one_iff.mp hv with ⟨b, rfl⟩
  cases b
  · have h0 : List.tribState [false] = (0, 0, 0) := by decide
    simp [h0]
  · have h1 : List.tribState [true] = (0, 1, 0) := by decide
    simp [h1, pisotDot_def]

/-- Sharp length-2 bound for `tribRoot ^ 2 * P(tribState v) ≤ 1 + tribRoot`. -/
theorem tribRoot_sq_mul_pisotDot_tribState_len_two {v : List Bool} (hv : v.length = 2) :
    tribRoot ^ 2 * pisotDot (List.tribState v) ≤ 1 + tribRoot := by
  match v, hv with
  | [b₁, b₂], _ =>
    cases b₁ <;> cases b₂
    · have h : List.tribState [false, false] = (0, 0, 0) := by decide
      simp only [h, pisotDot_zero, mul_zero]
      linarith [tribRoot_pos]
    · have h : List.tribState [false, true] = (0, 1, 0) := by decide
      simp only [h, pisotDot_def, Int.cast_zero, Int.cast_one, mul_zero, zero_add, mul_one,
        add_zero]
      have hr := tribRoot_mul_tribPisot
      have hpow : tribRoot ^ 2 * tribPisot = tribRoot := by
        calc tribRoot ^ 2 * tribPisot = tribRoot * (tribRoot * tribPisot) := by ring
          _ = tribRoot := by rw [hr, mul_one]
      rw [hpow]
      linarith
    · have h : List.tribState [true, false] = (1, 0, 0) := by decide
      simp only [h, pisotDot_def, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero]
      have hr := tribRoot_mul_tribPisot
      have h2 : tribRoot ^ 2 * tribPisot ^ 2 = 1 := by
        calc tribRoot ^ 2 * tribPisot ^ 2 = (tribRoot * tribPisot) ^ 2 := by ring
          _ = 1 := by rw [hr]; ring
      rw [h2]
      linarith [tribRoot_pos]
    · have h : List.tribState [true, true] = (1, 1, 0) := by decide
      simp only [h, pisotDot_def, Int.cast_one, Int.cast_zero, mul_one, add_zero]
      have hr := tribRoot_mul_tribPisot
      calc
        tribRoot ^ 2 * (tribPisot ^ 2 + tribPisot)
            = (tribRoot * tribPisot) ^ 2 + tribRoot * (tribRoot * tribPisot) := by ring
        _ = 1 + tribRoot := by rw [hr]; ring
        _ ≤ 1 + tribRoot := le_rfl

/-! ### 4. Error decomposition on `No111` words and `K = 10` rational bounds -/

/-- Auxiliary shifted Pisot slope constant `c := 2 - tribRoot + tribRoot ^ 3`. -/
noncomputable def pisotSlope : ℝ :=
  2 - tribRoot + tribRoot ^ 3

/-- Definitional expansion of `pisotSlope`. -/
theorem pisotSlope_def : pisotSlope = 2 - tribRoot + tribRoot ^ 3 := rfl

/-- Shifted error functional `Φ(s) := P(s) - pisotSlope * N(s)` on `ℤ × ℤ × ℤ`. -/
noncomputable def phiDot (s : ℤ × ℤ × ℤ) : ℝ :=
  pisotDot s - pisotSlope * tribValDot s

/-- Definitional expansion of `phiDot`. -/
theorem phiDot_def (s : ℤ × ℤ × ℤ) : phiDot s = pisotDot s - pisotSlope * tribValDot s := rfl

@[simp] theorem phiDot_zero : phiDot (0 : ℤ × ℤ × ℤ) = 0 := by
  change pisotDot (0, 0, 0) - pisotSlope * (tribValDot (0, 0, 0) : ℤ) = 0
  simp

/-- Additivity of `phiDot`. -/
theorem phiDot_add (s t : ℤ × ℤ × ℤ) : phiDot (s + t) = phiDot s + phiDot t := by
  simp only [phiDot_def, pisotDot_add, tribValDot_add, Int.cast_add]
  ring

/-- Negation law for `phiDot`. -/
theorem phiDot_neg (s : ℤ × ℤ × ℤ) : phiDot (-s) = -phiDot s := by
  simp only [phiDot_def, pisotDot_neg, tribValDot_def, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

/-- Subtraction law for `phiDot`. -/
theorem phiDot_sub (s t : ℤ × ℤ × ℤ) : phiDot (s - t) = phiDot s - phiDot t := by
  rw [sub_eq_add_neg, phiDot_add, phiDot_neg, sub_eq_add_neg]

/-- First companion-error coordinate functional `L₁(s) := (1 - ψ) * s₀ + s₁`. -/
noncomputable def errCoord₁ (s : ℤ × ℤ × ℤ) : ℝ :=
  (1 - tribPisot) * s.1 + s.2.1

/-- Second companion-error coordinate functional `L₂(s) := ψ * s₂ - s₀`. -/
noncomputable def errCoord₂ (s : ℤ × ℤ × ℤ) : ℝ :=
  tribPisot * s.2.2 - s.1

/-- Exact decomposition `Φ(s) = (ψ - c) * L₁(s) + r * (1 - c) * L₂(s)` for all `s`. -/
theorem phiDot_eq_errCoords (s : ℤ × ℤ × ℤ) :
    phiDot s = (tribPisot - pisotSlope) * errCoord₁ s +
      tribRoot * (1 - pisotSlope) * errCoord₂ s := by
  simp only [phiDot_def, pisotDot_def, tribValDot_def, pisotSlope_def, errCoord₁, errCoord₂,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hp := tribPisot_sq_eq
  have hq := tribPisot_eq_one_add_root_add_sq
  have hr := tribRoot_mul_tribPisot
  have hc := tribRoot_add_sq_add_cube
  have hs0 : tribPisot ^ 2 - (2 - tribRoot + tribRoot ^ 3) * 2 =
      (tribPisot - (2 - tribRoot + tribRoot ^ 3)) * (1 - tribPisot) -
        tribRoot * (1 - (2 - tribRoot + tribRoot ^ 3)) := by
    rw [hp, hq]
    linear_combination (2 - tribRoot ^ 2) *
      (by linarith [hc] : tribRoot + tribRoot ^ 2 + tribRoot ^ 3 - 1 = 0)
  have hs2 : tribRoot * (1 - (2 - tribRoot + tribRoot ^ 3)) * tribPisot =
      1 - (2 - tribRoot + tribRoot ^ 3) := by
    calc
      tribRoot * (1 - (2 - tribRoot + tribRoot ^ 3)) * tribPisot
          = (tribRoot * tribPisot) * (1 - (2 - tribRoot + tribRoot ^ 3)) := by ring
      _ = 1 - (2 - tribRoot + tribRoot ^ 3) := by rw [hr, one_mul]
  calc
    tribPisot ^ 2 * ↑s.1 + tribPisot * ↑s.2.1 + ↑s.2.2 -
        (2 - tribRoot + tribRoot ^ 3) * (2 * ↑s.1 + ↑s.2.1 + ↑s.2.2)
        = (tribPisot ^ 2 - (2 - tribRoot + tribRoot ^ 3) * 2) * ↑s.1 +
            (tribPisot - (2 - tribRoot + tribRoot ^ 3)) * ↑s.2.1 +
            (1 - (2 - tribRoot + tribRoot ^ 3)) * ↑s.2.2 := by ring
    _ = ((tribPisot - (2 - tribRoot + tribRoot ^ 3)) * (1 - tribPisot) -
            tribRoot * (1 - (2 - tribRoot + tribRoot ^ 3))) * ↑s.1 +
          (tribPisot - (2 - tribRoot + tribRoot ^ 3)) * ↑s.2.1 +
          (tribRoot * (1 - (2 - tribRoot + tribRoot ^ 3)) * tribPisot) * ↑s.2.2 := by
        rw [hs0, hs2]
    _ = (tribPisot - (2 - tribRoot + tribRoot ^ 3)) * ((1 - tribPisot) * ↑s.1 + ↑s.2.1) +
          tribRoot * (1 - (2 - tribRoot + tribRoot ^ 3)) * (tribPisot * ↑s.2.2 - ↑s.1) := by
        ring

/-- Polynomial expansion `Φ(s) = (2 * s₀ + s₁) * r - (s₀ + s₂) * r^2 - 2 * N(s) * r^3`. -/
theorem phiDot_eq_poly (s : ℤ × ℤ × ℤ) :
    phiDot s = (2 * s.1 + s.2.1 : ℤ) * tribRoot - (s.1 + s.2.2 : ℤ) * tribRoot ^ 2 -
      2 * (tribValDot s : ℝ) * tribRoot ^ 3 := by
  simp only [phiDot_def, pisotDot_def, tribValDot_def, pisotSlope_def]
  push_cast
  have hp := tribPisot_sq_eq
  have hq := tribPisot_eq_one_add_root_add_sq
  have hcr : tribRoot ^ 3 = 1 - tribRoot - tribRoot ^ 2 := by
    linarith [tribRoot_add_sq_add_cube]
  rw [hp, hq, hcr]
  ring

/-- Basis vector `unitVec k := M^k (0, 1, 0)` corresponding to a single `true` bit at index
`k` from the least significant bit. -/
def unitVec : ℕ → ℤ × ℤ × ℤ
  | 0 => (0, 1, 0)
  | k + 1 => List.tribStep (unitVec k) false

@[simp] theorem unitVec_zero : unitVec 0 = (0, 1, 0) := rfl
@[simp] theorem unitVec_succ (k : ℕ) : unitVec (k + 1) = List.tribStep (unitVec k) false := rfl

private lemma unitVec_eq_iterate (k : ℕ) :
    unitVec k = (fun s ↦ List.tribStep s false)^[k] (0, 1, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [unitVec_succ, ih, Function.iterate_succ_apply']

/-- Explicit Tribonacci formula for `unitVec k`. -/
theorem unitVec_eq_trib (k : ℕ) :
    unitVec k = ((Nat.trib k : ℤ), (Nat.trib (k + 1) : ℤ) - Nat.trib k,
      if k = 0 then 0 else (Nat.trib (k - 1) : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [unitVec_succ, ih]
    cases k with
    | zero => simp [List.tribStep_def]
    | succ m =>
      have hrec := Nat.trib_add_three_int m
      have h1 : (m + 1 = 0) = False := by simp
      have h2 : (m + 1 + 1 = 0) = False := by simp
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel, List.tribStep_def, Bool.false_eq_true]
      refine Prod.ext (by dsimp only; omega) (Prod.ext ?_ rfl)
      dsimp only
      rw [show m + 1 + 1 + 1 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl]
      omega

/-- Additivity of `List.tribStep` in the state argument. -/
theorem tribStep_add (s t : ℤ × ℤ × ℤ) (b : Bool) :
    List.tribStep (s + t) b = List.tribStep s b + List.tribStep t false := by
  rcases s with ⟨s₁, s₂, s₃⟩
  rcases t with ⟨t₁, t₂, t₃⟩
  cases b <;>
    (simp only [List.tribStep_def, Bool.false_eq_true, ↓reduceIte, add_zero, Prod.mk_add_mk]
     exact Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- Subtraction compatibility of `List.tribStep`. -/
theorem tribStep_sub (s t : ℤ × ℤ × ℤ) (b : Bool) :
    List.tribStep (s - t) b = List.tribStep s b - List.tribStep t false := by
  rcases s with ⟨s₁, s₂, s₃⟩
  rcases t with ⟨t₁, t₂, t₃⟩
  cases b <;>
    (simp only [List.tribStep_def, Bool.false_eq_true, ↓reduceIte, add_zero, Prod.mk_sub_mk]
     exact Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma foldl_tribStep_add_vec (v : List Bool) (s t : ℤ × ℤ × ℤ) :
    v.foldl List.tribStep (s + t) =
      v.foldl List.tribStep s + (fun x ↦ List.tribStep x false)^[v.length] t := by
  induction v generalizing s t with
  | nil => simp
  | cons b v ih =>
    simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
    rw [tribStep_add, ih]

/-- Splitting `List.tribState (u ++ v)` into `M^|v| (tribState u) + tribState v`. -/
theorem tribState_append_eq_iterate (u v : List Bool) :
    List.tribState (u ++ v) =
      (fun x ↦ List.tribStep x false)^[v.length] (List.tribState u) + List.tribState v := by
  rw [List.tribState_append, List.tribState_def, List.foldl_append, ← List.tribState_def,
    foldl_tribStep_false_eq_iterate]

private lemma tribState_cons_true_unitVec (u : List Bool) :
    List.tribState (true :: u) = List.tribState u + unitVec u.length := by
  have h0 : List.tribStep (0, 0, 0) true = (0, 0, 0) + (0, 1, 0) := by
    simp only [List.tribStep_def, ↓reduceIte, add_zero, zero_add]
    rfl
  rw [unitVec_eq_iterate]
  simpa only [List.tribState_def, List.foldl_cons] using
    h0 ▸ foldl_tribStep_add_vec u (0, 0, 0) (0, 1, 0)

/-- Companion-error identity `L₁(unitVec k) = tribErr k` for all `k : ℕ`. -/
theorem errCoord₁_unitVec (k : ℕ) : errCoord₁ (unitVec k) = tribErr k := by
  match k with
  | 0 => simp [errCoord₁, tribErr_zero]
  | 1 =>
    simp only [unitVec_succ, unitVec_zero, List.tribStep_def, Bool.false_eq_true, ↓reduceIte,
      add_zero, errCoord₁, Int.cast_zero, tribErr_one]
    ring
  | j + 2 =>
    rw [unitVec_eq_trib (j + 2), errCoord₁, tribErr_add_two j]
    simp only [Int.cast_sub, Int.cast_natCast]
    ring

/-- Companion-error identity `L₂(unitVec (k + 1)) = -tribErr k` for all `k : ℕ`. -/
theorem errCoord₂_unitVec_succ (k : ℕ) : errCoord₂ (unitVec (k + 1)) = -tribErr k := by
  match k with
  | 0 =>
    simp only [unitVec_succ, unitVec_zero, List.tribStep_def, Bool.false_eq_true, ↓reduceIte,
      add_zero, errCoord₂, Int.cast_zero, mul_zero, zero_sub, tribErr_zero]
    norm_num
  | 1 =>
    rw [unitVec_eq_trib 2, errCoord₂, tribErr_one]
    simp only [Nat.trib_two]
    norm_num
  | j + 2 =>
    rw [unitVec_eq_trib (j + 3), errCoord₂, tribErr_add_two j]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show j + 3 - 1 = j + 2 from rfl, Int.cast_natCast]
    ring

/-- Tight rational interval for `pisotSlope`. -/
theorem pisotSlope_bounds :
    (16169 / 10000 : ℝ) < pisotSlope ∧ pisotSlope < (16172 / 10000 : ℝ) := by
  have ⟨hl, hu⟩ := tribRoot_tight_mem_Ioo
  have hcube1 : (543689 / 1000000 : ℝ) ^ 3 < tribRoot ^ 3 :=
    pow_lt_pow_left₀ hl (by norm_num) (by decide)
  have hcube2 : tribRoot ^ 3 < (543690 / 1000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hu tribRoot_pos.le (by decide)
  rw [pisotSlope_def]
  constructor <;> linarith

private lemma coeff_errCoord_bounds :
    |tribPisot - pisotSlope| ≤ (23 / 100 : ℝ) ∧
      |tribRoot * (1 - pisotSlope)| ≤ (34 / 100 : ℝ) := by
  have ⟨hpl, hpu⟩ := tribPisot_tight_mem_Ioo
  have ⟨hrl, hru⟩ := tribRoot_tight_mem_Ioo
  have ⟨hcl, hcu⟩ := pisotSlope_bounds
  constructor
  · rw [abs_le]; constructor <;> linarith
  · have hposr : 0 < tribRoot := tribRoot_pos
    have h1c_neg : 1 - pisotSlope < 0 := by linarith
    have hprod_neg : tribRoot * (1 - pisotSlope) ≤ 0 := by nlinarith
    have hprod_low : -(34 / 100 : ℝ) ≤ tribRoot * (1 - pisotSlope) := by nlinarith
    rw [abs_of_nonpos hprod_neg]
    linarith

/-- Exponential decay of basis error terms `|Φ(unitVec (k + 1))| ≤ (86 / 100) * (3 / 4) ^ (k + 1)`
for all `k : ℕ`. -/
theorem abs_phiDot_unitVec_succ_le (k : ℕ) :
    |phiDot (unitVec (k + 1))| ≤ (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ (k + 1) := by
  rw [phiDot_eq_errCoords, errCoord₁_unitVec, errCoord₂_unitVec_succ]
  have ⟨hc1, hc2⟩ := coeff_errCoord_bounds
  have he1 := abs_tribErr_le (k + 1)
  have he0 := abs_tribErr_le k
  have hab1 : |(tribPisot - pisotSlope) * tribErr (k + 1)| ≤
      (23 / 100 : ℝ) * ((5 / 4 : ℝ) * (3 / 4 : ℝ) ^ (k + 1)) := by
    rw [abs_mul]
    exact mul_le_mul hc1 he1 (abs_nonneg _) (by norm_num)
  have hab2 : |tribRoot * (1 - pisotSlope) * -tribErr k| ≤
      (34 / 100 : ℝ) * ((5 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul hc2 he0 (abs_nonneg _) (by norm_num)
  calc
    |(tribPisot - pisotSlope) * tribErr (k + 1) + tribRoot * (1 - pisotSlope) * -tribErr k|
        ≤ |(tribPisot - pisotSlope) * tribErr (k + 1)| +
            |tribRoot * (1 - pisotSlope) * -tribErr k| := abs_add_le _ _
    _ ≤ (23 / 100 : ℝ) * ((5 / 4 : ℝ) * (3 / 4 : ℝ) ^ (k + 1)) +
          (34 / 100 : ℝ) * ((5 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) := add_le_add hab1 hab2
    _ = ((23 / 100 : ℝ) * (5 / 4 : ℝ) + (34 / 100 : ℝ) * (5 / 3 : ℝ)) * (3 / 4 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
    _ ≤ (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ (k + 1) := by
        have hp : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (k + 1) := by positivity
        nlinarith

private def bitSum {α : Type*} [AddCommMonoid α] (f : ℕ → α) : List Bool → α
  | [] => 0
  | false :: u => bitSum f u
  | true :: u => bitSum f u + f u.length

private lemma bitSum_false_cons {α : Type*} [AddCommMonoid α] (f : ℕ → α) (u : List Bool) :
    bitSum f (false :: u) = bitSum f u := rfl

private lemma bitSum_true_cons {α : Type*} [AddCommMonoid α] (f : ℕ → α) (u : List Bool) :
    bitSum f (true :: u) = bitSum f u + f u.length := rfl

private lemma bitSum_add {α : Type*} [AddCommMonoid α] (f g : ℕ → α) (w : List Bool) :
    bitSum f w + bitSum g w = bitSum (fun k ↦ f k + g k) w := by
  induction w with
  | nil => simp [bitSum]
  | cons b u ih =>
    cases b
    · simpa [bitSum_false_cons] using ih
    · simp only [bitSum_true_cons, ← ih]
      abel

private lemma tribState_eq_bitSum (w : List Bool) :
    List.tribState w = bitSum unitVec w := by
  induction w with
  | nil => rfl
  | cons b u ih =>
    cases b
    · rw [List.tribState_false_cons, bitSum_false_cons, ih]
    · rw [tribState_cons_true_unitVec, bitSum_true_cons, ih]

private lemma phiDot_bitSum (f : ℕ → ℤ × ℤ × ℤ) (w : List Bool) :
    phiDot (bitSum f w) = bitSum (fun k ↦ phiDot (f k)) w := by
  induction w with
  | nil => simp [bitSum]
  | cons b u ih =>
    cases b
    · simp only [bitSum_false_cons, ih]
    · simp only [bitSum_true_cons, phiDot_add, ih]

private lemma tribStep_false_bitSum_unitVec (w : List Bool) :
    List.tribStep (bitSum unitVec w) false = bitSum (fun k ↦ unitVec (k + 1)) w := by
  induction w with
  | nil =>
    simp only [bitSum, List.tribStep_def, Bool.false_eq_true, ↓reduceIte, add_zero]
    rfl
  | cons b u ih =>
    cases b
    · simpa only [bitSum_false_cons] using ih
    · simp only [bitSum_true_cons, tribStep_add, ih, unitVec_succ]

private lemma geom_Ico_sum_le (a b : ℕ) (ha : 10 ≤ a) :
    ∑ k ∈ Finset.Ico a b, (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ k ≤
      4 * (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ 10 := by
  by_cases hab : b ≤ a
  · rw [Finset.Ico_eq_empty_of_le hab, Finset.sum_empty]
    positivity
  · have hmul : ∀ n : ℕ, 10 ≤ n →
        (1 - (3 / 4 : ℝ)) * ∑ k ∈ Finset.Ico 10 n, (3 / 4 : ℝ) ^ k =
          (3 / 4 : ℝ) ^ 10 - (3 / 4 : ℝ) ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, mul_add, ih, pow_succ]
        ring
    have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Ico 10 n, (3 / 4 : ℝ) ^ k ≤ 4 * (3 / 4 : ℝ) ^ 10 := by
      intro n
      by_cases h10 : n ≤ 10
      · rw [Finset.Ico_eq_empty_of_le h10, Finset.sum_empty]
        positivity
      · have hm := hmul n (by omega)
        have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n := by positivity
        linarith
    have hsub : Finset.Ico a b ⊆ Finset.Ico 10 b := Finset.Ico_subset_Ico_left ha
    have h1 : ∑ k ∈ Finset.Ico a b, (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ k ≤
        ∑ k ∈ Finset.Ico 10 b, (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have h2 : ∑ k ∈ Finset.Ico 10 b, (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ k =
        (86 / 100 : ℝ) * ∑ k ∈ Finset.Ico 10 b, (3 / 4 : ℝ) ^ k := by
      rw [← Finset.mul_sum]
    have h3 := hsum b
    nlinarith

private lemma bitSum_split_le_le (f : ℕ → ℝ) (lo hi : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ k < 10, lo k ≤ f k ∧ f k ≤ hi k)
    (ht : ∀ k, 10 ≤ k → |f k| ≤ C * ((86 / 100 : ℝ) * (3 / 4 : ℝ) ^ k)) (w : List Bool) :
    (∑ k ∈ Finset.range 10, min 0 (lo k)) - C * (4 * (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ 10) ≤
        bitSum f w ∧
      bitSum f w ≤
        (∑ k ∈ Finset.range 10, max 0 (hi k)) + C * (4 * (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ 10) := by
  have hdecomp : ∀ (u : List Bool),
      (∑ k ∈ Finset.Ico 0 (min 10 u.length), min 0 (lo k)) -
          C * ∑ k ∈ Finset.Ico 10 u.length, (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ k ≤ bitSum f u ∧
        bitSum f u ≤
          (∑ k ∈ Finset.Ico 0 (min 10 u.length), max 0 (hi k)) +
            C * ∑ k ∈ Finset.Ico 10 u.length, (86 / 100 : ℝ) * (3 / 4 : ℝ) ^ k := by
    intro u
    induction u with
    | nil => simp [bitSum]
    | cons b u ih =>
      rcases ih with ⟨ihl, ihu⟩
      by_cases hu10 : u.length < 10
      · have hmin1 : min 10 (u.length + 1) = u.length + 1 := by omega
        have hmin0 : min 10 u.length = u.length := by omega
        have hico1 : Finset.Ico 10 (u.length + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        have hico0 : Finset.Ico 10 u.length = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        simp only [List.length_cons, hmin1, hmin0, hico1, hico0, Finset.sum_empty, mul_zero,
          sub_zero, add_zero] at ihl ihu ⊢
        rw [Finset.sum_Ico_succ_top (Nat.zero_le _), Finset.sum_Ico_succ_top (Nat.zero_le _)]
        obtain ⟨hfl, hfh⟩ := hf u.length hu10
        cases b
        · simp only [bitSum_false_cons]
          have hm0 : min 0 (lo u.length) ≤ 0 := min_le_left _ _
          have hM0 : 0 ≤ max 0 (hi u.length) := le_max_left _ _
          constructor <;> linarith
        · simp only [bitSum_true_cons]
          have hm1 : min 0 (lo u.length) ≤ lo u.length := min_le_right _ _
          have hM1 : hi u.length ≤ max 0 (hi u.length) := le_max_right _ _
          constructor <;> linarith
      · have hge10 : 10 ≤ u.length := by omega
        have hmin1 : min 10 (u.length + 1) = 10 := by omega
        have hmin0 : min 10 u.length = 10 := by omega
        simp only [List.length_cons, hmin1, hmin0] at ihl ihu ⊢
        rw [Finset.sum_Ico_succ_top hge10, mul_add]
        obtain ⟨htl, hth⟩ := abs_le.mp (ht u.length hge10)
        cases b
        · simp only [bitSum_false_cons]
          have hpos : 0 ≤ C * ((86 / 100 : ℝ) * (3 / 4 : ℝ) ^ u.length) := by positivity
          constructor <;> linarith
        · simp only [bitSum_true_cons]
          constructor <;> linarith
  obtain ⟨hlo, hhi⟩ := hdecomp w
  have hsub : Finset.Ico 0 (min 10 w.length) ⊆ Finset.range 10 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_range]
    omega
  have hsum_lo : ∑ k ∈ Finset.range 10, min 0 (lo k) ≤
      ∑ k ∈ Finset.Ico 0 (min 10 w.length), min 0 (lo k) := by
    have hneg_le : ∑ k ∈ Finset.Ico 0 (min 10 w.length), (-min 0 (lo k)) ≤
        ∑ k ∈ Finset.range 10, (-min 0 (lo k)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
        have := min_le_left (0 : ℝ) (lo k); linarith
    simpa [Finset.sum_neg_distrib] using hneg_le
  have hsum_hi : ∑ k ∈ Finset.Ico 0 (min 10 w.length), max 0 (hi k) ≤
      ∑ k ∈ Finset.range 10, max 0 (hi k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ le_max_left _ _
  have htail := mul_le_mul_of_nonneg_left (geom_Ico_sum_le 10 w.length le_rfl) hC
  constructor <;> linarith

private def rLoQ : ℚ := 543689 / 1000000
private def rHiQ : ℚ := 543690 / 1000000

private def phiLoQ (s : ℤ × ℤ × ℤ) : ℚ :=
  let A : ℤ := 2 * s.1 + s.2.1
  let B : ℤ := s.1 + s.2.2
  let C : ℤ := 2 * tribValDot s
  (if 0 ≤ A then (A : ℚ) * rLoQ else (A : ℚ) * rHiQ) -
    (if 0 ≤ B then (B : ℚ) * rHiQ ^ 2 else (B : ℚ) * rLoQ ^ 2) -
    (if 0 ≤ C then (C : ℚ) * rHiQ ^ 3 else (C : ℚ) * rLoQ ^ 3)

private def phiHiQ (s : ℤ × ℤ × ℤ) : ℚ :=
  let A : ℤ := 2 * s.1 + s.2.1
  let B : ℤ := s.1 + s.2.2
  let C : ℤ := 2 * tribValDot s
  (if 0 ≤ A then (A : ℚ) * rHiQ else (A : ℚ) * rLoQ) -
    (if 0 ≤ B then (B : ℚ) * rLoQ ^ 2 else (B : ℚ) * rHiQ ^ 2) -
    (if 0 ≤ C then (C : ℚ) * rLoQ ^ 3 else (C : ℚ) * rHiQ ^ 3)

private lemma phiRatBounds_spec (s : ℤ × ℤ × ℤ) :
    (phiLoQ s : ℝ) ≤ phiDot s ∧ phiDot s ≤ (phiHiQ s : ℝ) := by
  have ⟨hl, hu⟩ := tribRoot_tight_mem_Ioo
  have hrpos : 0 < tribRoot := tribRoot_pos
  have hrlpos : (0 : ℝ) < (rLoQ : ℝ) := by norm_num [rLoQ]
  have hrlo : (rLoQ : ℝ) < tribRoot := by simpa [rLoQ] using hl
  have hrhi : tribRoot < (rHiQ : ℝ) := by simpa [rHiQ] using hu
  have hsq_lo : (rLoQ : ℝ) ^ 2 ≤ tribRoot ^ 2 := by nlinarith
  have hsq_hi : tribRoot ^ 2 ≤ (rHiQ : ℝ) ^ 2 := by nlinarith
  have hcu_lo : (rLoQ : ℝ) ^ 3 ≤ tribRoot ^ 3 := by nlinarith
  have hcu_hi : tribRoot ^ 3 ≤ (rHiQ : ℝ) ^ 3 := by nlinarith
  rw [phiDot_eq_poly]
  let A : ℤ := 2 * s.1 + s.2.1
  let B : ℤ := s.1 + s.2.2
  let C : ℤ := 2 * tribValDot s
  have hA : ((if 0 ≤ A then (A : ℚ) * rLoQ else (A : ℚ) * rHiQ : ℚ) : ℝ) ≤ (A : ℝ) * tribRoot ∧
      (A : ℝ) * tribRoot ≤
        ((if 0 ≤ A then (A : ℚ) * rHiQ else (A : ℚ) * rLoQ : ℚ) : ℝ) := by
    split_ifs with h <;> push_cast
    · have h0 : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast h
      constructor <;> nlinarith
    · have h0 : (A : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
      constructor <;> nlinarith
  have hB : ((if 0 ≤ B then (B : ℚ) * rLoQ ^ 2 else (B : ℚ) * rHiQ ^ 2 : ℚ) : ℝ) ≤
        (B : ℝ) * tribRoot ^ 2 ∧
      (B : ℝ) * tribRoot ^ 2 ≤
        ((if 0 ≤ B then (B : ℚ) * rHiQ ^ 2 else (B : ℚ) * rLoQ ^ 2 : ℚ) : ℝ) := by
    split_ifs with h <;> push_cast
    · have h0 : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast h
      constructor <;> nlinarith
    · have h0 : (B : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
      constructor <;> nlinarith
  have hC : ((if 0 ≤ C then (C : ℚ) * rLoQ ^ 3 else (C : ℚ) * rHiQ ^ 3 : ℚ) : ℝ) ≤
        2 * (tribValDot s : ℝ) * tribRoot ^ 3 ∧
      2 * (tribValDot s : ℝ) * tribRoot ^ 3 ≤
        ((if 0 ≤ C then (C : ℚ) * rHiQ ^ 3 else (C : ℚ) * rLoQ ^ 3 : ℚ) : ℝ) := by
    have hCr : (C : ℝ) = 2 * (tribValDot s : ℝ) := by simp only [C]; push_cast; ring
    rw [← hCr]
    split_ifs with h <;> push_cast
    · have h0 : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast h
      constructor <;> nlinarith
    · have h0 : (C : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
      constructor <;> nlinarith
  change (((if 0 ≤ A then (A : ℚ) * rLoQ else (A : ℚ) * rHiQ) -
      (if 0 ≤ B then (B : ℚ) * rHiQ ^ 2 else (B : ℚ) * rLoQ ^ 2) -
      (if 0 ≤ C then (C : ℚ) * rHiQ ^ 3 else (C : ℚ) * rLoQ ^ 3) : ℚ) : ℝ) ≤
      (A : ℝ) * tribRoot - (B : ℝ) * tribRoot ^ 2 - 2 * (tribValDot s : ℝ) * tribRoot ^ 3 ∧
    (A : ℝ) * tribRoot - (B : ℝ) * tribRoot ^ 2 - 2 * (tribValDot s : ℝ) * tribRoot ^ 3 ≤
      (((if 0 ≤ A then (A : ℚ) * rHiQ else (A : ℚ) * rLoQ) -
        (if 0 ≤ B then (B : ℚ) * rLoQ ^ 2 else (B : ℚ) * rHiQ ^ 2) -
        (if 0 ≤ C then (C : ℚ) * rLoQ ^ 3 else (C : ℚ) * rHiQ ^ 3) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith

private lemma sum_range_ten_eq (f : ℕ → ℚ) :
    ∑ k ∈ Finset.range 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

private lemma phiLoQ_head_check :
    (∑ k ∈ Finset.range 10, min (0 : ℚ) (phiLoQ (unitVec k))) -
        4 * (86 / 100 : ℚ) * (3 / 4 : ℚ) ^ 10 ≥ -(57 / 100 : ℚ) ∧
      (∑ k ∈ Finset.range 10, max (0 : ℚ) (phiHiQ (unitVec k))) +
        4 * (86 / 100 : ℚ) * (3 / 4 : ℚ) ^ 10 ≤ (81 / 100 : ℚ) := by
  rw [sum_range_ten_eq, sum_range_ten_eq]
  norm_num [phiLoQ, phiHiQ, rLoQ, rHiQ, unitVec, List.tribStep_def, tribValDot_def]

/-- Uniform rational bounds `Φ(tribState w) ∈ [-57/100, 81/100]` for every binary word `w`. -/
theorem phiDot_tribState_bounds (w : List Bool) :
    -(57 / 100 : ℝ) ≤ phiDot (List.tribState w) ∧ phiDot (List.tribState w) ≤ (81 / 100 : ℝ) := by
  rw [tribState_eq_bitSum, phiDot_bitSum]
  have h1 := bitSum_split_le_le (fun k ↦ phiDot (unitVec k))
    (fun k ↦ (phiLoQ (unitVec k) : ℝ)) (fun k ↦ (phiHiQ (unitVec k) : ℝ)) 1 zero_le_one
    (fun k _ ↦ phiRatBounds_spec (unitVec k))
    (fun k hk ↦ by
      rcases Nat.exists_eq_add_of_le' (show 1 ≤ k by omega) with ⟨j, rfl⟩
      simpa only [one_mul] using abs_phiDot_unitVec_succ_le j)
    w
  have hc : (-(57 / 100 : ℚ) : ℝ) ≤
        (((∑ k ∈ Finset.range 10, min (0 : ℚ) (phiLoQ (unitVec k))) -
          4 * (86 / 100 : ℚ) * (3 / 4 : ℚ) ^ 10 : ℚ) : ℝ) ∧
      (((∑ k ∈ Finset.range 10, max (0 : ℚ) (phiHiQ (unitVec k))) +
          4 * (86 / 100 : ℚ) * (3 / 4 : ℚ) ^ 10 : ℚ) : ℝ) ≤ (81 / 100 : ℚ) := by
    exact_mod_cast phiLoQ_head_check
  push_cast at hc
  constructor <;> linarith

private lemma phiLoQ_yHead_check :
    (∑ k ∈ Finset.range 10, min (0 : ℚ) (phiLoQ (unitVec (k + 1) + unitVec k))) -
        (7 / 4 : ℚ) * (4 * (86 / 100 : ℚ) * (3 / 4 : ℚ) ^ 10) ≥ -(70 / 100 : ℚ) ∧
      (∑ k ∈ Finset.range 10, max (0 : ℚ) (phiHiQ (unitVec (k + 1) + unitVec k))) +
        (7 / 4 : ℚ) * (4 * (86 / 100 : ℚ) * (3 / 4 : ℚ) ^ 10) ≤ (95 / 100 : ℚ) := by
  rw [sum_range_ten_eq, sum_range_ten_eq]
  norm_num [phiLoQ, phiHiQ, rLoQ, rHiQ, unitVec, List.tribStep_def, tribValDot_def]

/-- Uniform rational bounds `Φ(M tribState w + tribState w) ∈ [-70/100, 95/100]` for every binary
word `w`. -/
theorem phiDot_tribState_add_step_bounds (w : List Bool) :
    -(70 / 100 : ℝ) ≤ phiDot (List.tribStep (List.tribState w) false + List.tribState w) ∧
      phiDot (List.tribStep (List.tribState w) false + List.tribState w) ≤ (95 / 100 : ℝ) := by
  have hst : List.tribStep (List.tribState w) false + List.tribState w =
      bitSum (fun k ↦ unitVec (k + 1) + unitVec k) w := by
    rw [tribState_eq_bitSum, tribStep_false_bitSum_unitVec, bitSum_add]
  have hphi : phiDot (List.tribStep (List.tribState w) false + List.tribState w) =
      bitSum (fun k ↦ phiDot (unitVec (k + 1) + unitVec k)) w := by
    rw [hst, phiDot_bitSum]
  rw [hphi]
  have hsplit := bitSum_split_le_le (fun k ↦ phiDot (unitVec (k + 1) + unitVec k))
    (fun k ↦ (phiLoQ (unitVec (k + 1) + unitVec k) : ℝ))
    (fun k ↦ (phiHiQ (unitVec (k + 1) + unitVec k) : ℝ)) (7 / 4 : ℝ) (by norm_num)
    (fun k _ ↦ phiRatBounds_spec (unitVec (k + 1) + unitVec k))
    (fun k hk ↦ by
      rw [phiDot_add]
      rcases Nat.exists_eq_add_of_le' (show 1 ≤ k by omega) with ⟨j, rfl⟩
      have h1 := abs_phiDot_unitVec_succ_le (j + 1)
      have h2 := abs_phiDot_unitVec_succ_le j
      have htri := abs_add_le (phiDot (unitVec (j + 2))) (phiDot (unitVec (j + 1)))
      have hp : (3 / 4 : ℝ) ^ (j + 2) = (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (j + 1) := by
        rw [pow_succ']
      nlinarith)
    w
  have hc : (-(70 / 100 : ℚ) : ℝ) ≤
        (((∑ k ∈ Finset.range 10, min (0 : ℚ) (phiLoQ (unitVec (k + 1) + unitVec k))) -
          (7 / 4 : ℚ) * (4 * (86 / 100 : ℚ) * (3 / 4 : ℚ) ^ 10) : ℚ) : ℝ) ∧
      (((∑ k ∈ Finset.range 10, max (0 : ℚ) (phiHiQ (unitVec (k + 1) + unitVec k))) +
          (7 / 4 : ℚ) * (4 * (86 / 100 : ℚ) * (3 / 4 : ℚ) ^ 10) : ℚ) : ℝ) ≤
        (95 / 100 : ℚ) := by
    exact_mod_cast phiLoQ_yHead_check
  push_cast at hc
  constructor <;> linarith

end Papers.arxiv_2210_03996
