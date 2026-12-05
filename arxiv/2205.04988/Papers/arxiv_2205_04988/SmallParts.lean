module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Computation of P(n,m),
   the Number of Integer Partitions of n into Exactly m Parts", arXiv:2205.04988 (v4),
   https://arxiv.org/abs/2205.04988v4. Original paper copyright (c) 2022 M. J. Kronenburg, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements, algorithms, and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2205_04988.Basic

/-!
# Closed-Form Formulas for $P(n, m)$ when $m \le 6$ (`arXiv:2205.04988v4`, Section 5)

Formalization of Section 5 (*Formulas for $P(n,m)$ when $m \le 6$*) of M. J. Kronenburg,
*"Computation of $P(n,m)$, the Number of Integer Partitions of $n$ into Exactly $m$ Parts"*
(`arXiv:2205.04988v4`, 2022-06-06), proved unconditionally for all $n \in \mathbb{N}$ ($n \ge 1$ for
$m = 1$, and all $n \ge 0$ for $2 \le m \le 6$) under standard Lean axioms.

## Main declarations

- **Rational approximants and unified formula (`Papers.arxiv_2205_04988`)**: `approxThree`,
  `approxFour`,
  `approxFive`, `approxSixOffset`, `approxSix`, `smallPartsFormula` (with `_def` and `@[simp]`
  evaluation lemmas).
- **Exact formulas for `m = 1, 2`**: `card_exactParts_one_of_pos`, `card_exactParts_two`,
  `int_card_exactParts_two_eq_floor_rat`, `int_card_exactParts_two_eq_floor`.
- **Error bounds and rounding theorems (`m = 3, 4, 5, 6`)**:
  `abs_card_exactParts_three_sub_approxThree_le`, `abs_card_exactParts_three_sub_approxThree_lt`,
  `round_approxThree_eq`, `round_real_approxThree_eq`,
  `abs_card_exactParts_four_sub_approxFour_le`, `abs_card_exactParts_four_sub_approxFour_lt`,
  `round_approxFour_eq`, `round_real_approxFour_eq`,
  `abs_card_exactParts_five_sub_approxFive_le`, `abs_card_exactParts_five_sub_approxFive_lt`,
  `round_approxFive_eq`, `round_real_approxFive_eq`,
  `abs_card_exactParts_six_sub_approxSix_le`, `abs_card_exactParts_six_sub_approxSix_lt`,
  `round_approxSix_eq`, `round_real_approxSix_eq`.
- **Unified agreement and witnesses**: `smallPartsFormula_eq_card_exactParts_of_two_le`,
  `smallPartsFormula_zero_eq_card_exactParts`, `smallPartsFormula_eq_card_exactParts`,
  `smallParts_witnesses`.

## Source correspondence

Section 5 (`mjk34paper.ltx`, lines 295–314) and `partitionsinpartsp1`
(lines 484–487):
- Line 297 (`P(n, 1) = 1`, `P(n, 2) = ⌊n / 2⌋`): `card_exactParts_one_of_pos`,
  `card_exactParts_two`, `int_card_exactParts_two_eq_floor_rat`,
  `int_card_exactParts_two_eq_floor`.
- `\label{p3}`, Eq. (5.1) (line 301): `approxThree`, `abs_card_exactParts_three_sub_approxThree_le`,
  `round_approxThree_eq`, `round_real_approxThree_eq`.
- Eq. (5.2) (line 304): `approxFour`, `abs_card_exactParts_four_sub_approxFour_le`,
  `round_approxFour_eq`, `round_real_approxFour_eq`.
- Eq. (5.3) (line 307): `approxFive`, `abs_card_exactParts_five_sub_approxFive_le`,
  `round_approxFive_eq`, `round_real_approxFive_eq`.
- Eq. (5.4) and line 312 (`F(0)..F(5)`): `approxSixOffset`, `approxSix`,
  `abs_card_exactParts_six_sub_approxSix_le`, `round_approxSix_eq`, `round_real_approxSix_eq`.
- Line 313 (`n = 10^9`) and `partitionsinpartsp1` (lines 484–487): `smallPartsFormula`,
  `smallPartsFormula_eq_card_exactParts`, `smallPartsFormula_zero_eq_card_exactParts`,
  `smallParts_witnesses`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2205_04988

open Nat.Partition

/-! ### Approximants and Closed-Form Formula for $1 \le m \le 6$ -/

/-- Rational approximant `n^2 / 12` for `P(n, 3)`. -/
def approxThree (n : ℕ) : ℚ := (n : ℚ) ^ 2 / 12

/-- Definitional unfolding of `approxThree`. -/
theorem approxThree_def (n : ℕ) : approxThree n = (n : ℚ) ^ 2 / 12 := rfl

@[simp] theorem approxThree_zero : approxThree 0 = 0 := by simp [approxThree_def]

/-- Rational approximant `n * (2n^2 + 6n + 9 * ((-1)^n - 1)) / 288` for `P(n, 4)`. -/
def approxFour (n : ℕ) : ℚ :=
  (n : ℚ) * (2 * (n : ℚ) ^ 2 + 6 * n + 9 * ((-1 : ℚ) ^ n - 1)) / 288

/-- Definitional unfolding of `approxFour`. -/
theorem approxFour_def (n : ℕ) :
    approxFour n = (n : ℚ) * (2 * (n : ℚ) ^ 2 + 6 * n + 9 * ((-1 : ℚ) ^ n - 1)) / 288 := rfl

@[simp] theorem approxFour_zero : approxFour 0 = 0 := by simp [approxFour_def]

/-- Rational approximant `n * (n^3 + 10n(n + 1) - 15(3(-1)^n + 5)) / 2880` for `P(n, 5)`. -/
def approxFive (n : ℕ) : ℚ :=
  (n : ℚ) * ((n : ℚ) ^ 3 + 10 * n * (n + 1) - 15 * (3 * (-1 : ℚ) ^ n + 5)) / 2880

/-- Definitional unfolding of `approxFive`. -/
theorem approxFive_def (n : ℕ) :
    approxFive n =
      (n : ℚ) * ((n : ℚ) ^ 3 + 10 * n * (n + 1) - 15 * (3 * (-1 : ℚ) ^ n + 5)) / 2880 := rfl

@[simp] theorem approxFive_zero : approxFive 0 = 0 := by simp [approxFive_def]

/-- Periodic residue offset `F(r mod 6)` appearing in the rational approximant for `P(n, 6)`:
`F(0) = -96`, `F(1) = F(5) = 629`, `F(2) = F(4) = 224`, and `F(3) = 309`. -/
def approxSixOffset (r : ℕ) : ℤ :=
  match r % 6 with
  | 0 => -96
  | 1 => 629
  | 2 => 224
  | 3 => 309
  | 4 => 224
  | _ => 629

/-- Definitional unfolding of `approxSixOffset`. -/
theorem approxSixOffset_def (r : ℕ) :
    approxSixOffset r =
      match r % 6 with
      | 0 => -96
      | 1 => 629
      | 2 => 224
      | 3 => 309
      | 4 => 224
      | _ => 629 := rfl

@[simp] theorem approxSixOffset_zero : approxSixOffset 0 = -96 := rfl
@[simp] theorem approxSixOffset_one : approxSixOffset 1 = 629 := rfl
@[simp] theorem approxSixOffset_two : approxSixOffset 2 = 224 := rfl
@[simp] theorem approxSixOffset_three : approxSixOffset 3 = 309 := rfl
@[simp] theorem approxSixOffset_four : approxSixOffset 4 = 224 := rfl
@[simp] theorem approxSixOffset_five : approxSixOffset 5 = 629 := rfl

@[simp] theorem approxSixOffset_mod_six (r : ℕ) :
    approxSixOffset (r % 6) = approxSixOffset r := by
  rw [approxSixOffset_def, approxSixOffset_def, Nat.mod_mod]

/-- Rational approximant for `P(n, 6)`:
`n * (6n^4 + 135n^3 + 760n^2 + 675((-1)^n - 1)n - 30 F(n mod 6)) / 518400`. -/
def approxSix (n : ℕ) : ℚ :=
  (n : ℚ) * (6 * (n : ℚ) ^ 4 + 135 * (n : ℚ) ^ 3 + 760 * (n : ℚ) ^ 2 +
    675 * ((-1 : ℚ) ^ n - 1) * n - 30 * (approxSixOffset (n % 6) : ℚ)) / 518400

/-- Definitional unfolding of `approxSix`. -/
theorem approxSix_def (n : ℕ) :
    approxSix n =
      (n : ℚ) * (6 * (n : ℚ) ^ 4 + 135 * (n : ℚ) ^ 3 + 760 * (n : ℚ) ^ 2 +
        675 * ((-1 : ℚ) ^ n - 1) * n - 30 * (approxSixOffset (n % 6) : ℚ)) / 518400 := rfl

@[simp] theorem approxSix_zero : approxSix 0 = 0 := by simp [approxSix_def]

/-- Computable closed-form formula for `P(n, m)` when `1 ≤ m ≤ 6` (matching `partitionsinpartsp1`,
returning `0` outside `1 ≤ m ≤ 6`). -/
def smallPartsFormula (n m : ℕ) : ℕ :=
  match m with
  | 1 => 1
  | 2 => n / 2
  | 3 => (round (approxThree n)).toNat
  | 4 => (round (approxFour n)).toNat
  | 5 => (round (approxFive n)).toNat
  | 6 => (round (approxSix n)).toNat
  | _ => 0

/-- Definitional unfolding of `smallPartsFormula`. -/
theorem smallPartsFormula_def (n m : ℕ) :
    smallPartsFormula n m =
      match m with
      | 1 => 1
      | 2 => n / 2
      | 3 => (round (approxThree n)).toNat
      | 4 => (round (approxFour n)).toNat
      | 5 => (round (approxFive n)).toNat
      | 6 => (round (approxSix n)).toNat
      | _ => 0 := rfl

@[simp] theorem smallPartsFormula_zero (n : ℕ) : smallPartsFormula n 0 = 0 := rfl
@[simp] theorem smallPartsFormula_one (n : ℕ) : smallPartsFormula n 1 = 1 := rfl
@[simp] theorem smallPartsFormula_two (n : ℕ) : smallPartsFormula n 2 = n / 2 := rfl
@[simp] theorem smallPartsFormula_three (n : ℕ) :
    smallPartsFormula n 3 = (round (approxThree n)).toNat := rfl
@[simp] theorem smallPartsFormula_four (n : ℕ) :
    smallPartsFormula n 4 = (round (approxFour n)).toNat := rfl
@[simp] theorem smallPartsFormula_five (n : ℕ) :
    smallPartsFormula n 5 = (round (approxFive n)).toNat := rfl
@[simp] theorem smallPartsFormula_six (n : ℕ) :
    smallPartsFormula n 6 = (round (approxSix n)).toNat := rfl

/-- Outside `1 ≤ m ≤ 6`, `smallPartsFormula n m` vanishes. -/
theorem smallPartsFormula_of_six_lt (n : ℕ) {m : ℕ} (hm : 6 < m) :
    smallPartsFormula n m = 0 := by
  rw [smallPartsFormula_def]
  split <;> first | rfl | omega

/-! ### Exact Formulas for $m = 1$ and $m = 2$ -/

/-- For every positive `n`, `P(n, 1) = 1`. -/
theorem card_exactParts_one_of_pos {n : ℕ} (hn : 1 ≤ n) : #(exactParts n 1) = 1 := by
  simp [card_exactParts_one, show n ≠ 0 by omega]

/-- For every `n : ℕ`, `P(n, 2) = n / 2`. -/
theorem card_exactParts_two (n : ℕ) : #(exactParts n 2) = n / 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [card_exactParts_zero_left]; rfl
    · rw [card_exactParts_eq_zero_of_lt (by omega)]
    · rw [card_exactParts_eq_add (by omega) (by omega), show n + 2 - 2 = n by omega,
        show n + 2 - 1 = n + 1 by omega, show 2 - 1 = 1 by rfl, ih n (by omega),
        card_exactParts_one_of_pos (by omega)]
      omega

/-- Integer floor characterization of `P(n, 2)` over `ℚ`: `(P(n, 2) : ℤ) = ⌊(n : ℚ) / 2⌋`. -/
theorem int_card_exactParts_two_eq_floor_rat (n : ℕ) :
    (#(exactParts n 2) : ℤ) = ⌊(n : ℚ) / 2⌋ := by
  rw [card_exactParts_two]
  norm_cast

/-- Integer floor characterization of `P(n, 2)` over `ℝ`: `(P(n, 2) : ℤ) = ⌊(n : ℝ) / 2⌋`. -/
theorem int_card_exactParts_two_eq_floor (n : ℕ) :
    (#(exactParts n 2) : ℤ) = ⌊(n : ℝ) / 2⌋ := by
  rw [int_card_exactParts_two_eq_floor_rat]
  have hcast : (((n : ℚ) / 2 : ℚ) : ℝ) = (n : ℝ) / 2 := by push_cast; rfl
  rw [← hcast, Rat.floor_cast]

/-! ### Common Periodicity, Rounding, and Fast-Evaluation Helpers -/

private lemma card_exactParts_add_mul_eq (n m k : ℕ) (hm : 1 ≤ m) :
    #(exactParts (n + m * k) m) =
      #(exactParts n m) + ∑ j ∈ Finset.range k, #(exactParts (n + m * j + (m - 1)) (m - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc, card_exactParts_add_eq _ hm, ih, Finset.sum_range_succ,
      add_assoc]
    have heq : n + m * k + m - 1 = n + m * k + (m - 1) := by omega
    rw [heq]

private lemma card_exactParts_add_step {f g : ℕ → ℕ} (m : ℕ) (hm : 1 ≤ m)
    (h0 : ∀ k < m, f k = 0)
    (hrec : ∀ k, f (k + m) = f k + g (k + (m - 1)))
    (hg : ∀ k, g k = #(exactParts k (m - 1))) (n : ℕ) :
    f n = #(exactParts n m) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < m
    · rw [h0 n hn, card_exactParts_eq_zero_of_lt hn]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
      rw [add_comm m k, hrec k, ih k (by omega), hg, card_exactParts_add_eq k hm]
      have heq : k + m - 1 = k + (m - 1) := by omega
      rw [heq]

private lemma periodic_eq_mod {α : Type*} (f : ℕ → α) {T : ℕ}
    (hf : ∀ n, f (n + T) = f n) (n : ℕ) : f n = f (n % T) := by
  conv_lhs => rw [← Nat.div_add_mod n T]
  set q := n / T
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_assoc, add_comm T (n % T), ← add_assoc, hf, ih]

private lemma periodic_add_mul {α : Type*} (f : ℕ → α) {T : ℕ}
    (hf : ∀ n, f (n + T) = f n) (n k : ℕ) : f (n + T * k) = f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← add_assoc, hf, ih]

private lemma round_eq_of_abs_sub_le {n m : ℕ} {approx : ℕ → ℚ} {B : ℚ}
    (hbound : |(#(exactParts n m) : ℚ) - approx n| ≤ B) (hB : B < 1 / 2) :
    round (approx n) = (#(exactParts n m) : ℤ) := by
  rw [round_eq_iff, Set.mem_Ico]
  have habs := abs_lt.mp (hbound.trans_lt hB)
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma round_div_two_mul_eq (num : ℤ) {D : ℕ} (hD : 0 < D) :
    round ((num : ℚ) / (2 * D : ℕ)) = (num + D) / (2 * D : ℤ) := by
  rw [round_eq]
  have hq : (num : ℚ) / (2 * D : ℕ) + 1 / 2 = ((num + D : ℤ) : ℚ) / (2 * D : ℕ) := by
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    push_cast
    field_simp
  rw [hq, Rat.floor_intCast_div_natCast]
  push_cast
  rfl

private lemma abs_sub_le_of_periodic {f : ℕ → ℕ} {g : ℕ → ℤ} {D Bnum T : ℕ}
    (hD : 0 < D) (hT : 0 < T)
    (hper : ∀ n, (f (n + T) : ℚ) - (g (n + T) : ℚ) / D = (f n : ℚ) - (g n : ℚ) / D)
    (hbase : ∀ r : Fin T, Int.natAbs ((D : ℤ) * (f r.1 : ℤ) - g r.1) ≤ Bnum) (n : ℕ) :
    |(f n : ℚ) - (g n : ℚ) / D| ≤ (Bnum : ℚ) / D := by
  rw [periodic_eq_mod (fun k ↦ (f k : ℚ) - (g k : ℚ) / D) hper n]
  let r : Fin T := ⟨n % T, Nat.mod_lt n hT⟩
  have hDpos : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have hdiff : (f r.1 : ℚ) - (g r.1 : ℚ) / D =
      (((D : ℤ) * (f r.1 : ℤ) - g r.1 : ℤ) : ℚ) / D := by
    push_cast
    field_simp
  rw [show n % T = r.1 from rfl, hdiff, abs_div, abs_of_pos hDpos]
  refine div_le_div_of_nonneg_right ?_ hDpos.le
  have hnat : ((Int.natAbs ((D : ℤ) * (f r.1 : ℤ) - g r.1) : ℕ) : ℚ) ≤ Bnum :=
    Nat.cast_le.mpr (hbase r)
  simpa [Int.cast_natCast] using hnat

private def negOnePowInt (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

private lemma negOnePowInt_cast (n : ℕ) : (negOnePowInt n : ℚ) = (-1 : ℚ) ^ n := by
  rw [negOnePowInt]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [pow_mul]
  · simp [pow_add, pow_mul]

/-! ### Formulas and Error Bounds for $m = 3$ (Eq. (5.1)) -/

private def numThree (n : ℕ) : ℤ := (n : ℤ) ^ 2

private lemma approxThree_eq_num (n : ℕ) : approxThree n = (numThree n : ℚ) / 12 := by
  rw [approxThree_def, numThree]
  push_cast
  rfl

private def errThree (n : ℕ) : ℚ := (#(exactParts n 3) : ℚ) - approxThree n

private lemma errThree_add_six (n : ℕ) : errThree (n + 6) = errThree n := by
  have hrec := card_exactParts_add_mul_eq n 3 2 (by omega)
  rw [show 3 * 2 = 6 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at hrec
  simp only [Nat.mul_zero, add_zero, Nat.mul_one, show 3 - 1 = 2 by rfl,
    card_exactParts_two] at hrec
  have hstep : (n + 2) / 2 + (n + 3 + 2) / 2 = n + 3 := by omega
  rw [hstep] at hrec
  have hcast : (#(exactParts (n + 6) 3) : ℚ) = (#(exactParts n 3) : ℚ) + ((n : ℚ) + 3) := by
    exact_mod_cast hrec
  rw [errThree, errThree, hcast, approxThree_def, approxThree_def]
  push_cast
  ring

private def fastParts3 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => fastParts3 n + (n + 2) / 2

private lemma fastParts3_eq (n : ℕ) : fastParts3 n = #(exactParts n 3) := by
  refine card_exactParts_add_step 3 (by omega) ?_ (fun _ ↦ rfl)
    (fun k ↦ (card_exactParts_two k).symm) n
  intro k hk
  rcases k with _ | _ | _ | _ <;> first | rfl | omega

/-- Sharp rational error bound `|P(n, 3) - n^2 / 12| ≤ 1 / 3` for all `n : ℕ`. -/
theorem abs_card_exactParts_three_sub_approxThree_le (n : ℕ) :
    |(#(exactParts n 3) : ℚ) - approxThree n| ≤ 1 / 3 := by
  have hbase : ∀ r : Fin 6, Int.natAbs (12 * (fastParts3 r.1 : ℤ) - numThree r.1) ≤ 4 := by
    decide
  have hper : ∀ k, (fastParts3 (k + 6) : ℚ) - (numThree (k + 6) : ℚ) / 12 =
      (fastParts3 k : ℚ) - (numThree k : ℚ) / 12 := by
    intro k
    simpa only [fastParts3_eq, Nat.cast_ofNat, ← approxThree_eq_num, errThree] using
      errThree_add_six k
  have hres := abs_sub_le_of_periodic (D := 12) (Bnum := 4) (T := 6) (by omega) (by omega)
    hper hbase n
  rw [fastParts3_eq, Nat.cast_ofNat, Nat.cast_ofNat, ← approxThree_eq_num] at hres
  exact hres.trans_eq (by norm_num)

/-- Strict half-unit error bound `|P(n, 3) - n^2 / 12| < 1 / 2` for all `n : ℕ`. -/
theorem abs_card_exactParts_three_sub_approxThree_lt (n : ℕ) :
    |(#(exactParts n 3) : ℚ) - approxThree n| < 1 / 2 :=
  (abs_card_exactParts_three_sub_approxThree_le n).trans_lt (by norm_num)

/-- **Eq. (5.1) over `ℚ`**: `round (n^2 / 12) = P(n, 3)` for all `n : ℕ`. -/
theorem round_approxThree_eq (n : ℕ) : round (approxThree n) = (#(exactParts n 3) : ℤ) :=
  round_eq_of_abs_sub_le (abs_card_exactParts_three_sub_approxThree_le n) (by norm_num)

/-- **Eq. (5.1) over `ℝ`**: `round ((n : ℝ)^2 / 12) = P(n, 3)` for all `n : ℕ`. -/
theorem round_real_approxThree_eq (n : ℕ) :
    round ((approxThree n : ℚ) : ℝ) = (#(exactParts n 3) : ℤ) := by
  rw [Rat.round_cast, round_approxThree_eq]

private lemma round_approxThree_eq_ediv (n : ℕ) :
    round (approxThree n) = (numThree n + 6) / 12 := by
  rw [approxThree_eq_num, ← Nat.cast_ofNat (n := 12), show (12 : ℕ) = 2 * 6 by rfl,
    round_div_two_mul_eq _ (by omega)]
  rfl

private def fastParts3Closed (n : ℕ) : ℕ := (n ^ 2 + 6) / 12

private lemma fastParts3Closed_eq (n : ℕ) : fastParts3Closed n = #(exactParts n 3) := by
  have hr := round_approxThree_eq n
  rw [round_approxThree_eq_ediv] at hr
  have hdiv : ((numThree n + 6) / 12).toNat = (n ^ 2 + 6) / 12 := by
    rw [numThree]
    have hnat : ((n : ℤ) ^ 2 + 6) / 12 = (((n ^ 2 + 6) / 12 : ℕ) : ℤ) := by norm_cast
    rw [hnat, Int.toNat_natCast]
  rw [fastParts3Closed, ← hdiv, hr, Int.toNat_natCast]

/-! ### Formulas and Error Bounds for $m = 4$ (Eq. (5.2)) -/

private def numFour (n : ℕ) : ℤ :=
  (n : ℤ) * (2 * (n : ℤ) ^ 2 + 6 * n + 9 * (negOnePowInt n - 1))

private lemma approxFour_eq_num (n : ℕ) : approxFour n = (numFour n : ℚ) / 288 := by
  rw [approxFour_def, numFour]
  push_cast
  rw [negOnePowInt_cast]

private def errFour (n : ℕ) : ℚ := (#(exactParts n 4) : ℚ) - approxFour n

private def sumErr3 (n : ℕ) : ℚ := errThree (n + 3) + errThree (n + 7) + errThree (n + 11)

private lemma sumErr3_add_two (n : ℕ) : sumErr3 (n + 2) = sumErr3 n := by
  have h1 : errThree (n + 13) = errThree (n + 7) := errThree_add_six (n + 7)
  have h2 : errThree (n + 7) = errThree (n + 1) := errThree_add_six (n + 1)
  have h3 : errThree (n + 11) = errThree (n + 5) := errThree_add_six (n + 5)
  have h4 : errThree (n + 9) = errThree (n + 3) := errThree_add_six (n + 3)
  simp only [sumErr3, show n + 2 + 3 = n + 5 by omega, show n + 2 + 7 = n + 9 by omega,
    show n + 2 + 11 = n + 13 by omega]
  rw [h1, h2, h3, h4]
  ring

private lemma sumErr3_eq_ite (n : ℕ) :
    sumErr3 n = if n % 2 = 0 then (1 : ℚ) / 12 else -(2 : ℚ) / 3 := by
  rw [periodic_eq_mod sumErr3 sumErr3_add_two n]
  have h3_eq : ∀ k, errThree k = ((12 * (fastParts3Closed k : ℤ) - numThree k : ℤ) : ℚ) / 12 := by
    intro k
    rw [errThree, fastParts3Closed_eq, approxThree_eq_num]
    push_cast
    field_simp
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · rw [h2]
    simp only [↓reduceIte, sumErr3, h3_eq]
    norm_num [fastParts3Closed, numThree]
  · rw [h2]
    simp only [Nat.one_ne_zero, ↓reduceIte, sumErr3, h3_eq]
    norm_num [fastParts3Closed, numThree]

private lemma errFour_add_twelve (n : ℕ) : errFour (n + 12) = errFour n := by
  have hrec := card_exactParts_add_mul_eq n 4 3 (by omega)
  rw [show 4 * 3 = 12 by rfl, show 4 - 1 = 3 by rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hrec
  rw [show n + 4 * 0 + 3 = n + 3 by omega, show n + 4 * 1 + 3 = n + 7 by omega,
    show n + 4 * 2 + 3 = n + 11 by omega] at hrec
  have hcast : (#(exactParts (n + 12) 4) : ℚ) =
      (#(exactParts n 4) : ℚ) + ((#(exactParts (n + 3) 3) : ℚ) +
        (#(exactParts (n + 7) 3) : ℚ) + (#(exactParts (n + 11) 3) : ℚ)) := by
    exact_mod_cast hrec
  have h3_add : ∀ k, (#(exactParts k 3) : ℚ) = approxThree k + errThree k := fun k ↦ by
    rw [errThree]; ring
  rw [errFour, errFour, hcast, h3_add (n + 3), h3_add (n + 7), h3_add (n + 11)]
  have hsum : errThree (n + 3) + errThree (n + 7) + errThree (n + 11) = sumErr3 n := rfl
  have hdiff : (approxThree (n + 3) + errThree (n + 3)) +
      (approxThree (n + 7) + errThree (n + 7)) + (approxThree (n + 11) + errThree (n + 11)) =
      approxThree (n + 3) + approxThree (n + 7) + approxThree (n + 11) + sumErr3 n := by
    rw [← hsum]; ring
  rw [hdiff, sumErr3_eq_ite, approxFour_eq_num, approxFour_eq_num, approxThree_def,
    approxThree_def, approxThree_def, numFour, numFour]
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · have h2' : (n + 12) % 2 = 0 := by omega
    simp only [h2, h2', ↓reduceIte, negOnePowInt]
    push_cast
    ring
  · have h2' : (n + 12) % 2 = 1 := by omega
    simp only [h2, h2', ↓reduceIte, negOnePowInt, Nat.one_ne_zero]
    push_cast
    ring

private def fastParts4 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | n + 4 => fastParts4 n + fastParts3Closed (n + 3)

private lemma fastParts4_eq (n : ℕ) : fastParts4 n = #(exactParts n 4) := by
  refine card_exactParts_add_step 4 (by omega) ?_ (fun _ ↦ rfl) fastParts3Closed_eq n
  intro k hk
  rcases k with _ | _ | _ | _ | _ <;> first | rfl | omega

/-- Sharp rational error bound `|P(n, 4) - approxFour n| ≤ 1 / 4` for all `n : ℕ`. -/
theorem abs_card_exactParts_four_sub_approxFour_le (n : ℕ) :
    |(#(exactParts n 4) : ℚ) - approxFour n| ≤ 1 / 4 := by
  have hbase : ∀ r : Fin 12, Int.natAbs (288 * (fastParts4 r.1 : ℤ) - numFour r.1) ≤ 72 := by
    decide
  have hper : ∀ k, (fastParts4 (k + 12) : ℚ) - (numFour (k + 12) : ℚ) / 288 =
      (fastParts4 k : ℚ) - (numFour k : ℚ) / 288 := by
    intro k
    simpa only [fastParts4_eq, Nat.cast_ofNat, ← approxFour_eq_num, errFour] using
      errFour_add_twelve k
  have hres := abs_sub_le_of_periodic (D := 288) (Bnum := 72) (T := 12) (by omega) (by omega)
    hper hbase n
  rw [fastParts4_eq, Nat.cast_ofNat, Nat.cast_ofNat, ← approxFour_eq_num] at hres
  exact hres.trans_eq (by norm_num)

/-- Strict half-unit error bound `|P(n, 4) - approxFour n| < 1 / 2` for all `n : ℕ`. -/
theorem abs_card_exactParts_four_sub_approxFour_lt (n : ℕ) :
    |(#(exactParts n 4) : ℚ) - approxFour n| < 1 / 2 :=
  (abs_card_exactParts_four_sub_approxFour_le n).trans_lt (by norm_num)

/-- **Eq. (5.2) over `ℚ`**: `round (approxFour n) = P(n, 4)` for all `n : ℕ`. -/
theorem round_approxFour_eq (n : ℕ) : round (approxFour n) = (#(exactParts n 4) : ℤ) :=
  round_eq_of_abs_sub_le (abs_card_exactParts_four_sub_approxFour_le n) (by norm_num)

/-- **Eq. (5.2) over `ℝ`**: `round ((approxFour n : ℚ) : ℝ) = P(n, 4)` for all `n : ℕ`. -/
theorem round_real_approxFour_eq (n : ℕ) :
    round ((approxFour n : ℚ) : ℝ) = (#(exactParts n 4) : ℤ) := by
  rw [Rat.round_cast, round_approxFour_eq]

private lemma round_approxFour_eq_ediv (n : ℕ) :
    round (approxFour n) = (numFour n + 144) / 288 := by
  rw [approxFour_eq_num, ← Nat.cast_ofNat (n := 288), show (288 : ℕ) = 2 * 144 by rfl,
    round_div_two_mul_eq _ (by omega)]
  rfl

private def fastParts4Closed (n : ℕ) : ℕ := ((numFour n + 144) / 288).toNat

private lemma fastParts4Closed_eq (n : ℕ) : fastParts4Closed n = #(exactParts n 4) := by
  have hr := round_approxFour_eq n
  rw [round_approxFour_eq_ediv] at hr
  rw [fastParts4Closed, hr, Int.toNat_natCast]

/-! ### Formulas and Error Bounds for $m = 5$ (Eq. (5.3)) -/

private def numFive (n : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) ^ 3 + 10 * n * (n + 1) - 15 * (3 * negOnePowInt n + 5))

private lemma approxFive_eq_num (n : ℕ) : approxFive n = (numFive n : ℚ) / 2880 := by
  rw [approxFive_def, numFive]
  push_cast
  rw [negOnePowInt_cast]

private def errFive (n : ℕ) : ℚ := (#(exactParts n 5) : ℚ) - approxFive n

private def sumErr4 (n : ℕ) : ℚ := ∑ j ∈ Finset.range 12, errFour (n + 5 * j + 4)

private lemma sumErr4_add_twelve (n : ℕ) : sumErr4 (n + 12) = sumErr4 n := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show n + 12 + 5 * j + 4 = (n + 5 * j + 4) + 12 by omega, errFour_add_twelve]

private lemma sumErr4_add_five (n : ℕ) : sumErr4 (n + 5) = sumErr4 n := by
  conv_lhs => rw [sumErr4, Finset.sum_range_succ]
  conv_rhs => rw [sumErr4, Finset.sum_range_succ']
  have htail : errFour (n + 5 + 5 * 11 + 4) = errFour (n + 5 * 0 + 4) := by
    rw [show n + 5 + 5 * 11 + 4 = (n + 5 * 0 + 4) + 12 * 5 by omega]
    exact periodic_add_mul errFour errFour_add_twelve _ 5
  have hmid : ∑ j ∈ Finset.range 11, errFour (n + 5 + 5 * j + 4) =
      ∑ j ∈ Finset.range 11, errFour (n + 5 * (j + 1) + 4) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; omega
  rw [htail, hmid, add_comm]

private lemma sumErr4_const (n : ℕ) : sumErr4 n = -(13 : ℚ) / 24 := by
  have h1 : ∀ k, sumErr4 (k + 1) = sumErr4 k := by
    intro k
    have h12 := periodic_add_mul sumErr4 sumErr4_add_twelve (k + 1) 2
    have h5 := periodic_add_mul sumErr4 sumErr4_add_five k 5
    rw [show k + 1 + 12 * 2 = k + 5 * 5 by omega] at h12
    exact h12.symm.trans h5
  have h0 : sumErr4 n = sumErr4 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [h1, ih]
  rw [h0, sumErr4]
  have h4_eq : ∀ k, errFour k = ((288 * (fastParts4Closed k : ℤ) - numFour k : ℤ) : ℚ) / 288 := by
    intro k
    rw [errFour, fastParts4Closed_eq, approxFour_eq_num]
    push_cast
    field_simp
  simp_rw [h4_eq, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hsum_int : ∑ j ∈ Finset.range 12,
      (288 * (fastParts4Closed (0 + 5 * j + 4) : ℤ) - numFour (0 + 5 * j + 4)) = -156 := by
    decide
  have hsum_q : (∑ j ∈ Finset.range 12,
      ((288 * (fastParts4Closed (0 + 5 * j + 4) : ℤ) - numFour (0 + 5 * j + 4) : ℤ) : ℚ)) =
      (-156 : ℚ) := by
    exact_mod_cast hsum_int
  rw [hsum_q]
  norm_num

private lemma errFive_add_sixty (n : ℕ) : errFive (n + 60) = errFive n := by
  have hrec := card_exactParts_add_mul_eq n 5 12 (by omega)
  rw [show 5 * 12 = 60 by rfl, show 5 - 1 = 4 by rfl] at hrec
  have hcast : (#(exactParts (n + 60) 5) : ℚ) =
      (#(exactParts n 5) : ℚ) + ∑ j ∈ Finset.range 12, (#(exactParts (n + 5 * j + 4) 4) : ℚ) := by
    exact_mod_cast hrec
  have h4_add : ∀ k, (#(exactParts k 4) : ℚ) = approxFour k + errFour k := fun k ↦ by
    rw [errFour]; ring
  simp_rw [h4_add, Finset.sum_add_distrib] at hcast
  have hsum : ∑ j ∈ Finset.range 12, errFour (n + 5 * j + 4) = sumErr4 n := rfl
  rw [errFive, errFive, hcast, hsum, sumErr4_const]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [approxFive_eq_num, approxFour_eq_num, numFive, numFour, negOnePowInt]
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · have hmod : (n + 60) % 2 = 0 ∧ (n + 5 * 0 + 4) % 2 = 0 ∧ (n + 5 * 1 + 4) % 2 = 1 ∧
        (n + 5 * 2 + 4) % 2 = 0 ∧ (n + 5 * 3 + 4) % 2 = 1 ∧ (n + 5 * 4 + 4) % 2 = 0 ∧
        (n + 5 * 5 + 4) % 2 = 1 ∧ (n + 5 * 6 + 4) % 2 = 0 ∧ (n + 5 * 7 + 4) % 2 = 1 ∧
        (n + 5 * 8 + 4) % 2 = 0 ∧ (n + 5 * 9 + 4) % 2 = 1 ∧ (n + 5 * 10 + 4) % 2 = 0 ∧
        (n + 5 * 11 + 4) % 2 = 1 := by omega
    simp only [h2, hmod, ↓reduceIte, Nat.one_ne_zero]
    push_cast
    ring
  · have hmod : (n + 60) % 2 = 1 ∧ (n + 5 * 0 + 4) % 2 = 1 ∧ (n + 5 * 1 + 4) % 2 = 0 ∧
        (n + 5 * 2 + 4) % 2 = 1 ∧ (n + 5 * 3 + 4) % 2 = 0 ∧ (n + 5 * 4 + 4) % 2 = 1 ∧
        (n + 5 * 5 + 4) % 2 = 0 ∧ (n + 5 * 6 + 4) % 2 = 1 ∧ (n + 5 * 7 + 4) % 2 = 0 ∧
        (n + 5 * 8 + 4) % 2 = 1 ∧ (n + 5 * 9 + 4) % 2 = 0 ∧ (n + 5 * 10 + 4) % 2 = 1 ∧
        (n + 5 * 11 + 4) % 2 = 0 := by omega
    simp only [h2, hmod, ↓reduceIte, Nat.one_ne_zero]
    push_cast
    ring

private def fastParts5 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | n + 5 => fastParts5 n + fastParts4Closed (n + 4)

private lemma fastParts5_eq (n : ℕ) : fastParts5 n = #(exactParts n 5) := by
  refine card_exactParts_add_step 5 (by omega) ?_ (fun _ ↦ rfl) fastParts4Closed_eq n
  intro k hk
  rcases k with _ | _ | _ | _ | _ | _ <;> first | rfl | omega

/-- Sharp rational error bound `|P(n, 5) - approxFive n| ≤ 181 / 576` for all `n : ℕ`. -/
theorem abs_card_exactParts_five_sub_approxFive_le (n : ℕ) :
    |(#(exactParts n 5) : ℚ) - approxFive n| ≤ 181 / 576 := by
  have hbase : ∀ r : Fin 60,
      Int.natAbs (2880 * (fastParts5 r.1 : ℤ) - numFive r.1) ≤ 905 := by
    decide
  have hper : ∀ k, (fastParts5 (k + 60) : ℚ) - (numFive (k + 60) : ℚ) / 2880 =
      (fastParts5 k : ℚ) - (numFive k : ℚ) / 2880 := by
    intro k
    simpa only [fastParts5_eq, Nat.cast_ofNat, ← approxFive_eq_num, errFive] using
      errFive_add_sixty k
  have hres := abs_sub_le_of_periodic (D := 2880) (Bnum := 905) (T := 60) (by omega) (by omega)
    hper hbase n
  rw [fastParts5_eq, Nat.cast_ofNat, Nat.cast_ofNat, ← approxFive_eq_num] at hres
  exact hres.trans_eq (by norm_num)

/-- Strict half-unit error bound `|P(n, 5) - approxFive n| < 1 / 2` for all `n : ℕ`. -/
theorem abs_card_exactParts_five_sub_approxFive_lt (n : ℕ) :
    |(#(exactParts n 5) : ℚ) - approxFive n| < 1 / 2 :=
  (abs_card_exactParts_five_sub_approxFive_le n).trans_lt (by norm_num)

/-- **Eq. (5.3) over `ℚ`**: `round (approxFive n) = P(n, 5)` for all `n : ℕ`. -/
theorem round_approxFive_eq (n : ℕ) : round (approxFive n) = (#(exactParts n 5) : ℤ) :=
  round_eq_of_abs_sub_le (abs_card_exactParts_five_sub_approxFive_le n) (by norm_num)

/-- **Eq. (5.3) over `ℝ`**: `round ((approxFive n : ℚ) : ℝ) = P(n, 5)` for all `n : ℕ`. -/
theorem round_real_approxFive_eq (n : ℕ) :
    round ((approxFive n : ℚ) : ℝ) = (#(exactParts n 5) : ℤ) := by
  rw [Rat.round_cast, round_approxFive_eq]

private lemma round_approxFive_eq_ediv (n : ℕ) :
    round (approxFive n) = (numFive n + 1440) / 2880 := by
  rw [approxFive_eq_num, ← Nat.cast_ofNat (n := 2880), show (2880 : ℕ) = 2 * 1440 by rfl,
    round_div_two_mul_eq _ (by omega)]
  rfl

private def fastParts5Closed (n : ℕ) : ℕ := ((numFive n + 1440) / 2880).toNat

private lemma fastParts5Closed_eq (n : ℕ) : fastParts5Closed n = #(exactParts n 5) := by
  have hr := round_approxFive_eq n
  rw [round_approxFive_eq_ediv] at hr
  rw [fastParts5Closed, hr, Int.toNat_natCast]

/-! ### Formulas and Error Bounds for $m = 6$ (Eq. (5.4)) -/

private def numSix (n : ℕ) : ℤ :=
  (n : ℤ) * (6 * (n : ℤ) ^ 4 + 135 * (n : ℤ) ^ 3 + 760 * (n : ℤ) ^ 2 +
    675 * (negOnePowInt n - 1) * n - 30 * approxSixOffset (n % 6))

private lemma approxSix_eq_num (n : ℕ) : approxSix n = (numSix n : ℚ) / 518400 := by
  rw [approxSix_def, numSix]
  push_cast
  rw [negOnePowInt_cast]

private def errSix (n : ℕ) : ℚ := (#(exactParts n 6) : ℚ) - approxSix n

private def sumErr5 (n : ℕ) : ℚ := ∑ j ∈ Finset.range 10, errFive (n + 6 * j + 5)

private lemma sumErr5_add_six (n : ℕ) : sumErr5 (n + 6) = sumErr5 n := by
  conv_lhs => rw [sumErr5, Finset.sum_range_succ]
  conv_rhs => rw [sumErr5, Finset.sum_range_succ']
  have htail : errFive (n + 6 + 6 * 9 + 5) = errFive (n + 6 * 0 + 5) := by
    rw [show n + 6 + 6 * 9 + 5 = (n + 6 * 0 + 5) + 60 by omega]
    exact errFive_add_sixty _
  have hmid : ∑ j ∈ Finset.range 9, errFive (n + 6 + 6 * j + 5) =
      ∑ j ∈ Finset.range 9, errFive (n + 6 * (j + 1) + 5) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; omega
  rw [htail, hmid, add_comm]

private def sumErr5Num (r : ℕ) : ℤ :=
  match r % 6 with
  | 0 => 2642
  | 1 => -2808
  | 2 => -558
  | 3 => 392
  | 4 => -558
  | _ => -2808

private lemma sumErr5_eq (n : ℕ) : sumErr5 n = (sumErr5Num (n % 6) : ℚ) / 2880 := by
  rw [periodic_eq_mod sumErr5 sumErr5_add_six n]
  have h5_eq : ∀ k, errFive k = ((2880 * (fastParts5Closed k : ℤ) - numFive k : ℤ) : ℚ) / 2880 := by
    intro k
    rw [errFive, fastParts5Closed_eq, approxFive_eq_num]
    push_cast
    field_simp
  rw [sumErr5]
  simp_rw [h5_eq, div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hcheck : ∀ r : Fin 6,
      ∑ j ∈ Finset.range 10,
        (2880 * (fastParts5Closed (r.1 + 6 * j + 5) : ℤ) - numFive (r.1 + 6 * j + 5)) =
      sumErr5Num r.1 := by
    decide
  have hr : (∑ j ∈ Finset.range 10,
      ((2880 * (fastParts5Closed (n % 6 + 6 * j + 5) : ℤ) -
        numFive (n % 6 + 6 * j + 5) : ℤ) : ℚ)) = (sumErr5Num (n % 6) : ℚ) := by
    have h := hcheck ⟨n % 6, Nat.mod_lt n (by omega)⟩
    exact_mod_cast h
  rw [hr]

private lemma negOnePowInt_add_six_mul_add_five (n j : ℕ) :
    negOnePowInt (n + 6 * j + 5) = - negOnePowInt n := by
  simp only [negOnePowInt]
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · simp [h2, show (n + 6 * j + 5) % 2 = 1 by omega]
  · simp [h2, show (n + 6 * j + 5) % 2 = 0 by omega]

private lemma errSix_add_sixty (n : ℕ) : errSix (n + 60) = errSix n := by
  have hrec := card_exactParts_add_mul_eq n 6 10 (by omega)
  rw [show 6 * 10 = 60 by rfl, show 6 - 1 = 5 by rfl] at hrec
  have hcast : (#(exactParts (n + 60) 6) : ℚ) =
      (#(exactParts n 6) : ℚ) + ∑ j ∈ Finset.range 10, (#(exactParts (n + 6 * j + 5) 5) : ℚ) := by
    exact_mod_cast hrec
  have h5_add : ∀ k, (#(exactParts k 5) : ℚ) = approxFive k + errFive k := fun k ↦ by
    rw [errFive]; ring
  simp_rw [h5_add, Finset.sum_add_distrib] at hcast
  have hsum : ∑ j ∈ Finset.range 10, errFive (n + 6 * j + 5) = sumErr5 n := rfl
  have h5_rew : ∀ j : ℕ, approxFive (n + 6 * j + 5) =
      ((n + 6 * j + 5 : ℕ) : ℚ) * (((n + 6 * j + 5 : ℕ) : ℚ) ^ 3 +
        10 * ((n + 6 * j + 5 : ℕ) : ℚ) * (((n + 6 * j + 5 : ℕ) : ℚ) + 1) -
        15 * (3 * (-(negOnePowInt n : ℚ)) + 5)) / 2880 := by
    intro j
    rw [approxFive_eq_num, numFive]
    push_cast
    rw [negOnePowInt_add_six_mul_add_five]
    push_cast
    ring
  rw [errSix, errSix, hcast, hsum, sumErr5_eq]
  simp_rw [h5_rew]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [approxSix_eq_num, numSix]
  have h60_mod6 : (n + 60) % 6 = n % 6 := by omega
  have h60_neg : negOnePowInt (n + 60) = negOnePowInt n := by
    simp [negOnePowInt, show (n + 60) % 2 = n % 2 by omega]
  rw [h60_mod6, h60_neg]
  have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
  rcases h6 : n % 6 with _ | _ | _ | _ | _ | _ | k
  · have hn2 : negOnePowInt n = 1 := by simp [negOnePowInt, show n % 2 = 0 by omega]
    simp [hn2, approxSixOffset, sumErr5Num]; ring
  · have hn2 : negOnePowInt n = -1 := by simp [negOnePowInt, show n % 2 = 1 by omega]
    simp [hn2, approxSixOffset, sumErr5Num]; ring
  · have hn2 : negOnePowInt n = 1 := by simp [negOnePowInt, show n % 2 = 0 by omega]
    simp [hn2, approxSixOffset, sumErr5Num]; ring
  · have hn2 : negOnePowInt n = -1 := by simp [negOnePowInt, show n % 2 = 1 by omega]
    simp [hn2, approxSixOffset, sumErr5Num]; ring
  · have hn2 : negOnePowInt n = 1 := by simp [negOnePowInt, show n % 2 = 0 by omega]
    simp [hn2, approxSixOffset, sumErr5Num]; ring
  · have hn2 : negOnePowInt n = -1 := by simp [negOnePowInt, show n % 2 = 1 by omega]
    simp [hn2, approxSixOffset, sumErr5Num]; ring
  · omega

private def fastParts6 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | n + 6 => fastParts6 n + fastParts5Closed (n + 5)

private lemma fastParts6_eq (n : ℕ) : fastParts6 n = #(exactParts n 6) := by
  refine card_exactParts_add_step 6 (by omega) ?_ (fun _ ↦ rfl) fastParts5Closed_eq n
  intro k hk
  rcases k with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | omega

/-- Sharp rational error bound `|P(n, 6) - approxSix n| ≤ 89 / 400` for all `n : ℕ`. -/
theorem abs_card_exactParts_six_sub_approxSix_le (n : ℕ) :
    |(#(exactParts n 6) : ℚ) - approxSix n| ≤ 89 / 400 := by
  have hbase : ∀ r : Fin 60,
      Int.natAbs (518400 * (fastParts6 r.1 : ℤ) - numSix r.1) ≤ 115344 := by
    decide
  have hper : ∀ k, (fastParts6 (k + 60) : ℚ) - (numSix (k + 60) : ℚ) / 518400 =
      (fastParts6 k : ℚ) - (numSix k : ℚ) / 518400 := by
    intro k
    simpa only [fastParts6_eq, Nat.cast_ofNat, ← approxSix_eq_num, errSix] using
      errSix_add_sixty k
  have hres := abs_sub_le_of_periodic (D := 518400) (Bnum := 115344) (T := 60) (by omega)
    (by omega) hper hbase n
  rw [fastParts6_eq, Nat.cast_ofNat, Nat.cast_ofNat, ← approxSix_eq_num] at hres
  exact hres.trans_eq (by norm_num)

/-- Strict half-unit error bound `|P(n, 6) - approxSix n| < 1 / 2` for all `n : ℕ`. -/
theorem abs_card_exactParts_six_sub_approxSix_lt (n : ℕ) :
    |(#(exactParts n 6) : ℚ) - approxSix n| < 1 / 2 :=
  (abs_card_exactParts_six_sub_approxSix_le n).trans_lt (by norm_num)

/-- **Eq. (5.4) over `ℚ`**: `round (approxSix n) = P(n, 6)` for all `n : ℕ`. -/
theorem round_approxSix_eq (n : ℕ) : round (approxSix n) = (#(exactParts n 6) : ℤ) :=
  round_eq_of_abs_sub_le (abs_card_exactParts_six_sub_approxSix_le n) (by norm_num)

/-- **Eq. (5.4) over `ℝ`**: `round ((approxSix n : ℚ) : ℝ) = P(n, 6)` for all `n : ℕ`. -/
theorem round_real_approxSix_eq (n : ℕ) :
    round ((approxSix n : ℚ) : ℝ) = (#(exactParts n 6) : ℤ) := by
  rw [Rat.round_cast, round_approxSix_eq]

private lemma round_approxSix_eq_ediv (n : ℕ) :
    round (approxSix n) = (numSix n + 259200) / 518400 := by
  rw [approxSix_eq_num, ← Nat.cast_ofNat (n := 518400), show (518400 : ℕ) = 2 * 259200 by rfl,
    round_div_two_mul_eq _ (by omega)]
  rfl

/-! ### Unified Agreement and Concrete Witnesses (Including $n = 10^9$) -/

/-- For every `n : ℕ` and every `m` with `2 ≤ m ≤ 6`, `smallPartsFormula n m = P(n, m)`. -/
theorem smallPartsFormula_eq_card_exactParts_of_two_le {n m : ℕ} (hm2 : 2 ≤ m) (hm6 : m ≤ 6) :
    smallPartsFormula n m = #(exactParts n m) := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | m
  · omega
  · omega
  · rw [smallPartsFormula_two, card_exactParts_two]
  · rw [smallPartsFormula_three, round_approxThree_eq, Int.toNat_natCast]
  · rw [smallPartsFormula_four, round_approxFour_eq, Int.toNat_natCast]
  · rw [smallPartsFormula_five, round_approxFive_eq, Int.toNat_natCast]
  · rw [smallPartsFormula_six, round_approxSix_eq, Int.toNat_natCast]
  · omega

/-- At `n = 0`, `smallPartsFormula 0 m = P(0, m) = 0` for every `m` with `2 ≤ m ≤ 6`. -/
theorem smallPartsFormula_zero_eq_card_exactParts {m : ℕ} (hm2 : 2 ≤ m) (hm6 : m ≤ 6) :
    smallPartsFormula 0 m = #(exactParts 0 m) :=
  smallPartsFormula_eq_card_exactParts_of_two_le hm2 hm6

/-- For all `1 ≤ n` and `1 ≤ m ≤ 6`, `smallPartsFormula n m = P(n, m)`. -/
theorem smallPartsFormula_eq_card_exactParts {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm6 : m ≤ 6) :
    smallPartsFormula n m = #(exactParts n m) := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · rw [smallPartsFormula_one, card_exactParts_one_of_pos hn]
  · exact smallPartsFormula_eq_card_exactParts_of_two_le hm2 hm6

/-- Concrete witnesses for `smallPartsFormula` and `exactParts`, including `n = 0` boundary
checks (`m = 1` sharpness vs `m ∈ {2..6}`), small partition counts, and `n = 10^9`. -/
theorem smallParts_witnesses :
    smallPartsFormula 0 1 = 1 ∧ #(exactParts 0 1) = 0 ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 6 → smallPartsFormula 0 m = 0 ∧ #(exactParts 0 m) = 0) ∧
    #(exactParts 6 3) = 3 ∧ #(exactParts 8 4) = 5 ∧
    #(exactParts 10 5) = 7 ∧ #(exactParts 12 6) = 11 ∧
    #(exactParts (10 ^ 9) 1) = 1 ∧
    #(exactParts (10 ^ 9) 2) = 500000000 ∧
    #(exactParts (10 ^ 9) 3) = 83333333333333333 ∧
    #(exactParts (10 ^ 9) 4) = 6944444465277777777777778 ∧
    #(exactParts (10 ^ 9) 5) = 347222225694444447916666625000000 ∧
    #(exactParts (10 ^ 9) 6) = 11574074334490742206790123456790110493827 := by
  refine ⟨rfl, by simp, fun m hm2 hm6 ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hz := smallPartsFormula_zero_eq_card_exactParts hm2 hm6
    have hc : #(exactParts 0 m) = 0 := by simp [card_exactParts_zero_left, show m ≠ 0 by omega]
    exact ⟨hz.trans hc, hc⟩
  · rw [← smallPartsFormula_eq_card_exactParts (by omega) (by omega) (by omega),
      smallPartsFormula_three, round_approxThree_eq_ediv]; decide
  · rw [← smallPartsFormula_eq_card_exactParts (by omega) (by omega) (by omega),
      smallPartsFormula_four, round_approxFour_eq_ediv]; decide
  · rw [← smallPartsFormula_eq_card_exactParts (by omega) (by omega) (by omega),
      smallPartsFormula_five, round_approxFive_eq_ediv]; decide
  · rw [← smallPartsFormula_eq_card_exactParts (by omega) (by omega) (by omega),
      smallPartsFormula_six, round_approxSix_eq_ediv]; decide
  · exact card_exactParts_one_of_pos (by norm_num)
  · rw [card_exactParts_two]; norm_num
  · rw [← smallPartsFormula_eq_card_exactParts (by norm_num) (by omega) (by omega),
      smallPartsFormula_three, round_approxThree_eq_ediv]; decide
  · rw [← smallPartsFormula_eq_card_exactParts (by norm_num) (by omega) (by omega),
      smallPartsFormula_four, round_approxFour_eq_ediv]; decide
  · rw [← smallPartsFormula_eq_card_exactParts (by norm_num) (by omega) (by omega),
      smallPartsFormula_five, round_approxFive_eq_ediv]; decide
  · rw [← smallPartsFormula_eq_card_exactParts (by norm_num) (by omega) (by omega),
      smallPartsFormula_six, round_approxSix_eq_ediv]; decide

end Papers.arxiv_2205_04988
