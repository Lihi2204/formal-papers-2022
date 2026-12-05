module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Maciej Ulas, "Solutions
   of certain meta-Fibonacci recurrences", arXiv:2204.04011, https://arxiv.org/abs/2204.04011,
   DOI: https://doi.org/10.4064/aa220613-19-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.RegularSequence.Basic
public import PaperLib.NumberTheory.Additive.BinaryPartition.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2204_04011.Defs
public import TauCeti.Computability.DFAO

import PaperLib.Computability.RegularSequence.Convolution
import PaperLib.Computability.RegularSequence.Growth
import PaperLib.NumberTheory.Additive.BinaryPartition.Growth
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Log

/-!
# Analysis of the Sequence `h_{1,1}` (`arXiv:2204.04011`, Sections 2–3)

This module formalizes the Prouhet–Thue–Morse DFAO of Section 2 (Figure 1) and the recurrence,
Prouhet–Thue–Morse sum, ordinary generating function, binary partition comparison, non-polynomial
interpolation, and non-`k`-regularity theorems for `h_{1,1}` in Section 3 of Bartosz Sobolewski
and Maciej Ulas, *Solutions of certain meta-Fibonacci recurrences* (`arXiv:2204.04011`,
DOI `10.4064/aa220613-19-1`, *Acta Arithmetica*, 2023).

## Main declarations

- `Papers.arxiv_2204_04011.ptmDFAO`, `Papers.arxiv_2204_04011.ptmDFAO_eval_digits`,
  `Papers.arxiv_2204_04011.ptmDFAO_eval_digits_reverse`: Figure 1 DFAO generating `(t_n)`.
- `Papers.arxiv_2204_04011.h11_two_mul_ge`, `Papers.arxiv_2204_04011.h11_two_mul_add_one`,
  `Papers.arxiv_2204_04011.h11_two_mul_add_two`, `Papers.arxiv_2204_04011.h11_two_mul_eq_sum`:
  Theorem 3.1 and Corollary 3.2.
- `Papers.arxiv_2204_04011.ptmF_two_mul`, `Papers.arxiv_2204_04011.ptmF_two_mul_add_one`,
  `Papers.arxiv_2204_04011.ptm_h11_identity`: Theorem 3.3 and sharp `2 ^ k - 1 ≤ n` refinements.
- `Papers.arxiv_2204_04011.h11Series`,
  `Papers.arxiv_2204_04011.h11Series_functional_eq_cleared`,
  `Papers.arxiv_2204_04011.h11Series_functional_eq_laurent_rat`,
  `Papers.arxiv_2204_04011.h11Series_expand_two_laurent_rat`: Theorem 3.5.
- `Papers.arxiv_2204_04011.h11Series_mahler_iter_laurent`,
  `Papers.arxiv_2204_04011.binaryPartition_le_h11_two_mul`,
  `Papers.arxiv_2204_04011.not_isKRegular_h11_two_mul`,
  `Papers.arxiv_2204_04011.not_isKRegular_h11`: Theorem 3.7 over `ℤ`, `ℂ`.
- `Papers.arxiv_2204_04011.sum_thueMorseSign_mul_eval_add_eq_zero`,
  `Papers.arxiv_2204_04011.not_exists_poly_forall_h11_two_mul`,
  `Papers.arxiv_2204_04011.not_exists_poly_infinite_h11_two_mul`: Corollary 3.4.

## Source correspondence

- Figure 1 (, `main.tex:159-178`), Theorem 3.1 (,
  `main.tex:225-243`), Corollary 3.2 (, `main.tex:247-250`), Theorem 3.3
  (, , `main.tex:257-295`), Corollary 3.4 (,
  `main.tex:299-310`), Theorem 3.5 (, `main.tex:315-328`), Theorem 3.7
  (, `main.tex:363-388`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2204_04011.TauCeti
export PaperLib.Computability (IsKRegular)
end Papers.arxiv_2204_04011.TauCeti

public section

namespace Papers.arxiv_2204_04011

open PaperLib

open scoped PowerSeries LaurentSeries Polynomial RatFunc

/-! ### Figure 1: DFAO generating the Prouhet–Thue–Morse sequence -/

section PtmDFAO

/-- The 2-state DFAO of Figure 1 over `{0, 1}` with state space `Bool`
(`false` for initial state `q₀` with output `1`, `true` for state `q₁` with output `-1`; digit `0`
loops and digit `1` flips the state). -/
def ptmDFAO : TauCeti.DFAO (Fin 2) Bool ℤ where
  step q d := if d = 0 then q else !q
  start := false
  output q := if q then -1 else 1

/-- Unfolding identity for `ptmDFAO`. -/
theorem ptmDFAO_def :
    ptmDFAO =
      { step := fun q d ↦ if d = 0 then q else !q
        start := false
        output := fun q ↦ if q then -1 else 1 } := by unfold ptmDFAO; rfl

/-- Initial state of `ptmDFAO`. -/
@[simp]
theorem ptmDFAO_start : ptmDFAO.start = false := by unfold ptmDFAO; rfl

/-- Output function of `ptmDFAO`. -/
@[simp]
theorem ptmDFAO_output (q : Bool) : ptmDFAO.output q = if q then -1 else 1 := by
  unfold ptmDFAO; rfl

/-- Transition function of `ptmDFAO`. -/
@[simp]
theorem ptmDFAO_step (q : Bool) (d : Fin 2) : ptmDFAO.step q d = if d = 0 then q else !q := by
  unfold ptmDFAO; rfl

private lemma ptmDFAO_step_evalFrom (q : Bool) (a : Fin 2) (w : List (Fin 2)) :
    ptmDFAO.step (ptmDFAO.evalFrom q w) a = ptmDFAO.evalFrom (ptmDFAO.step q a) w := by
  induction w generalizing q with
  | nil => simp
  | cons b ws ih =>
    simp only [TauCeti.DFAO.evalFrom_cons]; rw [ih (ptmDFAO.step q b)]; congr 1
    simp only [ptmDFAO_step]; fin_cases a <;> fin_cases b <;> cases q <;> rfl

private lemma ptmDFAO_evalFrom_reverse (q : Bool) (w : List (Fin 2)) :
    ptmDFAO.evalFrom q w.reverse = ptmDFAO.evalFrom q w := by
  induction w generalizing q with
  | nil => simp
  | cons a ws ih =>
    rw [List.reverse_cons, TauCeti.DFAO.evalFrom_append_singleton, ih,
      ptmDFAO_step_evalFrom, TauCeti.DFAO.evalFrom_cons]

private lemma ptmDFAO_evalFrom_digits (q : Bool) (n : ℕ) :
    ptmDFAO.evalFrom q ((Nat.digits 2 n).map (Fin.ofNat 2)) =
      xor q (TauCeti.thueMorse n) := by
  induction n using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [TauCeti.thueMorse_zero]
    · rw [Nat.digits_def' (by omega : 2 ≤ 2) (Nat.pos_of_ne_zero hn0), List.map_cons,
        TauCeti.DFAO.evalFrom_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega))]
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have heq : n = 2 * (n / 2) := by omega
        have hd : (Fin.ofNat 2 (n % 2)) = 0 := by rw [hmod]; rfl
        rw [hd, ptmDFAO_step, ite_eq_left rfl]
        conv_rhs => rw [heq, TauCeti.thueMorse_two_mul]
      · have heq : n = 2 * (n / 2) + 1 := by omega
        have hd : (Fin.ofNat 2 (n % 2)) = 1 := by rw [hmod]; rfl
        rw [hd, ptmDFAO_step, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        conv_rhs => rw [heq, TauCeti.thueMorse_two_mul_add_one]
        cases q <;> cases TauCeti.thueMorse (n / 2) <;> rfl

/-- Evaluating `ptmDFAO` (Figure 1) on the base-2 digits of `n` (least significant digit first)
produces the Prouhet–Thue–Morse sign `t_n`. -/
theorem ptmDFAO_eval_digits (n : ℕ) :
    ptmDFAO.output (ptmDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2))) =
      TauCeti.thueMorseSign n := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, ptmDFAO_start, ptmDFAO_evalFrom_digits, Bool.false_xor,
    ptmDFAO_output, TauCeti.thueMorseSign_def]

/-- Evaluating `ptmDFAO` (Figure 1) on the reversed base-2 digits of `n` (most significant digit
first) also produces `t_n`. -/
theorem ptmDFAO_eval_digits_reverse (n : ℕ) :
    ptmDFAO.output (ptmDFAO.eval (((Nat.digits 2 n).map (Fin.ofNat 2)).reverse)) =
      TauCeti.thueMorseSign n := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, ptmDFAO_evalFrom_reverse, ← TauCeti.DFAO.eval_eq_evalFrom,
    ptmDFAO_eval_digits]

end PtmDFAO

/-! ### Theorem 3.1 & Corollary 3.2: Recurrence and partial-sum formula for `h_{1,1}` -/

section Recurrence

/-- Initial value `h_{1,1}(0) = 1` (Theorem 3.1, ). -/
theorem h11_zero : metaH 1 1 0 = 1 :=
  metaH_zero 1 1

/-- Initial value `h_{1,1}(1) = 1` (Theorem 3.1, ). -/
theorem h11_one : metaH 1 1 1 = 1 :=
  metaH_one 1 1

/-- For every integer `n ≤ 1`, `h_{1,1}(n) = 1`. -/
theorem h11_of_le_one {n : ℤ} (hn : n ≤ 1) : metaH 1 1 n = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact h11_one
  · exact metaH_of_le_zero 1 1 (by omega)

/-- Simultaneous inductive invariant from the proof of Theorem 3.1 (,
`main.tex:233-242`): for every `n : ℕ`, `h_{1,1}(2n) ≥ 2n` and `h_{1,1}(2n + 1) = n + 1`. -/
theorem h11_two_mul_ge_and_odd (n : ℕ) :
    2 * n ≤ metaH 1 1 (2 * n : ℤ) ∧ metaH 1 1 (2 * n + 1 : ℤ) = n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · have h2 : metaH 1 1 (2 : ℤ) = 2 := by
        rw [metaH_rec le_rfl le_rfl (by omega : (1 : ℤ) < 2)]; norm_num
      have h3 : metaH 1 1 (3 : ℤ) = 2 := by
        rw [metaH_rec le_rfl le_rfl (by omega : (1 : ℤ) < 3)]; norm_num [h2]
      norm_num [h2, h3]
    · set k := m + 2
      obtain ⟨ih_prev_even, ih_prev_odd⟩ := ih (m + 1) (by omega)
      have h_odd_prev : metaH 1 1 (2 * (k : ℤ) - 1) = k := by
        rw [show 2 * (k : ℤ) - 1 = 2 * ((m + 1 : ℕ) : ℤ) + 1 by omega, ih_prev_odd]
      have h_even_step : metaH 1 1 (2 * (k : ℤ)) =
          metaH 1 1 (k : ℤ) + metaH 1 1 (2 * ((m + 1 : ℕ) : ℤ)) := by
        rw [metaH_rec le_rfl le_rfl (by omega : (1 : ℤ) < 2 * (k : ℤ)), h_odd_prev,
          show 2 * (k : ℤ) - (k : ℤ) = (k : ℤ) by omega,
          show 2 * (k : ℤ) - 2 = 2 * ((m + 1 : ℕ) : ℤ) by omega]
      have hk_ge_two : 2 ≤ metaH 1 1 (k : ℤ) := by
        rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
        · have := (ih q (by omega)).1; rw [show (k : ℤ) = 2 * (q : ℤ) by omega]; omega
        · rw [show (k : ℤ) = 2 * (q : ℤ) + 1 by omega, (ih q (by omega)).2]; omega
      have hodd_eq : metaH 1 1 (2 * (k : ℤ) + 1) = k + 1 := by
        rw [metaH_rec le_rfl le_rfl (by omega : (1 : ℤ) < 2 * (k : ℤ) + 1),
          show 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) by omega,
          show 2 * (k : ℤ) + 1 - 2 = 2 * (k : ℤ) - 1 by omega, h_odd_prev,
          h11_of_le_one (by rw [h_even_step]; omega)]
        omega
      exact ⟨by rw [h_even_step]; omega, hodd_eq⟩

/-- Lower bound `h_{1,1}(2n) ≥ 2n` for all `n : ℕ` (Theorem 3.1 proof, `main.tex:233`). -/
theorem h11_two_mul_ge (n : ℕ) : 2 * n ≤ metaH 1 1 (2 * n : ℤ) := (h11_two_mul_ge_and_odd n).1

/-- Closed form `h_{1,1}(2n + 1) = n + 1` for odd indices (Theorem 3.1, ). -/
theorem h11_two_mul_add_one (n : ℕ) : metaH 1 1 (2 * n + 1 : ℤ) = n + 1 :=
  (h11_two_mul_ge_and_odd n).2

/-- Even-index recurrence `h_{1,1}(2n + 2) = h_{1,1}(2n) + h_{1,1}(n + 1)`. -/
theorem h11_two_mul_add_two (n : ℕ) :
    metaH 1 1 (2 * n + 2 : ℤ) = metaH 1 1 (2 * n : ℤ) + metaH 1 1 (n + 1 : ℤ) := by
  rw [metaH_rec le_rfl le_rfl (by omega : (1 : ℤ) < 2 * (n : ℤ) + 2),
    show 2 * (n : ℤ) + 2 - 1 = 2 * (n : ℤ) + 1 by omega,
    show 2 * (n : ℤ) + 2 - 2 = 2 * (n : ℤ) by omega, h11_two_mul_add_one n,
    show 2 * (n : ℤ) + 2 - ((n + 1 : ℕ) : ℤ) = (n + 1 : ℤ) by omega, add_comm]

/-- Corollary 3.2: `h_{1,1}(2n) = ∑_{i=0}^n h_{1,1}(i)`. -/
theorem h11_two_mul_eq_sum (n : ℕ) :
    metaH 1 1 (2 * n : ℤ) = ∑ i ∈ Finset.range (n + 1), metaH 1 1 (i : ℤ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * ((m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 2 by push_cast; ring,
      h11_two_mul_add_two m, ih, Finset.sum_range_succ (n := m + 1)]
    push_cast; rfl

/-- The even-indexed subsequence `n ↦ h_{1,1}(2n)` is monotone on `ℕ`. -/
theorem h11_two_mul_mono : Monotone fun n : ℕ ↦ metaH 1 1 (2 * n : ℤ) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by push_cast; ring, h11_two_mul_add_two n]
    exact Nat.le_add_right _ _

end Recurrence

/-! ### Theorem 3.3: Prouhet–Thue–Morse weighted sums `F(k, n)` -/

section PtmSums

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

private lemma two_pow_sub_one_le_two_pow_succ_sub_two (k : ℕ) :
    2 ^ k - 1 ≤ 2 ^ (k + 1) - 2 := by
  rcases k with _ | j
  · simp
  · have : 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 1 ≤ j + 1)
    rw [pow_succ']; omega

/-- Sharp positive-`k` reduction `F(k, 2n) = F(k - 1, n)` for `1 ≤ k` and `2 ^ k - 1 ≤ n`. -/
theorem ptmF_two_mul_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ^ k - 1 ≤ n) :
    ptmF k (2 * n : ℤ) = ptmF (k - 1) (n : ℤ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, ptmF_def, pow_succ', sum_range_two_mul, ptmF_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < 2 ^ j := Finset.mem_range.mp hi
  have hle : 2 * i + 1 ≤ n := by
    have : 2 * (i + 1) ≤ 2 ^ (j + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 hi'
    omega
  rw [TauCeti.thueMorseSign_two_mul, TauCeti.thueMorseSign_two_mul_add_one]
  set m : ℕ := n - (2 * i + 1)
  have hrec := h11_two_mul_add_two m
  rw [show (m : ℤ) + 1 = (n : ℤ) - 2 * (i : ℤ) by omega] at hrec
  rw [show 2 * (n : ℤ) - 2 * ((2 * i : ℕ) : ℤ) = 2 * (m : ℤ) + 2 by omega,
    show 2 * (n : ℤ) - 2 * ((2 * i + 1 : ℕ) : ℤ) = 2 * (m : ℤ) by omega, hrec]
  push_cast; ring

/-- Sharp even-argument formula for `F(k, 2n)` under `2 ^ k - 1 ≤ n`. -/
theorem ptmF_two_mul_of_two_pow_sub_one_le {k n : ℕ} (hn : 2 ^ k - 1 ≤ n) :
    ptmF k (2 * n : ℤ) =
      if k = 0 then (metaH 1 1 (2 * n : ℤ) : ℤ) else ptmF (k - 1) (n : ℤ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [ite_eq_right hk0]; exact ptmF_two_mul_pos (Nat.pos_of_ne_zero hk0) hn

/-- Theorem 3.3 (, even part): for all `k : ℕ` and `2 ^ (k + 1) - 2 ≤ n`,
`F(0, 2n) = h_{1,1}(2n)` and `F(k, 2n) = F(k - 1, n)` for `k ≥ 1`. -/
theorem ptmF_two_mul {k n : ℕ} (hn : 2 ^ (k + 1) - 2 ≤ n) :
    ptmF k (2 * n : ℤ) =
      if k = 0 then (metaH 1 1 (2 * n : ℤ) : ℤ) else ptmF (k - 1) (n : ℤ) :=
  ptmF_two_mul_of_two_pow_sub_one_le ((two_pow_sub_one_le_two_pow_succ_sub_two k).trans hn)

/-- Sharp odd-argument formula for `F(k, 2n + 1)` under `2 ^ k - 1 ≤ n`. -/
theorem ptmF_two_mul_add_one_of_two_pow_sub_one_le {k n : ℕ} (hn : 2 ^ k - 1 ≤ n) :
    ptmF k (2 * n + 1 : ℤ) =
      if k = 0 then (n : ℤ) + 1 else if k = 1 then 1 else 0 := by
  have hsum : ptmF k (2 * n + 1 : ℤ) =
      ∑ i ∈ Finset.range (2 ^ k), TauCeti.thueMorseSign i * ((n : ℤ) + 1 - (i : ℤ)) := by
    rw [ptmF_def]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have : i < 2 ^ k := Finset.mem_range.mp hi
    rw [show 2 * (n : ℤ) + 1 - 2 * (i : ℤ) = 2 * ((n - i : ℕ) : ℤ) + 1 by omega,
      h11_two_mul_add_one (n - i)]
    congr 1; omega
  rw [hsum]
  rcases k with _ | _ | j
  · simp
  · simp [Finset.sum_range_succ, TauCeti.thueMorseSign_zero, TauCeti.thueMorseSign_one]
  · simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, Nat.reduceEqDiff]
    simpa [pow_one, sub_eq_add_neg] using
      TauCeti.sum_thueMorseSign_mul_add_pow_eq_zero (R := ℤ) ((n : ℤ) + 1) (-1)
        (N := j + 2) (d := 1) (by omega)

/-- Theorem 3.3 (, odd part): for all `k : ℕ` and `2 ^ (k + 1) - 2 ≤ n`,
`F(0, 2n + 1) = n + 1`, `F(1, 2n + 1) = 1`, and `F(k, 2n + 1) = 0` for `k ≥ 2`. -/
theorem ptmF_two_mul_add_one {k n : ℕ} (hn : 2 ^ (k + 1) - 2 ≤ n) :
    ptmF k (2 * n + 1 : ℤ) =
      if k = 0 then (n : ℤ) + 1 else if k = 1 then 1 else 0 :=
  ptmF_two_mul_add_one_of_two_pow_sub_one_le
    ((two_pow_sub_one_le_two_pow_succ_sub_two k).trans hn)

private lemma ptmF_two_pow_mul (k : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ptmF k (2 ^ k * (m : ℤ)) = (metaH 1 1 (m : ℤ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : 2 ^ (k + 1) - 1 ≤ 2 ^ k * m := by
      have : 2 ^ (k + 1) ≤ 2 ^ k * m := by rw [pow_succ]; exact Nat.mul_le_mul_left (2 ^ k) hm
      omega
    rw [show (2 : ℤ) ^ (k + 1) * (m : ℤ) = 2 * ((2 ^ k * m : ℕ) : ℤ) by push_cast; ring,
      ptmF_two_mul_pos (by omega) hle]
    simpa using ih

/-- Theorem 3.3 ( in `ptmF` form): for every `k : ℕ` and `n ≥ 1`,
`F(k, 2 ^ (k + 1) * n + 2 ^ k) = n + 1`. -/
theorem ptmF_two_pow_mul_add_two_pow (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ptmF k (2 ^ (k + 1) * (n : ℤ) + 2 ^ k) = (n : ℤ) + 1 := by
  rw [show (2 : ℤ) ^ (k + 1) * (n : ℤ) + 2 ^ k = 2 ^ k * ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
    ptmF_two_pow_mul k (by omega),
    show ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 by push_cast; ring, h11_two_mul_add_one]
  push_cast; rfl

/-- Theorem 3.3 (, `main.tex:271-273`): for every `k : ℕ` and `n ≥ 1`,
`∑_{i=0}^{2^k - 1} t_i h_{1,1}(2^{k+1} n + 2^k - 2i) = n + 1`. -/
theorem ptm_h11_identity (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (2 ^ k),
        TauCeti.thueMorseSign i *
          (metaH 1 1 (2 ^ (k + 1) * (n : ℤ) + 2 ^ k - 2 * (i : ℤ)) : ℤ) =
      (n : ℤ) + 1 := by
  rw [← ptmF_def]; exact ptmF_two_pow_mul_add_two_pow k hn

end PtmSums

/-! ### Theorem 3.5: Mahler-type functional equation for the generating series `H(x)` -/

section GeneratingSeries

/-- Ordinary formal power series generating function `H(X) = ∑_{n=0}^∞ h_{1,1}(n) X^n ∈ R⟦X⟧`. -/
noncomputable def h11Series (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n ↦ (metaH 1 1 (n : ℤ) : R)

/-- Unfolding identity for `h11Series`. -/
theorem h11Series_def (R : Type*) [Semiring R] :
    h11Series R = PowerSeries.mk fun n ↦ (metaH 1 1 (n : ℤ) : R) := by unfold h11Series; rfl

/-- The `n`-th coefficient of `h11Series R` is `(h_{1,1}(n) : R)`. -/
@[simp, grind =]
theorem coeff_h11Series (R : Type*) [Semiring R] (n : ℕ) :
    (h11Series R).coeff n = (metaH 1 1 (n : ℤ) : R) := by rw [h11Series_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `h11Series R` is `1`. -/
@[simp]
theorem constantCoeff_h11Series (R : Type*) [Semiring R] :
    (h11Series R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_h11Series, Int.ofNat_zero, h11_zero,
    Nat.cast_one]

/-- Applying a semiring homomorphism maps `h11Series R` to `h11Series S`. -/
@[simp]
theorem map_h11Series {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (h11Series R) = h11Series S := by ext n; simp

private lemma coeff_X_sq_mul {R : Type*} [CommRing R] (φ : R⟦X⟧) (n : ℕ) :
    (PowerSeries.X ^ 2 * φ).coeff n = if n < 2 then 0 else φ.coeff (n - 2) := by
  rcases n with _ | _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]; simp
  · rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]; simp

/-- Cleared-denominator Mahler functional equation for `H(X)` over any commutative ring `R`
(Theorem 3.5, , `main.tex:315-328`):
`(1 - X^2) H(X^2) - (1 - X^2)^2 H(X) + X = 0`. -/
theorem h11Series_functional_eq_cleared (R : Type*) [CommRing R] :
    (1 - PowerSeries.X ^ 2) * PowerSeries.expand 2 (by decide) (h11Series R) -
        (1 - PowerSeries.X ^ 2) ^ 2 * h11Series R +
      PowerSeries.X = 0 := by
  have sub_series :
      (1 - PowerSeries.X ^ 2 : R⟦X⟧) * h11Series R -
          PowerSeries.expand 2 (by decide) (h11Series R) =
        PowerSeries.mk (fun k ↦ if Odd k then 1 else 0) := by
    ext k
    rw [map_sub, sub_mul, one_mul, map_sub, coeff_X_sq_mul, coeff_h11Series, PowerSeries.coeff_mk]
    rcases k with _ | _ | m
    · rw [ite_eq_left (by omega : 0 < 2), PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_expand]; simp
    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)]; simp
    · rw [ite_eq_right (by omega : ¬ m + 2 < 2), show m + 2 - 2 = m by omega, coeff_h11Series]
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have hnod : ¬ Odd (q + q + 2) := Nat.not_odd_iff_even.mpr ⟨q + 1, by omega⟩
        rw [ite_eq_right hnod, show q + q + 2 = 2 * (q + 1) by omega,
          PowerSeries.coeff_expand_mul, coeff_h11Series]
        have h1 : ((2 * (q + 1) : ℕ) : ℤ) = 2 * (q : ℤ) + 2 := by push_cast; ring
        have h2 : ((q + q : ℕ) : ℤ) = 2 * (q : ℤ) := by push_cast; ring
        rw [h1, h2, h11_two_mul_add_two q]; push_cast; ring
      · have hod : Odd (2 * q + 1 + 2) := ⟨q + 1, by omega⟩
        rw [ite_eq_left hod, PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)]
        have h1 : ((2 * q + 1 + 2 : ℕ) : ℤ) = 2 * ((q + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        have h2 : ((2 * q + 1 : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by push_cast; ring
        rw [h1, h2, h11_two_mul_add_one (q + 1), h11_two_mul_add_one q]; push_cast; ring
  have odd_geom :
      (1 - PowerSeries.X ^ 2 : R⟦X⟧) * PowerSeries.mk (fun k ↦ if Odd k then 1 else 0) =
        PowerSeries.X := by
    ext k
    rw [sub_mul, one_mul, map_sub, coeff_X_sq_mul, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    rcases k with _ | _ | m
    · simp
    · simp
    · rw [ite_eq_right (by omega : ¬ m + 2 < 2), ite_eq_right (by omega : ¬ m + 2 = 1),
        show m + 2 - 2 = m by omega, PowerSeries.coeff_mk]
      rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [ite_eq_right (Nat.not_odd_iff_even.mpr ⟨q + 1, by omega⟩),
          ite_eq_right (Nat.not_odd_iff_even.mpr ⟨q, rfl⟩), sub_self]
      · rw [ite_eq_left ⟨q + 1, by omega⟩, ite_eq_left ⟨q, rfl⟩, sub_self]
  have hmul := congr_arg ((1 - PowerSeries.X ^ 2 : R⟦X⟧) * ·) sub_series
  rw [odd_geom] at hmul
  linear_combination -hmul

private lemma one_sub_coe_X_pow_ne_zero (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    (1 : K⸨X⸩) - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ m ≠ 0 := by
  intro h0
  have hcoe : (((1 - PowerSeries.X ^ m : K⟦X⟧) : K⸨X⸩)) = ((0 : K⟦X⟧) : K⸨X⸩) := by
    rwa [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_pow, PowerSeries.coe_zero]
  have hc := congr_arg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective hcoe)
  simp [zero_pow (by omega : m ≠ 0)] at hc

private lemma h11Series_cleared_laurent (K : Type*) [Field K] :
    (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) *
        (PowerSeries.expand 2 (by decide) (h11Series K) : K⸨X⸩) -
      (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) ^ 2 * (h11Series K : K⸨X⸩) +
      ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) = 0 := by
  have h := congr_arg (fun f : K⟦X⟧ ↦ (f : K⸨X⸩)) (h11Series_functional_eq_cleared K)
  simpa only [PowerSeries.coe_add, PowerSeries.coe_sub, PowerSeries.coe_mul, PowerSeries.coe_pow,
    PowerSeries.coe_one, PowerSeries.coe_zero] using h

/-- Theorem 3.5 (, `main.tex:315-320`) in `K⸨X⸩` over any field `K`:
`(1 / (1 - X^2)) * H(X^2) - H(X) + X / (1 - X^2)^2 = 0`. -/
theorem h11Series_functional_eq_laurent (K : Type*) [Field K] :
    1 / (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) *
        (PowerSeries.expand 2 (by decide) (h11Series K) : K⸨X⸩) -
      (h11Series K : K⸨X⸩) +
      ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) / (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) ^ 2 = 0 := by
  have hcl := h11Series_cleared_laurent K
  set x : K⸨X⸩ := ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)
  set H : K⸨X⸩ := (h11Series K : K⸨X⸩)
  set H2 : K⸨X⸩ := (PowerSeries.expand 2 (by decide) (h11Series K) : K⸨X⸩)
  have hne : 1 - x ^ 2 ≠ 0 := one_sub_coe_X_pow_ne_zero K (by omega)
  have hmul : (1 - x ^ 2) ^ 2 * (1 / (1 - x ^ 2) * H2 - H + x / (1 - x ^ 2) ^ 2) =
      (1 - x ^ 2) * H2 - (1 - x ^ 2) ^ 2 * H + x := by field_simp [hne]
  rw [hcl] at hmul; exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hne)

/-- Theorem 3.5 specialized to `ℚ⸨X⸩`. -/
theorem h11Series_functional_eq_laurent_rat :
    1 / (1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2) *
        (PowerSeries.expand 2 (by decide) (h11Series ℚ) : ℚ⸨X⸩) -
      (h11Series ℚ : ℚ⸨X⸩) +
      ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) / (1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2) ^ 2 = 0 :=
  h11Series_functional_eq_laurent ℚ

/-- Mahler normal-form rewrite `H(X^2) = (1 - X^2) H(X) - X / (1 - X^2)` in `K⸨X⸩` using
`RatFunc K` coefficients (`main.tex:336-339`). -/
theorem h11Series_expand_two_laurent (K : Type*) [Field K] :
    (PowerSeries.expand 2 (by decide) (h11Series K) : K⸨X⸩) =
      ((1 - RatFunc.X ^ 2 : RatFunc K) : K⸨X⸩) * (h11Series K : K⸨X⸩) +
        ((-RatFunc.X / (1 - RatFunc.X ^ 2) : RatFunc K) : K⸨X⸩) := by
  have hcl := h11Series_cleared_laurent K
  set x : K⸨X⸩ := ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)
  set H : K⸨X⸩ := (h11Series K : K⸨X⸩)
  have hne : 1 - x ^ 2 ≠ 0 := one_sub_coe_X_pow_ne_zero K (by omega)
  have hrx : ((RatFunc.X : RatFunc K) : K⸨X⸩) = x := by
    dsimp only [x]; rw [RatFunc.coe_X, PowerSeries.coe_X]
  have hr1 : ((1 - RatFunc.X ^ 2 : RatFunc K) : K⸨X⸩) = 1 - x ^ 2 := by
    change algebraMap (RatFunc K) K⸨X⸩ (1 - RatFunc.X ^ 2) = 1 - x ^ 2
    rw [map_sub, map_one, map_pow]; exact congrArg (fun t ↦ 1 - t ^ 2) hrx
  have hr2 : ((-RatFunc.X / (1 - RatFunc.X ^ 2) : RatFunc K) : K⸨X⸩) = -x / (1 - x ^ 2) := by
    change algebraMap (RatFunc K) K⸨X⸩ (-RatFunc.X / (1 - RatFunc.X ^ 2)) = -x / (1 - x ^ 2)
    rw [map_div₀, map_neg]
    change -((RatFunc.X : RatFunc K) : K⸨X⸩) / ((1 - RatFunc.X ^ 2 : RatFunc K) : K⸨X⸩) = _
    rw [hrx, hr1]
  rw [hr1, hr2]; apply mul_left_cancel₀ hne
  have hrhs : (1 - x ^ 2) * ((1 - x ^ 2) * H + -x / (1 - x ^ 2)) = (1 - x ^ 2) ^ 2 * H - x := by
    field_simp [hne]; ring
  rw [hrhs]; linear_combination hcl

/-- Mahler normal-form rewrite `H(X^2) = (1 - X^2) H(X) - X / (1 - X^2)` in `ℚ⸨X⸩` using
`RatFunc ℚ` coefficients (`main.tex:336-339`). -/
theorem h11Series_expand_two_laurent_rat :
    (PowerSeries.expand 2 (by decide) (h11Series ℚ) : ℚ⸨X⸩) =
      ((1 - RatFunc.X ^ 2 : RatFunc ℚ) : ℚ⸨X⸩) * (h11Series ℚ : ℚ⸨X⸩) +
        ((-RatFunc.X / (1 - RatFunc.X ^ 2) : RatFunc ℚ) : ℚ⸨X⸩) :=
  h11Series_expand_two_laurent ℚ

end GeneratingSeries

/-! ### Theorem 3.7 & Corollary 3.4: Mahler iteration, `bin(n)` bound, and non-regularity -/

section NonRegularAndPoly

private lemma h11Series_expand_two_pow_step (K : Type*) [Field K] (k : ℕ) :
    (PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero) (h11Series K) : K⸨X⸩) =
      1 / (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ (2 ^ (k + 1))) *
          (PowerSeries.expand (2 ^ (k + 1)) (pow_ne_zero (k + 1) two_ne_zero)
            (h11Series K) : K⸨X⸩) +
        ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ (2 ^ k) /
          (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ (2 ^ (k + 1))) ^ 2 := by
  have hk_ne : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hexp := congr_arg (PowerSeries.expand (2 ^ k) hk_ne) (h11Series_functional_eq_cleared K)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, PowerSeries.expand_X] at hexp
  have hmul_exp :
      PowerSeries.expand (2 ^ k) hk_ne (PowerSeries.expand 2 (by decide) (h11Series K)) =
        PowerSeries.expand (2 ^ (k + 1)) (pow_ne_zero (k + 1) two_ne_zero) (h11Series K) := by
    simpa only [← pow_succ] using
      (PowerSeries.expand_mul (2 ^ k) hk_ne 2 two_ne_zero (h11Series K)).symm
  have hxpow : ((PowerSeries.X : K⟦X⟧) ^ 2 ^ k) ^ 2 = PowerSeries.X ^ 2 ^ (k + 1) := by
    rw [← pow_mul, ← pow_succ]
  rw [hmul_exp, hxpow] at hexp
  set x : K⸨X⸩ := ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)
  set Hk : K⸨X⸩ := (PowerSeries.expand (2 ^ k) hk_ne (h11Series K) : K⸨X⸩)
  set Hk1 : K⸨X⸩ :=
    (PowerSeries.expand (2 ^ (k + 1)) (pow_ne_zero (k + 1) two_ne_zero) (h11Series K) : K⸨X⸩)
  have hne : 1 - x ^ 2 ^ (k + 1) ≠ 0 :=
    one_sub_coe_X_pow_ne_zero K (Nat.one_le_pow (k + 1) 2 (by omega))
  have hcl : (1 - x ^ 2 ^ (k + 1)) * Hk1 - (1 - x ^ 2 ^ (k + 1)) ^ 2 * Hk + x ^ 2 ^ k = 0 := by
    have h := congr_arg (fun f : K⟦X⟧ ↦ (f : K⸨X⸩)) hexp
    simpa only [PowerSeries.coe_add, PowerSeries.coe_sub, PowerSeries.coe_mul,
      PowerSeries.coe_pow, PowerSeries.coe_one, PowerSeries.coe_zero] using h
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  have hrhs : (1 - x ^ 2 ^ (k + 1)) ^ 2 *
      (1 / (1 - x ^ 2 ^ (k + 1)) * Hk1 + x ^ 2 ^ k / (1 - x ^ 2 ^ (k + 1)) ^ 2) =
      (1 - x ^ 2 ^ (k + 1)) * Hk1 + x ^ 2 ^ k := by field_simp [hne]
  rw [hrhs]; linear_combination -hcl

/-- Finite-step Mahler iteration identity (`main.tex:373`) in `K⸨X⸩` over any field `K`. -/
theorem h11Series_mahler_iter_laurent (K : Type*) [Field K] (k : ℕ) :
    (h11Series K : K⸨X⸩) =
      (∏ i ∈ Finset.Icc 1 k, 1 / (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ (2 ^ i))) *
          (PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero) (h11Series K) : K⸨X⸩) +
        ∑ i ∈ Finset.Icc 1 k,
          (((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ (2 ^ (i - 1)) /
              ∏ j ∈ Finset.Icc 1 i, (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ (2 ^ j))) *
            (1 / (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ (2 ^ i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, h11Series_expand_two_pow_step K k]
    set x : K⸨X⸩ := ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.add_sub_cancel]
    have hprod_inv : (∏ i ∈ Finset.Icc 1 k, 1 / (1 - x ^ 2 ^ i)) =
        1 / ∏ j ∈ Finset.Icc 1 k, (1 - x ^ 2 ^ j) := by simp
    have hne1 : (∏ j ∈ Finset.Icc 1 k, (1 - x ^ 2 ^ j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        one_sub_coe_X_pow_ne_zero K (Nat.one_le_pow j 2 (by omega))
    have hne2 : 1 - x ^ 2 ^ (k + 1) ≠ 0 :=
      one_sub_coe_X_pow_ne_zero K (Nat.one_le_pow (k + 1) 2 (by omega))
    have hterm :
        (∏ i ∈ Finset.Icc 1 k, 1 / (1 - x ^ 2 ^ i)) * (x ^ 2 ^ k / (1 - x ^ 2 ^ (k + 1)) ^ 2) =
          x ^ 2 ^ k / ((∏ j ∈ Finset.Icc 1 k, (1 - x ^ 2 ^ j)) * (1 - x ^ 2 ^ (k + 1))) *
            (1 / (1 - x ^ 2 ^ (k + 1))) := by rw [hprod_inv]; field_simp [hne1, hne2]
    rw [mul_add, ← mul_assoc, hterm]; ring

/-- Finite-step Mahler iteration identity (`main.tex:373`) specialized to `ℚ⸨X⸩`. -/
theorem h11Series_mahler_iter_laurent_rat (k : ℕ) :
    (h11Series ℚ : ℚ⸨X⸩) =
      (∏ i ∈ Finset.Icc 1 k, 1 / (1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (2 ^ i))) *
          (PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero) (h11Series ℚ) : ℚ⸨X⸩) +
        ∑ i ∈ Finset.Icc 1 k,
          (((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (2 ^ (i - 1)) /
              ∏ j ∈ Finset.Icc 1 i, (1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (2 ^ j))) *
            (1 / (1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ (2 ^ i))) :=
  h11Series_mahler_iter_laurent ℚ k

/-- Comparison bound `bin(n) ≤ h_{1,1}(2n)` between Euler's binary partition function and the
even-indexed subsequence of `h_{1,1}` (`main.tex:387`). -/
theorem binaryPartition_le_h11_two_mul (n : ℕ) :
    Nat.binaryPartition n ≤ metaH 1 1 (2 * n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
        rw [show q + 1 + (q + 1) = 2 * (q + 1) by omega,
          Nat.binaryPartition_two_mul_add_two q]
        have hrec := h11_two_mul_add_two (2 * q + 1)
        have hidx1 : (2 * ((2 * (q + 1) : ℕ) : ℤ)) = 2 * ((2 * q + 1 : ℕ) : ℤ) + 2 := by
          push_cast; ring
        have hidx2 : ((2 * q + 1 : ℕ) : ℤ) + 1 = 2 * ((q + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hidx1, hrec, hidx2]
        exact Nat.add_le_add (ih (2 * q + 1) (by omega)) (ih (q + 1) (by omega))
      · rw [Nat.binaryPartition_two_mul_add_one]
        exact (ih (2 * m) (by omega)).trans (h11_two_mul_mono (by omega : 2 * m ≤ 2 * m + 1))

private lemma not_isKRegular_h11_two_mul_real {k : ℕ} (hk : 2 ≤ k) :
    ¬ TauCeti.IsKRegular ℤ k fun n : ℕ ↦ (metaH 1 1 (2 * n : ℤ) : ℝ) := by
  intro haR
  obtain ⟨C, hO⟩ := Computability.isKRegular_exists_isBigO_pow hk haR
  have hbin_le :
      (fun n : ℕ ↦ (Nat.binaryPartition n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ (metaH 1 1 (2 * n : ℤ) : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast binaryPartition_le_h11_two_mul n
  exact Nat.not_isBigO_binaryPartition_pow C (hbin_le.trans hO)

/-- Theorem 3.7 (, `main.tex:363-388`): the even-indexed subsequence
`n ↦ h_{1,1}(2n)` is not `k`-regular for any `k ≥ 2`. -/
theorem not_isKRegular_h11_two_mul {k : ℕ} (hk : 2 ≤ k) :
    ¬ TauCeti.IsKRegular ℤ k fun n : ℕ ↦ (metaH 1 1 (2 * n : ℤ) : ℤ) := by
  intro ha
  exact not_isKRegular_h11_two_mul_real hk (by simpa using ha.comp_hom (Int.castAddHom ℝ))

/-- Theorem 3.7: the full sequence `n ↦ h_{1,1}(n)` is not `k`-regular for
any `k ≥ 2`. -/
theorem not_isKRegular_h11 {k : ℕ} (hk : 2 ≤ k) :
    ¬ TauCeti.IsKRegular ℤ k fun n : ℕ ↦ (metaH 1 1 (n : ℤ) : ℤ) := by
  intro ha
  exact not_isKRegular_h11_two_mul hk (by simpa [Nat.cast_mul] using ha.comp_mul_left 2)

private def complexReAddHom : ℂ →+ ℝ where
  toFun := Complex.re
  map_zero' := Complex.zero_re
  map_add' := Complex.add_re

/-- Theorem 3.7 over `ℂ` (matching Theorem 2.2's complex codomain):
`n ↦ (h_{1,1}(2n) : ℂ)` is not `k`-regular for any `k ≥ 2`. -/
theorem not_isKRegular_h11_two_mul_complex {k : ℕ} (hk : 2 ≤ k) :
    ¬ TauCeti.IsKRegular ℤ k fun n : ℕ ↦ (metaH 1 1 (2 * n : ℤ) : ℂ) := by
  intro ha
  exact not_isKRegular_h11_two_mul_real hk
    (by simpa [complexReAddHom] using ha.comp_hom complexReAddHom)

/-- Theorem 3.7 over `ℂ`: `n ↦ (h_{1,1}(n) : ℂ)` is not `k`-regular for any
`k ≥ 2`. -/
theorem not_isKRegular_h11_complex {k : ℕ} (hk : 2 ≤ k) :
    ¬ TauCeti.IsKRegular ℤ k fun n : ℕ ↦ (metaH 1 1 (n : ℤ) : ℂ) := by
  intro ha
  exact not_isKRegular_h11_two_mul_complex hk (by simpa [Nat.cast_mul] using ha.comp_mul_left 2)

private lemma sum_thueMorseSign_mul_eval_affine_eq_zero {R : Type*} [CommRing R]
    {P : R[X]} {k : ℕ} (hk : P.natDegree < k) (α β : R) :
    ∑ i ∈ Finset.range (2 ^ k), (TauCeti.thueMorseSign i : R) * P.eval (α + (i : R) * β) = 0 := by
  have heval :
      ∀ i ∈ Finset.range (2 ^ k),
        (TauCeti.thueMorseSign i : R) * P.eval (α + (i : R) * β) =
          ∑ d ∈ Finset.range (P.natDegree + 1),
            P.coeff d * ((TauCeti.thueMorseSign i : R) * (α + (i : R) * β) ^ d) := by
    intro i _; rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [Finset.sum_congr rfl heval, Finset.sum_comm]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [← Finset.mul_sum,
    TauCeti.sum_thueMorseSign_mul_add_pow_eq_zero α β ((Finset.mem_range.mp hd).trans_le hk),
    mul_zero]

/-- Prouhet–Thue–Morse polynomial annihilation (`main.tex:303`): for every polynomial `P ∈ R[X]`
of degree `< k` and every `x : R`, `∑_{i=0}^{2^k - 1} t_i P(x + i) = 0`. -/
theorem sum_thueMorseSign_mul_eval_add_eq_zero {R : Type*} [CommRing R]
    {P : R[X]} {k : ℕ} (hk : P.natDegree < k) (x : R) :
    ∑ i ∈ Finset.range (2 ^ k), (TauCeti.thueMorseSign i : R) * P.eval (x + (i : R)) = 0 := by
  simpa using sum_thueMorseSign_mul_eval_affine_eq_zero hk x 1

/-- Prouhet–Thue–Morse disproof of global polynomial representation (`main.tex:305-310`): no
polynomial `P ∈ ℤ[X]` satisfies `h_{1,1}(2n) = P(n)` for every `n : ℕ`. -/
theorem not_exists_poly_forall_h11_two_mul :
    ¬ ∃ P : ℤ[X], ∀ n : ℕ, (metaH 1 1 (2 * n : ℤ) : ℤ) = P.eval (n : ℤ) := by
  rintro ⟨P, hP⟩
  set d := P.natDegree
  have hid := ptm_h11_identity (d + 1) (le_rfl : 1 ≤ 1)
  have hsum :
      ∑ i ∈ Finset.range (2 ^ (d + 1)),
          TauCeti.thueMorseSign i *
            (metaH 1 1 (2 ^ (d + 1 + 1) * ((1 : ℕ) : ℤ) + 2 ^ (d + 1) - 2 * (i : ℤ)) : ℤ) =
        ∑ i ∈ Finset.range (2 ^ (d + 1)),
          TauCeti.thueMorseSign i * P.eval ((2 ^ (d + 1) + 2 ^ d : ℤ) + (i : ℤ) * (-1)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < 2 ^ (d + 1) := Finset.mem_range.mp hi
    set m : ℕ := 2 ^ (d + 1) + 2 ^ d - i
    have hle : i ≤ 2 ^ (d + 1) + 2 ^ d := by omega
    have hidx : 2 ^ (d + 1 + 1) * ((1 : ℕ) : ℤ) + 2 ^ (d + 1) - 2 * (i : ℤ) = 2 * (m : ℤ) := by
      push_cast [m, hle]; ring
    have hm : (m : ℤ) = (2 ^ (d + 1) + 2 ^ d : ℤ) + (i : ℤ) * (-1) := by
      push_cast [m, hle]; ring
    rw [hidx, hP m, hm]
  have hz :=
    sum_thueMorseSign_mul_eval_affine_eq_zero (R := ℤ) (P := P) (Nat.lt_succ_self d)
      (2 ^ (d + 1) + 2 ^ d : ℤ) (-1)
  simp only [Int.cast_id] at hz
  rw [hsum, hz] at hid
  omega

private lemma eval_le_sum_natAbs_mul_pow (P : ℤ[X]) {n : ℕ} (hn : 1 ≤ n) :
    P.eval (n : ℤ) ≤
      ((∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs : ℕ) : ℤ) *
        (n : ℤ) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact (mul_le_mul_of_nonneg_right Int.le_natAbs (pow_nonneg (by omega) i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) hi') (Nat.cast_nonneg _))

/-- Corollary 3.4 (, `main.tex:299-301`): there is no polynomial `P ∈ ℤ[X]` such that
`h_{1,1}(2n) = P(n)` for infinitely many `n : ℕ`. -/
theorem not_exists_poly_infinite_h11_two_mul :
    ¬ ∃ P : ℤ[X], {n : ℕ | (metaH 1 1 (2 * n : ℤ) : ℤ) = P.eval (n : ℤ)}.Infinite := by
  rintro ⟨P, hinf⟩
  set d := P.natDegree
  set C : ℕ := ∑ i ∈ Finset.range (d + 1), (P.coeff i).natAbs
  set M : ℕ := C + 1
  set r₀ : ℕ := 2 * d + 2 * M + 4
  have hfin : {n : ℕ | (metaH 1 1 (2 * n : ℤ) : ℤ) = P.eval (n : ℤ)} ⊆
      (Finset.range (4 ^ r₀) : Set ℕ) := by
    intro n hn_eq
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hn_ge
    have hn1 : 1 ≤ n := (Nat.one_le_pow r₀ 4 (by omega)).trans hn_ge
    set r : ℕ := Nat.log 4 n
    have hr_ge : r₀ ≤ r := Nat.le_log_of_pow_le (by omega) hn_ge
    have h_low_n : 4 ^ r ≤ n := Nat.pow_log_le_self 4 (by omega)
    have h_high_n : n < 4 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have hCM : C < 4 ^ M := by
      have : M < 4 ^ M :=
        Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega : 2 ≤ 4) M)
      omega
    have hpoly_lt : P.eval (n : ℤ) < (4 : ℤ) ^ (M + (r + 1) * d) := by
      calc
        P.eval (n : ℤ) ≤ (C : ℤ) * (n : ℤ) ^ d := eval_le_sum_natAbs_mul_pow P hn1
        _ ≤ (C : ℤ) * ((4 ^ (r + 1) : ℕ) : ℤ) ^ d :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by omega) (by exact_mod_cast h_high_n.le) d)
              (Nat.cast_nonneg C)
        _ < (4 ^ M : ℤ) * ((4 ^ (r + 1) : ℕ) : ℤ) ^ d :=
            mul_lt_mul_of_pos_right (by exact_mod_cast hCM) (by positivity)
        _ = (4 : ℤ) ^ (M + (r + 1) * d) := by push_cast; rw [← pow_mul, ← pow_add]
    have hexp : M + (r + 1) * d ≤ r * (r - 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
      obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have hs_ge : 2 * d + 2 * M + 3 ≤ s := by omega
      rw [hs, Nat.add_sub_cancel]
      nlinarith
    have hh_ge : (4 : ℤ) ^ (r * (r - 1) / 2) ≤ (metaH 1 1 (2 * n : ℤ) : ℤ) :=
      by exact_mod_cast
        ((Nat.four_pow_choose_two_le_binaryPartition r).trans
          (binaryPartition_le_h11_two_mul (4 ^ r))).trans (h11_two_mul_mono h_low_n)
    have hlt : P.eval (n : ℤ) < (metaH 1 1 (2 * n : ℤ) : ℤ) :=
      hpoly_lt.trans_le ((pow_le_pow_right₀ (by omega) hexp).trans hh_ge)
    exact absurd hn_eq.symm hlt.ne
  exact hinf ((Finset.range (4 ^ r₀)).finite_toSet.subset hfin)

end NonRegularAndPoly

end Papers.arxiv_2204_04011
