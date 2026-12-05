module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Structured
public import Papers.arxiv_2211_07039.CanonicalSquare
public import Papers.arxiv_2211_07039.CoverSquares
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit-RAM Bit Operations for Separators, LCA, and Z-Order (`arXiv:2211.07039`)

Formalizes Lemma `lemma:find_most_significant_separator` (`main.tex:419-430`) and Har-Peled
Corollary 2.17 (`main.tex:744-746`) in `Cslib.WordRAM` extended with constant-time `msb` (`bit_Δ`)
and `pow2` (`2^k`), matching the unit-RAM model discussed at `main.tex:425-433` and `main.tex:745`.

## Main definitions

- `Papers.arxiv_2211_07039.unitRAMBitBasis`: `Cslib.WordRAM.Basis` extending `Basis.standard`
  with `msb` (`Nat.log 2`) and `pow2` (`2^k`).
- `Papers.arxiv_2211_07039.findMostSignificantSepWord` and
  `Papers.arxiv_2211_07039.findMostSignificantSeparatorCode`: `O(1)` bit-twiddling algorithm and
  straight-line Word-RAM program for the most significant separator.
- `Papers.arxiv_2211_07039.lcaLevelWord`, `Papers.arxiv_2211_07039.zOrderLTWord`, and
  `Papers.arxiv_2211_07039.zOrderCompareCode`: `O(1)` bit-twiddling LCA and `Z`-order comparison.

## Main results

- `Papers.arxiv_2211_07039.lemma_find_most_significant_separator`: Lemma
  `lemma:find_most_significant_separator` (`main.tex:419-430`) proved in `unitRAMBitBasis` Word RAM
  (`≤ 12` steps).
- `Papers.arxiv_2211_07039.harPeled_cor_2_17_correct` and
  `Papers.arxiv_2211_07039.harPeled_cor_2_17`: Har-Peled Corollary 2.17 (`main.tex:744-746`)
  proved in `unitRAMBitBasis` Word RAM (`≤ 35` steps).
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.WordRAM

/-- ALU operation set for the unit RAM model with constant-time `bit_Δ` (`msb`) and shift (`pow2`)
assumed in Section 3.1 (`main.tex:425-433`) and Appendix B (`main.tex:744-746`). -/
inductive UnitRAMOp
  | bin (f : BinOp)
  | width
  | msb
  | pow2
  deriving DecidableEq

/-- Arity of each `UnitRAMOp`. -/
def UnitRAMOp.arity : UnitRAMOp → ℕ
  | .bin _ => 2
  | .width => 0
  | .msb => 1
  | .pow2 => 1

/-- Semantics of `UnitRAMOp` on `w`-bit words. -/
def UnitRAMOp.eval (w : ℕ) : (f : UnitRAMOp) → (Fin f.arity → ℕ) → Option ℕ
  | .bin f, x =>
      some (f.eval (x ⟨0, by simp [UnitRAMOp.arity]⟩) (x ⟨1, by simp [UnitRAMOp.arity]⟩))
  | .width, _ => some w
  | .msb, x => some (Nat.log 2 (x ⟨0, by simp [UnitRAMOp.arity]⟩))
  | .pow2, x =>
      let k := x ⟨0, by simp [UnitRAMOp.arity]⟩
      some (if k < w then 2 ^ k else 0)

/-- The unit RAM basis extending `Cslib.WordRAM.Basis.standard` with `msb` (`Nat.log 2`) and
`pow2` (`2^k`). -/
def unitRAMBitBasis : Basis where
  Op := UnitRAMOp
  Arity := UnitRAMOp.arity
  ReadsWidth f := f = .width ∨ f = .pow2
  interp := UnitRAMOp.eval
  interp_mono_of_not_readsWidth f hf _ _ _ := by
    cases f <;> simp_all [UnitRAMOp.eval]

/-- Shorthand for a binary ALU operation in `unitRAMBitBasis`. -/
def uBin {r : ℕ} (f : BinOp) (d i j : Fin r) : Code unitRAMBitBasis r :=
  .op (.alu (.bin f) d (fun idx ↦ if idx.val = 0 then i else j))

/-- Shorthand for `msb` (`Nat.log 2`) in `unitRAMBitBasis`. -/
def uMsb {r : ℕ} (d i : Fin r) : Code unitRAMBitBasis r :=
  .op (.alu .msb d (fun _ ↦ i))

/-- Shorthand for `pow2` (`2^k`) in `unitRAMBitBasis`. -/
def uPow2 {r : ℕ} (d i : Fin r) : Code unitRAMBitBasis r :=
  .op (.alu .pow2 d (fun _ ↦ i))

/-- Shorthand for `width` in `unitRAMBitBasis`. -/
def uWidth {r : ℕ} (d : Fin r) : Code unitRAMBitBasis r :=
  .op (.alu .width d (fun idx ↦ absurd idx.isLt (by simp [unitRAMBitBasis, UnitRAMOp.arity])))

/-- Bit-twiddling computation of the most significant dyadic separator numerator for `w`-bit
fixed-point endpoints `0 < A < B < 2^w` (`main.tex:425-430`). -/
def findMostSignificantSepWord (A B : ℕ) : ℕ :=
  let k := Nat.log 2 (A ^^^ B)
  let p := 2 ^ k
  let mask := (p - 1) ||| p
  let rem := A &&& mask
  if rem = 0 then A else (A - rem) + p

private lemma mask_eq_pow_sub_one (k : ℕ) : ((2 ^ k - 1) ||| 2 ^ k) = 2 ^ (k + 1) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h1 : j < k
  · have h2 : j < k + 1 := by omega
    simp [h1, h2]
  · by_cases h2 : k = j
    · subst h2; simp
    · have h3 : ¬ (j < k + 1) := by omega
      simp [h1, h2, h3]

private lemma and_pow_sub_one_eq_mod (a n : ℕ) : a &&& (2 ^ n - 1) = a % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases h : j < n <;> simp [h]

private lemma xor_lt_two_pow_of_lt {a b w : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (a ^^^ b) < 2 ^ w :=
  Nat.xor_lt_two_pow ha hb

private lemma xor_ne_zero_of_ne {a b : ℕ} (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro hz
  apply h
  apply Nat.eq_of_testBit_eq
  intro j
  have hbit : (a ^^^ b).testBit j = false := by rw [hz]; simp
  rw [Nat.testBit_xor] at hbit
  cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all

/-- Mathematical correctness of `findMostSignificantSepWord` (`main.tex:425-430`): for
`0 < A < B < 2^w`, the dyadic value `findMostSignificantSepWord A B / 2^w` (reduced to lowest odd
terms `k_sep / 2^i`) is the unique most significant separator of `[A / 2^w, B / 2^w]`. -/
theorem findMostSignificantSepWord_spec {w A B : ℕ} (hA0 : 0 < A) (hAB : A < B) (hBw : B < 2 ^ w) :
    let sep := findMostSignificantSepWord A B
    0 < sep ∧ sep < 2 ^ w ∧
      ∃ i k, IsMostSignificantSep1D ((A : ℝ) / (2 : ℝ) ^ w) ((B : ℝ) / (2 : ℝ) ^ w) i k ∧
        (k : ℝ) / (2 : ℝ) ^ i = (sep : ℝ) / (2 : ℝ) ^ w := by
  dsimp only
  have hAw : A < 2 ^ w := lt_trans hAB hBw
  have hxor_ne : A ^^^ B ≠ 0 := xor_ne_zero_of_ne hAB.ne
  let k := Nat.log 2 (A ^^^ B)
  have hxor_lt : A ^^^ B < 2 ^ w := xor_lt_two_pow_of_lt hAw hBw
  have hpow_le : 2 ^ k ≤ A ^^^ B := Nat.pow_log_le_self 2 hxor_ne
  have hlt_succ : A ^^^ B < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hkw : k < w := by
    by_contra hge
    have : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdiv_eq : A / 2 ^ (k + 1) = B / 2 ^ (k + 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm j (k + 1)]
    have hbit : (A ^^^ B).testBit (k + 1 + j) = false := by
      apply Nat.testBit_lt_two_pow
      calc A ^^^ B < 2 ^ (k + 1) := hlt_succ
        _ ≤ 2 ^ (k + 1 + j) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_xor] at hbit
    cases ha : A.testBit (k + 1 + j) <;> cases hb : B.testBit (k + 1 + j) <;> simp_all
  have hbit_k : (A ^^^ B).testBit k = true := by
    have h1 : (A ^^^ B) / 2 ^ k = 1 := by
      have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
      have hge1 : 1 ≤ (A ^^^ B) / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hpow_le)
      have hlt2 : (A ^^^ B) / 2 ^ k < 2 := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        simpa [pow_succ'] using hlt_succ
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, h1]
    rfl
  have hAk_false : A.testBit k = false ∧ B.testBit k = true := by
    rw [Nat.testBit_xor] at hbit_k
    have hmod_lt : A % 2 ^ (k + 1) < B % 2 ^ (k + 1) := by
      have hA_eq := (Nat.div_add_mod A (2 ^ (k + 1))).symm
      have hB_eq := (Nat.div_add_mod B (2 ^ (k + 1))).symm
      rw [hdiv_eq] at hA_eq
      omega
    have hAk_iff : A.testBit k = true ↔ 2 ^ k ≤ A % 2 ^ (k + 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h1 : (A % 2 ^ (k + 1)) / 2 ^ k = (A / 2 ^ k) % 2 := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      have h2 : (A % 2 ^ (k + 1)) / 2 ^ k < 2 := by
        rw [h1]; exact Nat.mod_lt _ (by omega)
      have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
      rw [← h1]
      constructor
      · intro h
        have heq : (A % 2 ^ (k + 1)) / 2 ^ k = 1 := by simpa using h
        have := Nat.mul_div_le (A % 2 ^ (k + 1)) (2 ^ k)
        rw [heq, mul_one] at this; exact this
      · intro hge
        have : 1 ≤ (A % 2 ^ (k + 1)) / 2 ^ k :=
          (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
        have : (A % 2 ^ (k + 1)) / 2 ^ k = 1 := by omega
        simp [this]
    have hBk_iff : B.testBit k = true ↔ 2 ^ k ≤ B % 2 ^ (k + 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h1 : (B % 2 ^ (k + 1)) / 2 ^ k = (B / 2 ^ k) % 2 := by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      have h2 : (B % 2 ^ (k + 1)) / 2 ^ k < 2 := by
        rw [h1]; exact Nat.mod_lt _ (by omega)
      have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
      rw [← h1]
      constructor
      · intro h
        have heq : (B % 2 ^ (k + 1)) / 2 ^ k = 1 := by simpa using h
        have := Nat.mul_div_le (B % 2 ^ (k + 1)) (2 ^ k)
        rw [heq, mul_one] at this; exact this
      · intro hge
        have : 1 ≤ (B % 2 ^ (k + 1)) / 2 ^ k :=
          (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
        have : (B % 2 ^ (k + 1)) / 2 ^ k = 1 := by omega
        simp [this]
    cases ha : A.testBit k <;> cases hb : B.testBit k
    · simp [ha, hb] at hbit_k
    · exact ⟨rfl, rfl⟩
    · have h1 := hAk_iff.mp ha
      have h2 : ¬ (2 ^ k ≤ B % 2 ^ (k + 1)) := fun h ↦ by
        have := hBk_iff.mpr h; rw [hb] at this; exact Bool.false_ne_true this
      omega
    · simp [ha, hb] at hbit_k
  let q := A / 2 ^ (k + 1)
  have hrem_eq : A &&& ((2 ^ k - 1) ||| 2 ^ k) = A % 2 ^ (k + 1) := by
    rw [mask_eq_pow_sub_one, and_pow_sub_one_eq_mod]
  have hA_decomp : A = q * 2 ^ (k + 1) + A % 2 ^ (k + 1) := by
    have := (Nat.div_add_mod A (2 ^ (k + 1))).symm
    simpa [q, Nat.mul_comm] using this
  have hB_decomp : B = q * 2 ^ (k + 1) + B % 2 ^ (k + 1) := by
    have := (Nat.div_add_mod B (2 ^ (k + 1))).symm
    simpa [q, hdiv_eq, Nat.mul_comm] using this
  have hA_mod_lt : A % 2 ^ (k + 1) < 2 ^ k := by
    by_contra hge
    push Not at hge
    have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    have h1 : (A % 2 ^ (k + 1)) / 2 ^ k = (A / 2 ^ k) % 2 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    have h2 : 1 ≤ (A % 2 ^ (k + 1)) / 2 ^ k :=
      (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
    have h3 : (A % 2 ^ (k + 1)) / 2 ^ k < 2 := by
      rw [h1]; exact Nat.mod_lt _ (by omega)
    have h4 : (A / 2 ^ k) % 2 = 1 := by omega
    have h5 : A.testBit k = true := by rw [Nat.testBit_eq_decide_div_mod_eq, h4]; rfl
    rw [hAk_false.1] at h5
    exact Bool.false_ne_true h5
  have hB_mod_ge : 2 ^ k ≤ B % 2 ^ (k + 1) := by
    have h1 : (B % 2 ^ (k + 1)) / 2 ^ k = (B / 2 ^ k) % 2 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    have h2 : (B / 2 ^ k) % 2 = 1 := by
      have := hAk_false.2
      rw [Nat.testBit_eq_decide_div_mod_eq] at this
      simpa using this
    have h3 := Nat.mul_div_le (B % 2 ^ (k + 1)) (2 ^ k)
    rw [h1, h2, mul_one] at h3
    exact h3
  have hB_mod_lt : B % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt B (by positivity)
  have hpw : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  simp only [findMostSignificantSepWord, k, hrem_eq]
  split_ifs with hrem0
  · refine ⟨hA0, hAw, ?_⟩
    rcases dyadic_odd_reduce hA0 hAw with ⟨i, kodd, hi1, _, hodd, heq⟩
    refine ⟨i, kodd, (isMostSignificantSep1D_iff ..).mpr ⟨hi1, hodd, by rw [heq],
      by rw [heq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hAB.le) hpw.le, ?_⟩, heq⟩
    intro i' k' _ _ hlo' hhi'
    by_contra hlt
    push Not at hlt
    have hi_le : i ≤ w - (k + 1) := by
      have hq_pos : 0 < q := by
        by_contra hq0
        have hqz : q = 0 := Nat.eq_zero_of_not_pos hq0
        rw [hqz, zero_mul, hrem0, add_zero] at hA_decomp
        omega
      have hq_lt : q < 2 ^ (w - (k + 1)) := by
        have hpow : 2 ^ w = 2 ^ (w - (k + 1)) * 2 ^ (k + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hA_decomp, hrem0, add_zero] at hAw
        rw [hpow] at hAw
        exact Nat.lt_of_mul_lt_mul_right hAw
      rcases dyadic_odd_reduce hq_pos hq_lt with ⟨j, kj, _, hjw, hkj, hqeq⟩
      have hEq : (kodd : ℝ) / (2 : ℝ) ^ i = (kj : ℝ) / (2 : ℝ) ^ j := by
        rw [heq, hqeq, hA_decomp, hrem0, add_zero]
        have hpow : (2 : ℝ) ^ w = (2 : ℝ) ^ (w - (k + 1)) * (2 : ℝ) ^ (k + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow]; push_cast
        have h1 : (0 : ℝ) < (2 : ℝ) ^ (w - (k + 1)) := by positivity
        have h2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        field_simp [h1.ne', h2.ne']
      have hnat : kodd * 2 ^ j = kj * 2 ^ i := by
        have hp1 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        exact_mod_cast (div_eq_div_iff hp1.ne' hp2.ne').mp hEq
      have hij : i = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have hp : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le h1.le]
          rw [hp] at hnat
          have hpos_i : 0 < 2 ^ i := Nat.pos_of_ne_zero (by positivity)
          have hcan : kodd * 2 ^ (j - i) = kj := by
            apply Nat.eq_of_mul_eq_mul_right hpos_i; linarith
          have h2d : 2 ∣ 2 ^ (j - i) := dvd_pow_self 2 (by omega)
          have : 2 ∣ kj := by rw [← hcan]; exact dvd_mul_of_dvd_right h2d _
          rcases hkj with ⟨r, rfl⟩; omega
        · have hp : 2 ^ i = 2 ^ j * 2 ^ (i - j) := by rw [← pow_add, Nat.add_sub_of_le h2.le]
          rw [hp] at hnat
          have hpos_j : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
          have hcan : kodd = kj * 2 ^ (i - j) := by
            apply Nat.eq_of_mul_eq_mul_right hpos_j; linarith
          have h2d : 2 ∣ 2 ^ (i - j) := dvd_pow_self 2 (by omega)
          have : 2 ∣ kodd := by rw [hcan]; exact dvd_mul_of_dvd_right h2d _
          rcases hodd with ⟨r, rfl⟩; omega
      omega
    let m := k' * 2 ^ (w - (k + 1) - i')
    have hm_val : (k' : ℝ) / (2 : ℝ) ^ i' = ((m * 2 ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w := by
      have hpow : (2 : ℝ) ^ w =
          (2 : ℝ) ^ i' * (2 : ℝ) ^ (w - (k + 1) - i') * (2 : ℝ) ^ (k + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]; dsimp only [m]; push_cast
      have h1 : (0 : ℝ) < (2 : ℝ) ^ i' := by positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (w - (k + 1) - i') := by positivity
      have h3 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      field_simp [h1.ne', h2.ne', h3.ne']
    rw [hm_val] at hlo' hhi'
    have hm_ge : A ≤ m * 2 ^ (k + 1) := by
      exact_mod_cast (div_le_div_iff_of_pos_right hpw).mp hlo'
    have hm_le : m * 2 ^ (k + 1) ≤ B := by
      exact_mod_cast (div_le_div_iff_of_pos_right hpw).mp hhi'
    have hmq : m = q := by
      have hpos : 0 < 2 ^ (k + 1) := Nat.pos_of_ne_zero (by positivity)
      have h1 : q ≤ m := by
        rw [hA_decomp, hrem0, add_zero] at hm_ge
        exact Nat.le_of_mul_le_mul_right hm_ge hpos
      have h2 : m < q + 1 := by
        have : m * 2 ^ (k + 1) < (q + 1) * 2 ^ (k + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        exact Nat.lt_of_mul_lt_mul_right this
      omega
    have hEq' : (kodd : ℝ) / (2 : ℝ) ^ i = (k' : ℝ) / (2 : ℝ) ^ i' := by
      rw [heq, hm_val, hmq, hA_decomp, hrem0, add_zero]
    have hnat : kodd * 2 ^ i' = k' * 2 ^ i := by
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ i' := by positivity
      exact_mod_cast (div_eq_div_iff hp1.ne' hp2.ne').mp hEq'
    have hp : 2 ^ i = 2 ^ i' * 2 ^ (i - i') := by rw [← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hp] at hnat
    have hpos_i' : 0 < 2 ^ i' := Nat.pos_of_ne_zero (by positivity)
    have hcan : kodd = k' * 2 ^ (i - i') := by
      apply Nat.eq_of_mul_eq_mul_right hpos_i'; linarith
    have h2d : 2 ∣ 2 ^ (i - i') := dvd_pow_self 2 (by omega)
    have : 2 ∣ kodd := by rw [hcan]; exact dvd_mul_of_dvd_right h2d _
    rcases hodd with ⟨r, rfl⟩; omega
  · have hsep_eq : A - A % 2 ^ (k + 1) + 2 ^ k = (2 * q + 1) * 2 ^ k := by
      have hsub : A - A % 2 ^ (k + 1) = q * 2 ^ (k + 1) := by omega
      rw [hsub, pow_succ]
      ring
    have hsep_gt_A : A < (2 * q + 1) * 2 ^ k := by
      have : (2 * q + 1) * 2 ^ k = q * 2 ^ (k + 1) + 2 ^ k := by rw [pow_succ]; ring
      omega
    have hsep_le_B : (2 * q + 1) * 2 ^ k ≤ B := by
      have : (2 * q + 1) * 2 ^ k = q * 2 ^ (k + 1) + 2 ^ k := by rw [pow_succ]; ring
      omega
    rw [hsep_eq]
    refine ⟨by omega, lt_of_le_of_lt hsep_le_B hBw, w - k, 2 * q + 1, ?_, ?_⟩
    · have hval : ((2 * q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (w - k) =
          (((2 * q + 1) * 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ w := by
        have hpow : (2 : ℝ) ^ w = (2 : ℝ) ^ (w - k) * (2 : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkw.le]
        rw [hpow]; push_cast
        have h1 : (0 : ℝ) < (2 : ℝ) ^ (w - k) := by positivity
        have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        field_simp [h1.ne', h2.ne']
      rw [isMostSignificantSep1D_iff]
      refine ⟨by omega, ⟨q, rfl⟩, ?_, ?_, ?_⟩
      · rw [hval]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsep_gt_A.le) hpw.le
      · rw [hval]; exact div_le_div_of_nonneg_right (by exact_mod_cast hsep_le_B) hpw.le
      · intro i' k' _ _ hlo' hhi'
        by_contra hlt
        push Not at hlt
        let m := k' * 2 ^ (w - (k + 1) - i')
        have hm_val : (k' : ℝ) / (2 : ℝ) ^ i' = ((m * 2 ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w := by
          have hpow : (2 : ℝ) ^ w =
              (2 : ℝ) ^ i' * (2 : ℝ) ^ (w - (k + 1) - i') * (2 : ℝ) ^ (k + 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [hpow]; dsimp only [m]; push_cast
          have h1 : (0 : ℝ) < (2 : ℝ) ^ i' := by positivity
          have h2 : (0 : ℝ) < (2 : ℝ) ^ (w - (k + 1) - i') := by positivity
          have h3 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
          field_simp [h1.ne', h2.ne', h3.ne']
        rw [hm_val] at hlo' hhi'
        have hm_ge : A ≤ m * 2 ^ (k + 1) := by
          exact_mod_cast (div_le_div_iff_of_pos_right hpw).mp hlo'
        have hm_le : m * 2 ^ (k + 1) ≤ B := by
          exact_mod_cast (div_le_div_iff_of_pos_right hpw).mp hhi'
        have h1 : q < m := by
          have hrem_nz : A % 2 ^ (k + 1) ≠ 0 := hrem0
          have : q * 2 ^ (k + 1) < m * 2 ^ (k + 1) := by omega
          exact Nat.lt_of_mul_lt_mul_right this
        have h2 : m < q + 1 := by
          have : m * 2 ^ (k + 1) < (q + 1) * 2 ^ (k + 1) := by
            rw [Nat.add_mul, one_mul]; omega
          exact Nat.lt_of_mul_lt_mul_right this
        omega
    · have hpow : (2 : ℝ) ^ w = (2 : ℝ) ^ (w - k) * (2 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkw.le]
      rw [hpow]; push_cast
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (w - k) := by positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      field_simp [h1.ne', h2.ne']

/-- Straight-line unit-RAM program (`8` registers, `≤ 12` steps) computing the most significant
separator `findMostSignificantSepWord A B` (`main.tex:419-430`).
Input: `r0 = A`, `r1 = B`. Output: `r0 = findMostSignificantSepWord A B`. -/
def findMostSignificantSeparatorCode : Code unitRAMBitBasis 8 :=
  .seq (uBin .xor 2 0 1)
  (.seq (uMsb 2 2)
  (.seq (uPow2 3 2)
  (.seq (.op (.const 4 1))
  (.seq (uBin .sub 5 3 4)
  (.seq (uBin .or 5 5 3)
  (.seq (uBin .and 6 0 5)
  (.seq (.op (.const 7 0))
  (.branch (.eq 6 7)
    (.op (.copy 0 0))
    (.seq (uBin .sub 0 0 6) (uBin .add 0 0 3))))))))))

private lemma exec_uBin {r w : ℕ} {f : BinOp} {d i j : Fin r} {x : Data r}
    (hfit : Fits w (f.eval (x.regs i) (x.regs j))) :
    ExecWithin w (uBin f d i j) x (x.set d (f.eval (x.regs i) (x.regs j))) 1 :=
  ExecWithin.alu (B := unitRAMBitBasis) (f := UnitRAMOp.bin f)
    (args := fun idx ↦ if idx.val = 0 then i else j)
    (by simp [unitRAMBitBasis, UnitRAMOp.eval]) hfit

private lemma exec_uMsb {r w : ℕ} {d i : Fin r} {x : Data r}
    (hfit : Fits w (Nat.log 2 (x.regs i))) :
    ExecWithin w (uMsb d i) x (x.set d (Nat.log 2 (x.regs i))) 1 :=
  ExecWithin.alu (B := unitRAMBitBasis) (f := UnitRAMOp.msb) (args := fun _ ↦ i)
    (by simp [unitRAMBitBasis, UnitRAMOp.eval]) hfit

private lemma exec_uPow2 {r w : ℕ} {d i : Fin r} {x : Data r}
    (hi : x.regs i < w) :
    ExecWithin w (uPow2 d i) x (x.set d (2 ^ x.regs i)) 1 :=
  ExecWithin.alu (B := unitRAMBitBasis) (f := UnitRAMOp.pow2) (args := fun _ ↦ i)
    (by simp [unitRAMBitBasis, UnitRAMOp.eval, hi])
    (fits_iff.mpr (Nat.pow_lt_pow_right (by omega) hi))

/-- Lemma `lemma:find_most_significant_separator` (`main.tex:419-430`): under the unit RAM model
(`unitRAMBitBasis`), `findMostSignificantSeparatorCode` computes the exact most significant
separator of `[A / 2^w, B / 2^w]` in at most `12` (`O(1)`) steps. -/
theorem lemma_find_most_significant_separator {w A B : ℕ} (hw : 1 ≤ w)
    (hA0 : 0 < A) (hAB : A < B) (hBw : B < 2 ^ w) (x : Data 8)
    (hx0 : x.regs 0 = A) (hx1 : x.regs 1 = B) :
    ∃ y, ExecWithin w findMostSignificantSeparatorCode x y 12 ∧
      y.regs 0 = findMostSignificantSepWord A B ∧
      ∃ i k, IsMostSignificantSep1D ((A : ℝ) / (2 : ℝ) ^ w) ((B : ℝ) / (2 : ℝ) ^ w) i k ∧
        (k : ℝ) / (2 : ℝ) ^ i = (y.regs 0 : ℝ) / (2 : ℝ) ^ w := by
  have hAw : A < 2 ^ w := lt_trans hAB hBw
  have hxor_lt : A ^^^ B < 2 ^ w := xor_lt_two_pow_of_lt hAw hBw
  have hxor_ne : A ^^^ B ≠ 0 := xor_ne_zero_of_ne hAB.ne
  let k := Nat.log 2 (A ^^^ B)
  have hpow_le : 2 ^ k ≤ A ^^^ B := Nat.pow_log_le_self 2 hxor_ne
  have hkw : k < w := by
    by_contra hge
    have : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpk_lt : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by omega) hkw
  have hmask_eq : ((2 ^ k - 1) ||| 2 ^ k) = 2 ^ (k + 1) - 1 := mask_eq_pow_sub_one k
  have hmask_lt : ((2 ^ k - 1) ||| 2 ^ k) < 2 ^ w := by
    rw [hmask_eq]
    have h1 : 2 ^ (k + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 0 < 2 ^ (k + 1) := Nat.pos_of_ne_zero (by positivity)
    omega
  let rem := A &&& ((2 ^ k - 1) ||| 2 ^ k)
  have hrem_le : rem ≤ A := Nat.and_le_left
  have hrem_lt : rem < 2 ^ w := lt_of_le_of_lt hrem_le hAw
  have hspec := findMostSignificantSepWord_spec hA0 hAB hBw
  let x1 := x.set 2 (A ^^^ B)
  let x2 := x1.set 2 k
  let x3 := x2.set 3 (2 ^ k)
  let x4 := x3.set 4 1
  let x5 := x4.set 5 (2 ^ k - 1)
  let x6 := x5.set 5 ((2 ^ k - 1) ||| 2 ^ k)
  let x7 := x6.set 6 rem
  let x8 := x7.set 7 0
  have h1 : ExecWithin w (uBin .xor 2 0 1) x x1 1 := by
    have := exec_uBin (w := w) (f := .xor) (d := 2) (i := 0) (j := 1) (x := x)
      (by simpa [BinOp.eval, hx0, hx1, fits_iff] using hxor_lt)
    simpa [x1, BinOp.eval, hx0, hx1] using this
  have h2 : ExecWithin w (uMsb 2 2) x1 x2 1 := by
    have hk_fit : Fits w k := fits_iff.mpr (lt_trans hkw Nat.lt_two_pow_self)
    have := exec_uMsb (w := w) (d := 2) (i := 2) (x := x1) (by simpa [x1] using hk_fit)
    simpa [x2, x1, k] using this
  have h3 : ExecWithin w (uPow2 3 2) x2 x3 1 := by
    have := exec_uPow2 (w := w) (d := 3) (i := 2) (x := x2) (by simpa [x2] using hkw)
    simpa [x3, x2] using this
  have h4 : ExecWithin (B := unitRAMBitBasis) w (.op (.const 4 1)) x3 x4 1 :=
    ExecWithin.const (fits_one (by omega))
  have h5 : ExecWithin w (uBin .sub 5 3 4) x4 x5 1 := by
    have hfit : Fits w (2 ^ k - 1) := fits_iff.mpr (by omega)
    have := exec_uBin (w := w) (f := .sub) (d := 5) (i := 3) (j := 4) (x := x4)
      (by simpa [x4, x3, BinOp.eval] using hfit)
    simpa [x5, x4, x3, BinOp.eval] using this
  have h6 : ExecWithin w (uBin .or 5 5 3) x5 x6 1 := by
    have := exec_uBin (w := w) (f := .or) (d := 5) (i := 5) (j := 3) (x := x5)
      (by simpa [x5, x4, x3, BinOp.eval, fits_iff] using hmask_lt)
    simpa [x6, x5, x4, x3, BinOp.eval] using this
  have h7 : ExecWithin w (uBin .and 6 0 5) x6 x7 1 := by
    have := exec_uBin (w := w) (f := .and) (d := 6) (i := 0) (j := 5) (x := x6)
      (by simpa [x6, x5, x4, x3, x2, x1, hx0, BinOp.eval, fits_iff] using hrem_lt)
    simpa [x7, x6, x5, x4, x3, x2, x1, hx0, BinOp.eval, rem] using this
  have h8 : ExecWithin (B := unitRAMBitBasis) w (.op (.const 7 0)) x7 x8 1 :=
    ExecWithin.const (fits_zero w)
  by_cases hrem0 : rem = 0
  · have hcond : (Cond.eq (r := 8) 6 7).Holds x8 := by
      rw [Cond.holds_eq]; simp [x8, x7, hrem0]
    have hbr : ExecWithin (B := unitRAMBitBasis) w (.branch (.eq 6 7) (.op (.copy 0 0))
        (.seq (uBin .sub 0 0 6) (uBin .add 0 0 3))) x8 (x8.set 0 (x8.regs 0)) 2 :=
      ExecWithin.branch_pos hcond ExecWithin.copy
    refine ⟨x8.set 0 (x8.regs 0), ?_, ?_, ?_⟩
    · unfold findMostSignificantSeparatorCode
      exact (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq hbr)))))))).mono
        (by omega)
    · simp [x8, x7, x6, x5, x4, x3, x2, x1, hx0, findMostSignificantSepWord, k, rem, hrem0]
    · rcases hspec.2.2 with ⟨i, k', hsep, heq⟩
      refine ⟨i, k', hsep, ?_⟩
      simpa [x8, x7, x6, x5, x4, x3, x2, x1, hx0, findMostSignificantSepWord, k, rem, hrem0]
        using heq
  · have hcond : ¬ (Cond.eq (r := 8) 6 7).Holds x8 := by
      rw [Cond.holds_eq]; simp [x8, x7, hrem0]
    let x9 := x8.set 0 (A - rem)
    let x10 := x9.set 0 ((A - rem) + 2 ^ k)
    have h9 : ExecWithin w (uBin .sub 0 0 6) x8 x9 1 := by
      have hfit : Fits w (A - rem) := fits_iff.mpr (by omega)
      have := exec_uBin (w := w) (f := .sub) (d := 0) (i := 0) (j := 6) (x := x8)
        (by simpa [x8, x7, x6, x5, x4, x3, x2, x1, hx0, BinOp.eval] using hfit)
      simpa [x9, x8, x7, x6, x5, x4, x3, x2, x1, hx0, BinOp.eval] using this
    have h10 : ExecWithin w (uBin .add 0 0 3) x9 x10 1 := by
      have hfit : Fits w ((A - rem) + 2 ^ k) := by
        rw [fits_iff]
        have hlt := hspec.2.1
        simpa [findMostSignificantSepWord, k, rem, hrem0] using hlt
      have := exec_uBin (w := w) (f := .add) (d := 0) (i := 0) (j := 3) (x := x9)
        (by simpa [x9, x8, x7, x6, x5, x4, x3, BinOp.eval] using hfit)
      simpa [x10, x9, x8, x7, x6, x5, x4, x3, BinOp.eval] using this
    have hbr : ExecWithin (B := unitRAMBitBasis) w (.branch (.eq 6 7) (.op (.copy 0 0))
        (.seq (uBin .sub 0 0 6) (uBin .add 0 0 3))) x8 x10 4 :=
      ExecWithin.branch_neg hcond (h9.seq h10)
    refine ⟨x10, ?_, ?_, ?_⟩
    · unfold findMostSignificantSeparatorCode
      exact (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq hbr)))))))).mono
        (by omega)
    · simp [x10, findMostSignificantSepWord, k, rem, hrem0]
    · rcases hspec.2.2 with ⟨i, k', hsep, heq⟩
      refine ⟨i, k', hsep, ?_⟩
      simpa [x10, findMostSignificantSepWord, k, rem, hrem0] using heq

/-- `w`-bit fixed-point bottom-left `x`-coordinate `c.ix * 2^(w - c.level)` of a canonical square
of level `≤ w`. -/
def CanonicalSquare.fixedX (w : ℕ) (c : CanonicalSquare) : ℕ :=
  c.ix * 2 ^ (w - c.level)

/-- `w`-bit fixed-point bottom-left `y`-coordinate `c.iy * 2^(w - c.level)` of a canonical square
of level `≤ w`. -/
def CanonicalSquare.fixedY (w : ℕ) (c : CanonicalSquare) : ℕ :=
  c.iy * 2 ^ (w - c.level)

lemma CanonicalSquare.fixedX_lt {w : ℕ} {c : CanonicalSquare} (h : c.level ≤ w) :
    c.fixedX w < 2 ^ w := by
  unfold fixedX
  have hpow : 2 ^ w = 2 ^ c.level * 2 ^ (w - c.level) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_right c.hx (Nat.pos_of_ne_zero (by positivity))

lemma CanonicalSquare.fixedY_lt {w : ℕ} {c : CanonicalSquare} (h : c.level ≤ w) :
    c.fixedY w < 2 ^ w := by
  unfold fixedY
  have hpow : 2 ^ w = 2 ^ c.level * 2 ^ (w - c.level) := by rw [← pow_add, Nat.add_sub_of_le h]
  rw [hpow]
  exact Nat.mul_lt_mul_of_pos_right c.hy (Nat.pos_of_ne_zero (by positivity))

lemma CanonicalSquare.fixed_div_eq {w : ℕ} {c : CanonicalSquare} (h : c.level ≤ w)
    {d : ℕ} (hd : d < c.level) :
    c.fixedX w / 2 ^ (w - 1 - d) = c.ix / 2 ^ (c.level - 1 - d) ∧
      c.fixedY w / 2 ^ (w - 1 - d) = c.iy / 2 ^ (c.level - 1 - d) := by
  have h1 : w - 1 - d = (w - c.level) + (c.level - 1 - d) := by omega
  have hpos : 0 < 2 ^ (w - c.level) := Nat.pos_of_ne_zero (by positivity)
  constructor
  · unfold fixedX
    rw [h1, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpos]
  · unfold fixedY
    rw [h1, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpos]

/-- `O(1)` bit-twiddling formula for the LCA level of two canonical squares of level `≤ w`
(`main.tex:742-746`). -/
def lcaLevelWord (w l₁ x₁ y₁ l₂ x₂ y₂ : ℕ) : ℕ :=
  let m := min l₁ l₂
  let dxy := (x₁ ^^^ x₂) ||| (y₁ ^^^ y₂)
  if dxy = 0 then m else min m (w - 1 - Nat.log 2 dxy)

/-- `O(1)` bit-twiddling formula for strict `Z`-order `c₁ < c₂` of two canonical squares of level
`≤ w` (`main.tex:744-746`). -/
def zOrderLTWord (w l₁ x₁ y₁ l₂ x₂ y₂ : ℕ) : ℕ :=
  let m := min l₁ l₂
  let dxy := (x₁ ^^^ x₂) ||| (y₁ ^^^ y₂)
  if dxy = 0 then
    if l₁ < l₂ then 1 else 0
  else
    let b := Nat.log 2 dxy
    let divDepth := w - 1 - b
    if divDepth < m then
      let p := 2 ^ b
      let q₁ := 2 * ((y₁ / p) % 2) + (x₁ / p) % 2
      let q₂ := 2 * ((y₂ / p) % 2) + (x₂ / p) % 2
      if q₁ < q₂ then 1 else 0
    else
      if l₁ < l₂ then 1 else 0

private lemma lcp_length_eq_lcaLevelWord {w : ℕ} {c₁ c₂ : CanonicalSquare}
    (h1 : c₁.level ≤ w) (h2 : c₂.level ≤ w) :
    (c₁.lca c₂).level =
      lcaLevelWord w c₁.level (c₁.fixedX w) (c₁.fixedY w) c₂.level (c₂.fixedX w) (c₂.fixedY w) := by
  have hlen_lca : (c₁.lca c₂).level = (CanonicalSquare.lcp c₁.toPath c₂.toPath).length := by
    rw [← CanonicalSquare.toPath_length, CanonicalSquare.toPath_lca]
  rw [hlen_lca]
  have hget_agree : ∀ d (hd : d < min c₁.level c₂.level),
      (c₁.toPath[d]'(by
          rw [CanonicalSquare.toPath_length]; exact lt_of_lt_of_le hd (min_le_left _ _)) =
        c₂.toPath[d]'(by
          rw [CanonicalSquare.toPath_length]; exact lt_of_lt_of_le hd (min_le_right _ _))) ↔
      ((c₁.fixedX w).testBit (w - 1 - d) = (c₂.fixedX w).testBit (w - 1 - d) ∧
        (c₁.fixedY w).testBit (w - 1 - d) = (c₂.fixedY w).testBit (w - 1 - d)) := by
    intro d hd
    have hd1 : d < c₁.level := lt_of_lt_of_le hd (min_le_left _ _)
    have hd2 : d < c₂.level := lt_of_lt_of_le hd (min_le_right _ _)
    have hg1 := CanonicalSquare.toPath_getElem_eq hd1
    have hg2 := CanonicalSquare.toPath_getElem_eq hd2
    have hf1 := CanonicalSquare.fixed_div_eq h1 hd1
    have hf2 := CanonicalSquare.fixed_div_eq h2 hd2
    rw [← hf1.1, ← hf1.2] at hg1
    rw [← hf2.1, ← hf2.2] at hg2
    rw [Fin.ext_iff, hg1, hg2, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hx1 : (c₁.fixedX w / 2 ^ (w - 1 - d)) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hx2 : (c₂.fixedX w / 2 ^ (w - 1 - d)) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hy1 : (c₁.fixedY w / 2 ^ (w - 1 - d)) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hy2 : (c₂.fixedY w / 2 ^ (w - 1 - d)) % 2 < 2 := Nat.mod_lt _ (by omega)
    constructor
    · intro h
      have hxe : (c₁.fixedX w / 2 ^ (w - 1 - d)) % 2 = (c₂.fixedX w / 2 ^ (w - 1 - d)) % 2 := by
        omega
      have hye : (c₁.fixedY w / 2 ^ (w - 1 - d)) % 2 = (c₂.fixedY w / 2 ^ (w - 1 - d)) % 2 := by
        omega
      rw [hxe, hye]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hx, hy⟩
      have hxe : (c₁.fixedX w / 2 ^ (w - 1 - d)) % 2 = (c₂.fixedX w / 2 ^ (w - 1 - d)) % 2 := by
        by_contra hne; simp at hx; omega
      have hye : (c₁.fixedY w / 2 ^ (w - 1 - d)) % 2 = (c₂.fixedY w / 2 ^ (w - 1 - d)) % 2 := by
        by_contra hne; simp at hy; omega
      omega
  have hlcp_char : ∀ (p q : List (Fin 4)) (L : ℕ) (hL : L ≤ min p.length q.length),
      (∀ d (hd : d < L), p[d]'(lt_of_lt_of_le (lt_of_lt_of_le hd hL) (min_le_left _ _)) =
        q[d]'(lt_of_lt_of_le (lt_of_lt_of_le hd hL) (min_le_right _ _))) →
      (L = min p.length q.length ∨ ∃ hL' : L < min p.length q.length,
        p[L]'(lt_of_lt_of_le hL' (min_le_left _ _)) ≠
        q[L]'(lt_of_lt_of_le hL' (min_le_right _ _))) →
      (CanonicalSquare.lcp p q).length = L := by
    intro p
    induction p with
    | nil =>
      intro q L hL _ _
      simp only [List.length_nil, Nat.zero_min, Nat.le_zero] at hL
      subst hL
      rw [CanonicalSquare.lcp_nil_left]; rfl
    | cons a as ih =>
      intro q L hL hall hend
      cases q with
      | nil =>
        simp only [List.length_nil, Nat.min_zero, Nat.le_zero] at hL
        subst hL
        rw [CanonicalSquare.lcp_nil_right]; rfl
      | cons b bs =>
        cases L with
        | zero =>
          rcases hend with h0 | ⟨_, hne⟩
          · simp at h0
          · simp only [List.getElem_cons_zero] at hne
            rw [CanonicalSquare.lcp_cons_cons]; simp [hne]
        | succ L' =>
          have hab : a = b := hall 0 (Nat.zero_lt_succ L')
          subst hab
          rw [CanonicalSquare.lcp_cons_cons]; simp only [↓reduceIte, List.length_cons]
          congr 1
          apply ih bs L' (by simp at hL; omega)
          · intro d hd
            simpa using hall (d + 1) (Nat.succ_lt_succ hd)
          · rcases hend with hmin | ⟨hlt, hne⟩
            · left; simp at hmin; omega
            · right; exact ⟨by simp at hlt; omega, by simpa using hne⟩
  let dxy := (c₁.fixedX w ^^^ c₂.fixedX w) ||| (c₁.fixedY w ^^^ c₂.fixedY w)
  have hdxy_lt : dxy < 2 ^ w := by
    apply Nat.or_lt_two_pow
    · exact xor_lt_two_pow_of_lt (CanonicalSquare.fixedX_lt h1) (CanonicalSquare.fixedX_lt h2)
    · exact xor_lt_two_pow_of_lt (CanonicalSquare.fixedY_lt h1) (CanonicalSquare.fixedY_lt h2)
  have hdxy_bit : ∀ j, dxy.testBit j = false ↔
      (c₁.fixedX w).testBit j = (c₂.fixedX w).testBit j ∧
        (c₁.fixedY w).testBit j = (c₂.fixedY w).testBit j := by
    intro j
    simp only [dxy, Nat.testBit_or, Nat.testBit_xor, Bool.or_eq_false_iff]
    cases (c₁.fixedX w).testBit j <;> cases (c₂.fixedX w).testBit j <;>
      cases (c₁.fixedY w).testBit j <;> cases (c₂.fixedY w).testBit j <;> simp
  unfold lcaLevelWord
  change (CanonicalSquare.lcp c₁.toPath c₂.toPath).length =
    if dxy = 0 then min c₁.level c₂.level else min (min c₁.level c₂.level) (w - 1 - Nat.log 2 dxy)
  split_ifs with h0
  · refine hlcp_char c₁.toPath c₂.toPath (min c₁.level c₂.level)
      (by rw [CanonicalSquare.toPath_length, CanonicalSquare.toPath_length]) ?_ ?_
    · intro d hd
      rw [hget_agree d hd, ← hdxy_bit, h0]
      simp
    · left; rw [CanonicalSquare.toPath_length, CanonicalSquare.toPath_length]
  · let b := Nat.log 2 dxy
    have hbw : b < w := by
      by_contra hge
      have h1' : 2 ^ w ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      have h2' : 2 ^ b ≤ dxy := Nat.pow_log_le_self 2 h0
      omega
    have hlt_succ : dxy < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have hbit_b : dxy.testBit b = true := by
      have hpos : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
      have hge1 : 1 ≤ dxy / 2 ^ b :=
        (Nat.le_div_iff_mul_le hpos).mpr (by simpa using Nat.pow_log_le_self 2 h0)
      have hlt2 : dxy / 2 ^ b < 2 := by
        rw [Nat.div_lt_iff_lt_mul hpos]; simpa [pow_succ'] using hlt_succ
      rw [Nat.testBit_eq_decide_div_mod_eq, show dxy / 2 ^ b = 1 by omega]
      rfl
    refine hlcp_char c₁.toPath c₂.toPath (min (min c₁.level c₂.level) (w - 1 - b))
      (by rw [CanonicalSquare.toPath_length, CanonicalSquare.toPath_length]; exact min_le_left _ _)
      ?_ ?_
    · intro d hd
      have hdm : d < min c₁.level c₂.level := lt_of_lt_of_le hd (min_le_left _ _)
      have hdb : b + 1 ≤ w - 1 - d := by
        have := lt_of_lt_of_le hd (min_le_right _ _); omega
      rw [hget_agree d hdm, ← hdxy_bit]
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hlt_succ (Nat.pow_le_pow_right (by omega) hdb)
    · by_cases hcmp : min c₁.level c₂.level ≤ w - 1 - b
      · left
        rw [min_eq_left hcmp, CanonicalSquare.toPath_length, CanonicalSquare.toPath_length]
      · right
        have hltm : w - 1 - b < min c₁.level c₂.level := by omega
        refine ⟨by simp only [CanonicalSquare.toPath_length, min_eq_right hltm.le]; exact hltm, ?_⟩
        simp only [min_eq_right hltm.le]
        intro heq
        have hagree := (hget_agree (w - 1 - b) hltm).mp heq
        have hbf : dxy.testBit (w - 1 - (w - 1 - b)) = false := (hdxy_bit _).mpr hagree
        rw [show w - 1 - (w - 1 - b) = b by omega] at hbf
        rw [hbit_b] at hbf
        exact Bool.noConfusion hbf

/-- Correctness of the `O(1)` bit-twiddling LCA and `Z`-order formulas (`main.tex:744-746`). -/
theorem harPeled_cor_2_17_correct {w : ℕ} {c₁ c₂ : CanonicalSquare}
    (h1 : c₁.level ≤ w) (h2 : c₂.level ≤ w) :
    let L := lcaLevelWord w c₁.level (c₁.fixedX w) (c₁.fixedY w)
      c₂.level (c₂.fixedX w) (c₂.fixedY w)
    (c₁.lca c₂).level = L ∧
      (c₁.lca c₂).ix = c₁.fixedX w / 2 ^ (w - L) ∧
      (c₁.lca c₂).iy = c₁.fixedY w / 2 ^ (w - L) ∧
      (zOrderLTWord w c₁.level (c₁.fixedX w) (c₁.fixedY w)
        c₂.level (c₂.fixedX w) (c₂.fixedY w) = 1 ↔ c₁ < c₂) := by
  have hL : (c₁.lca c₂).level =
      lcaLevelWord w c₁.level (c₁.fixedX w) (c₁.fixedY w) c₂.level (c₂.fixedX w) (c₂.fixedY w) :=
    lcp_length_eq_lcaLevelWord h1 h2
  have hpre1 := CanonicalSquare.lca_isPrefix_left c₁ c₂
  have hdiv1 := CanonicalSquare.isPrefix_toPath_iff_div.mp hpre1
  have hpos_w1 : 0 < 2 ^ (w - c₁.level) := Nat.pos_of_ne_zero (by positivity)
  have hix : (c₁.lca c₂).ix = c₁.fixedX w / 2 ^ (w - (c₁.lca c₂).level) := by
    rw [← hdiv1.2.1]
    unfold CanonicalSquare.fixedX
    have hsub : w - (c₁.lca c₂).level = (w - c₁.level) + (c₁.level - (c₁.lca c₂).level) := by omega
    rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpos_w1]
  have hiy : (c₁.lca c₂).iy = c₁.fixedY w / 2 ^ (w - (c₁.lca c₂).level) := by
    rw [← hdiv1.2.2]
    unfold CanonicalSquare.fixedY
    have hsub : w - (c₁.lca c₂).level = (w - c₁.level) + (c₁.level - (c₁.lca c₂).level) := by omega
    rw [hsub, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpos_w1]
  refine ⟨hL, by rw [← hL]; exact hix, by rw [← hL]; exact hiy, ?_⟩
  let dxy := (c₁.fixedX w ^^^ c₂.fixedX w) ||| (c₁.fixedY w ^^^ c₂.fixedY w)
  have hpre2 := CanonicalSquare.lca_isPrefix_right c₁ c₂
  have hlen_lca : (c₁.lca c₂).toPath.length = (c₁.lca c₂).level := CanonicalSquare.toPath_length _
  rcases hpre1 with ⟨t₁, ht₁⟩
  rcases hpre2 with ⟨t₂, ht₂⟩
  have hpathLT : (c₁ < c₂) ↔ CanonicalSquare.pathLT t₁ t₂ = true := by
    rw [CanonicalSquare.lt_iff_pathLT, ← ht₁, ← ht₂, CanonicalSquare.pathLT_append_iff]
  rw [hpathLT]
  have ht1_len : t₁.length = c₁.level - (c₁.lca c₂).level := by
    have := congrArg List.length ht₁
    simp only [List.length_append, CanonicalSquare.toPath_length] at this
    omega
  have ht2_len : t₂.length = c₂.level - (c₁.lca c₂).level := by
    have := congrArg List.length ht₂
    simp only [List.length_append, CanonicalSquare.toPath_length] at this
    omega
  unfold zOrderLTWord
  change (if dxy = 0 then (if c₁.level < c₂.level then 1 else 0)
    else
      let b := Nat.log 2 dxy
      let divDepth := w - 1 - b
      if divDepth < min c₁.level c₂.level then
        let p := 2 ^ b
        let q₁ := 2 * ((c₁.fixedY w / p) % 2) + (c₁.fixedX w / p) % 2
        let q₂ := 2 * ((c₂.fixedY w / p) % 2) + (c₂.fixedX w / p) % 2
        if q₁ < q₂ then 1 else 0
      else if c₁.level < c₂.level then 1 else 0) = 1 ↔ CanonicalSquare.pathLT t₁ t₂ = true
  have hprefix_case : (c₁.lca c₂).level = min c₁.level c₂.level →
      ((if c₁.level < c₂.level then 1 else 0) = 1 ↔ CanonicalSquare.pathLT t₁ t₂ = true) := by
    intro hlca_min
    by_cases hlt1 : c₁.level < c₂.level
    · have hlca_m : (c₁.lca c₂).level = c₁.level := by rw [hlca_min, min_eq_left hlt1.le]
      have ht1_nil : t₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      cases t₂ with
      | nil => simp at ht2_len; omega
      | cons b₂ r₂ => simp [hlt1, ht1_nil, CanonicalSquare.pathLT_nil_cons]
    · have hlca_m : (c₁.lca c₂).level = c₂.level := by
        rw [hlca_min, min_eq_right (show c₂.level ≤ c₁.level by omega)]
      have ht2_nil : t₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      cases t₁ with
      | nil => simp [hlt1, ht2_nil, CanonicalSquare.pathLT_irrefl]
      | cons a₁ r₁ => simp [hlt1, ht2_nil, CanonicalSquare.pathLT_cons_nil]
  by_cases h0 : dxy = 0
  · simp only [h0, ↓reduceIte]
    apply hprefix_case
    rw [hL]; unfold lcaLevelWord; simp [dxy, h0]
  · simp only [h0, ↓reduceIte]
    let b := Nat.log 2 dxy
    have hbw : b < w := by
      by_contra hge
      have h1' : 2 ^ w ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      have hdxy_lt : dxy < 2 ^ w := Nat.or_lt_two_pow
        (xor_lt_two_pow_of_lt (CanonicalSquare.fixedX_lt h1) (CanonicalSquare.fixedX_lt h2))
        (xor_lt_two_pow_of_lt (CanonicalSquare.fixedY_lt h1) (CanonicalSquare.fixedY_lt h2))
      have h2' : 2 ^ b ≤ dxy := Nat.pow_log_le_self 2 h0
      omega
    by_cases hdiv : w - 1 - b < min c₁.level c₂.level
    · simp only [b, hdiv, ↓reduceIte]
      have hlca_d : (c₁.lca c₂).level = w - 1 - b := by
        rw [hL]; unfold lcaLevelWord
        simp only [dxy, h0, ↓reduceIte]
        exact min_eq_right hdiv.le
      have hlt_c1 : w - 1 - b < c₁.level := lt_of_lt_of_le hdiv (min_le_left _ _)
      have hlt_c2 : w - 1 - b < c₂.level := lt_of_lt_of_le hdiv (min_le_right _ _)
      cases t₁ with
      | nil => simp at ht1_len; omega
      | cons a₁ r₁ =>
        cases t₂ with
        | nil => simp at ht2_len; omega
        | cons a₂ r₂ =>
          have ha1 : a₁.val = 2 * ((c₁.fixedY w / 2 ^ b) % 2) + (c₁.fixedX w / 2 ^ b) % 2 := by
            have hg := CanonicalSquare.toPath_getElem_eq hlt_c1
            have hf := CanonicalSquare.fixed_div_eq h1 hlt_c1
            rw [show w - 1 - (w - 1 - b) = b by omega] at hf
            rw [← hf.1, ← hf.2] at hg
            have hget : c₁.toPath[w - 1 - b]'(by rw [CanonicalSquare.toPath_length]; exact hlt_c1) =
                a₁ := by
              simp only [← ht₁, List.getElem_append_right (by rw [hlen_lca, hlca_d]),
                hlen_lca, hlca_d, Nat.sub_self, List.getElem_cons_zero]
            rwa [hget] at hg
          have ha2 : a₂.val = 2 * ((c₂.fixedY w / 2 ^ b) % 2) + (c₂.fixedX w / 2 ^ b) % 2 := by
            have hg := CanonicalSquare.toPath_getElem_eq hlt_c2
            have hf := CanonicalSquare.fixed_div_eq h2 hlt_c2
            rw [show w - 1 - (w - 1 - b) = b by omega] at hf
            rw [← hf.1, ← hf.2] at hg
            have hget : c₂.toPath[w - 1 - b]'(by rw [CanonicalSquare.toPath_length]; exact hlt_c2) =
                a₂ := by
              simp only [← ht₂, List.getElem_append_right (by rw [hlen_lca, hlca_d]),
                hlen_lca, hlca_d, Nat.sub_self, List.getElem_cons_zero]
            rwa [hget] at hg
          have hne_a : a₁ ≠ a₂ := by
            intro heq
            subst heq
            have hpre_more : (c₁.lca c₂).toPath ++ [a₁] <+: (c₁.lca c₂).toPath := by
              conv_rhs => rw [CanonicalSquare.toPath_lca]
              rw [CanonicalSquare.isPrefix_lcp_iff]
              exact ⟨⟨r₁, by simpa [List.append_assoc] using ht₁⟩,
                ⟨r₂, by simpa [List.append_assoc] using ht₂⟩⟩
            have := hpre_more.length_le
            simp at this
          have hne_val : a₁.val ≠ a₂.val := fun hv ↦ hne_a (Fin.ext hv)
          rw [CanonicalSquare.pathLT_cons_cons, ← ha1, ← ha2]
          by_cases hlt_a : a₁.val < a₂.val
          · simp [hlt_a]
          · simp [hlt_a, hne_val]
    · simp only [b, hdiv, ↓reduceIte]
      apply hprefix_case
      rw [hL]; unfold lcaLevelWord
      simp only [dxy, h0, ↓reduceIte]
      dsimp only [b, dxy] at hdiv
      exact min_eq_left (by omega)

/-- Straight-line unit-RAM program (`16` registers, `≤ 35` steps) computing the `Z`-order
comparison `zOrderLTWord` (`main.tex:744-746`).
Inputs: `r0 = l₁`, `r1 = x₁`, `r2 = y₁`, `r3 = l₂`, `r4 = x₂`, `r5 = y₂`. Output: `r0 ∈ {0, 1}`. -/
def zOrderCompareCode : Code unitRAMBitBasis 16 :=
  .seq (.branch (.lt 0 3) (.op (.copy 6 0)) (.op (.copy 6 3)))
  (.seq (uBin .xor 7 1 4)
  (.seq (uBin .xor 8 2 5)
  (.seq (uBin .or 7 7 8)
  (.seq (.op (.const 8 0))
  (.branch (.eq 7 8)
    (.branch (.lt 0 3) (.op (.const 0 1)) (.op (.const 0 0)))
    (.seq (uMsb 9 7)
    (.seq (uWidth 10)
    (.seq (.op (.const 11 1))
    (.seq (uBin .sub 10 10 11)
    (.seq (uBin .sub 10 10 9)
    (.branch (.lt 10 6)
      (.seq (uPow2 11 9)
      (.seq (.op (.const 12 2))
      (.seq (uBin .div 13 2 11)
      (.seq (uBin .mod 13 13 12)
      (.seq (uBin .mul 13 12 13)
      (.seq (uBin .div 14 1 11)
      (.seq (uBin .mod 14 14 12)
      (.seq (uBin .add 13 13 14)
      (.seq (uBin .div 14 5 11)
      (.seq (uBin .mod 14 14 12)
      (.seq (uBin .mul 14 12 14)
      (.seq (uBin .div 15 4 11)
      (.seq (uBin .mod 15 15 12)
      (.seq (uBin .add 14 14 15)
      (.branch (.lt 13 14) (.op (.const 0 1)) (.op (.const 0 0)))))))))))))))))
      (.branch (.lt 0 3) (.op (.const 0 1)) (.op (.const 0 0))))))))))))))

/-- Har-Peled Corollary 2.17 (`main.tex:744-746`): under the unit RAM model (`unitRAMBitBasis`),
`zOrderCompareCode` resolves the `Z`-order `c₁ < c₂` of any two canonical squares of level `≤ w`
(`w ≥ 2`) in at most `35` (`O(1)`) steps, and `lcaLevelWord` yields their LCA in `O(1)` operations.
-/
theorem harPeled_cor_2_17 {w : ℕ} (hw : 2 ≤ w) {c₁ c₂ : CanonicalSquare}
    (h1 : c₁.level ≤ w) (h2 : c₂.level ≤ w) (x : Data 16)
    (h0 : x.regs 0 = c₁.level) (h1' : x.regs 1 = c₁.fixedX w) (h2' : x.regs 2 = c₁.fixedY w)
    (h3 : x.regs 3 = c₂.level) (h4 : x.regs 4 = c₂.fixedX w) (h5 : x.regs 5 = c₂.fixedY w) :
    ∃ y, ExecWithin w zOrderCompareCode x y 35 ∧ (y.regs 0 = 1 ↔ c₁ < c₂) := by
  have hw1 : 1 ≤ w := by omega
  have h2w : 2 < 2 ^ w := by
    calc 2 < 4 := by omega
      _ = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hx1_lt : c₁.fixedX w < 2 ^ w := CanonicalSquare.fixedX_lt h1
  have hy1_lt : c₁.fixedY w < 2 ^ w := CanonicalSquare.fixedY_lt h1
  have hx2_lt : c₂.fixedX w < 2 ^ w := CanonicalSquare.fixedX_lt h2
  have hy2_lt : c₂.fixedY w < 2 ^ w := CanonicalSquare.fixedY_lt h2
  have hdx_lt : c₁.fixedX w ^^^ c₂.fixedX w < 2 ^ w := xor_lt_two_pow_of_lt hx1_lt hx2_lt
  have hdy_lt : c₁.fixedY w ^^^ c₂.fixedY w < 2 ^ w := xor_lt_two_pow_of_lt hy1_lt hy2_lt
  let dxy := (c₁.fixedX w ^^^ c₂.fixedX w) ||| (c₁.fixedY w ^^^ c₂.fixedY w)
  have hdxy_lt : dxy < 2 ^ w := Nat.or_lt_two_pow hdx_lt hdy_lt
  let m := min c₁.level c₂.level
  let x1 := x.set 6 m
  have hex1 : ExecWithin (B := unitRAMBitBasis) w
      (.branch (.lt 0 3) (.op (.copy 6 0)) (.op (.copy 6 3))) x x1 3 := by
    by_cases hlt : c₁.level < c₂.level
    · have hc : (Cond.lt (r := 16) 0 3).Holds x := by rw [Cond.holds_lt]; omega
      have hcopy : ExecWithin (B := unitRAMBitBasis) w (.op (.copy 6 0)) x x1 1 := by
        simpa [x1, m, h0, min_eq_left hlt.le] using
          (ExecWithin.copy (B := unitRAMBitBasis) (w := w) (x := x) (d := 6) (s := 0))
      exact (ExecWithin.branch_pos hc hcopy).mono (by omega)
    · have hc : ¬ (Cond.lt (r := 16) 0 3).Holds x := by rw [Cond.holds_lt]; omega
      have hcopy : ExecWithin (B := unitRAMBitBasis) w (.op (.copy 6 3)) x x1 1 := by
        simpa [x1, m, h3, min_eq_right (show c₂.level ≤ c₁.level by omega)] using
          (ExecWithin.copy (B := unitRAMBitBasis) (w := w) (x := x) (d := 6) (s := 3))
      exact ExecWithin.branch_neg hc hcopy
  let x2 := x1.set 7 (c₁.fixedX w ^^^ c₂.fixedX w)
  let x3 := x2.set 8 (c₁.fixedY w ^^^ c₂.fixedY w)
  let x4 := x3.set 7 dxy
  let x5 := x4.set 8 0
  have hex2 : ExecWithin w (uBin .xor 7 1 4) x1 x2 1 := by
    have := exec_uBin (w := w) (f := .xor) (d := 7) (i := 1) (j := 4) (x := x1)
      (by simpa [x1, h1', h4, BinOp.eval, fits_iff] using hdx_lt)
    simpa [x2, x1, h1', h4, BinOp.eval] using this
  have hex3 : ExecWithin w (uBin .xor 8 2 5) x2 x3 1 := by
    have := exec_uBin (w := w) (f := .xor) (d := 8) (i := 2) (j := 5) (x := x2)
      (by simpa [x2, x1, h2', h5, BinOp.eval, fits_iff] using hdy_lt)
    simpa [x3, x2, x1, h2', h5, BinOp.eval] using this
  have hex4 : ExecWithin w (uBin .or 7 7 8) x3 x4 1 := by
    have := exec_uBin (w := w) (f := .or) (d := 7) (i := 7) (j := 8) (x := x3)
      (by simpa [x3, x2, BinOp.eval, fits_iff] using hdxy_lt)
    simpa [x4, x3, x2, BinOp.eval, dxy] using this
  have hex5 : ExecWithin (B := unitRAMBitBasis) w (.op (.const 8 0)) x4 x5 1 :=
    ExecWithin.const (fits_zero w)
  have hcorr := (harPeled_cor_2_17_correct h1 h2).2.2.2
  have hcmp_branch : ∀ (st : Data 16), st.regs 0 = c₁.level → st.regs 3 = c₂.level →
      ∃ y, ExecWithin (B := unitRAMBitBasis) w
          (.branch (.lt 0 3) (.op (.const 0 1)) (.op (.const 0 0))) st y 3 ∧
        y.regs 0 = (if c₁.level < c₂.level then 1 else 0) := by
    intro st hs0 hs3
    by_cases hlt : c₁.level < c₂.level
    · have hc : (Cond.lt (r := 16) 0 3).Holds st := by rw [Cond.holds_lt]; omega
      exact ⟨st.set 0 1,
        (ExecWithin.branch_pos hc (ExecWithin.const (fits_one (by omega)))).mono (by omega),
        by simp [hlt]⟩
    · have hc : ¬ (Cond.lt (r := 16) 0 3).Holds st := by rw [Cond.holds_lt]; omega
      exact ⟨st.set 0 0, ExecWithin.branch_neg hc (ExecWithin.const (fits_zero w)),
        by simp [hlt]⟩
  by_cases hd0 : dxy = 0
  · have hc0 : (Cond.eq (r := 16) 7 8).Holds x5 := by rw [Cond.holds_eq]; simp [x5, x4, hd0]
    rcases hcmp_branch x5 (by simp [x5, x4, x3, x2, x1, h0]) (by simp [x5, x4, x3, x2, x1, h3]) with
      ⟨y, hy, hy0⟩
    refine ⟨y, ?_, ?_⟩
    · unfold zOrderCompareCode
      exact (hex1.seq (hex2.seq (hex3.seq (hex4.seq (hex5.seq
        (ExecWithin.branch_pos hc0 hy)))))).mono (by omega)
    · rw [hy0, ← hcorr]
      simp [zOrderLTWord, dxy, hd0]
  · have hc0 : ¬ (Cond.eq (r := 16) 7 8).Holds x5 := by rw [Cond.holds_eq]; simp [x5, x4, hd0]
    let b := Nat.log 2 dxy
    have hbw : b < w := by
      by_contra hge
      have h1' : 2 ^ w ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      have h2' : 2 ^ b ≤ dxy := Nat.pow_log_le_self 2 hd0
      omega
    let x6 := x5.set 9 b
    let x7 := x6.set 10 w
    let x8 := x7.set 11 1
    let x9 := x8.set 10 (w - 1)
    let x10 := x9.set 10 (w - 1 - b)
    have hex6 : ExecWithin w (uMsb 9 7) x5 x6 1 := by
      have := exec_uMsb (w := w) (d := 9) (i := 7) (x := x5)
        (by simpa [x5, x4, fits_iff] using lt_trans hbw Nat.lt_two_pow_self)
      simpa [x6, x5, x4, b] using this
    have hex7 : ExecWithin w (uWidth 10) x6 x7 1 :=
      ExecWithin.alu (B := unitRAMBitBasis) (f := UnitRAMOp.width)
        (args := fun idx ↦ absurd idx.isLt (by simp [unitRAMBitBasis, UnitRAMOp.arity]))
        (by simp [unitRAMBitBasis, UnitRAMOp.eval]) (fits_self w)
    have hex8 : ExecWithin (B := unitRAMBitBasis) w (.op (.const 11 1)) x7 x8 1 :=
      ExecWithin.const (fits_one (by omega))
    have hex9 : ExecWithin w (uBin .sub 10 10 11) x8 x9 1 := by
      have hfit : Fits w (w - 1) :=
        fits_iff.mpr (lt_of_le_of_lt (Nat.sub_le w 1) Nat.lt_two_pow_self)
      have := exec_uBin (w := w) (f := .sub) (d := 10) (i := 10) (j := 11) (x := x8)
        (by simpa [x8, x7, BinOp.eval] using hfit)
      simpa [x9, x8, x7, BinOp.eval] using this
    have hex10 : ExecWithin w (uBin .sub 10 10 9) x9 x10 1 := by
      have hfit : Fits w (w - 1 - b) :=
        fits_iff.mpr (lt_of_le_of_lt (by omega) Nat.lt_two_pow_self)
      have := exec_uBin (w := w) (f := .sub) (d := 10) (i := 10) (j := 9) (x := x9)
        (by simpa [x9, x8, x7, x6, BinOp.eval] using hfit)
      simpa [x10, x9, x8, x7, x6, BinOp.eval] using this
    by_cases hdiv : w - 1 - b < m
    · have hcd : (Cond.lt (r := 16) 10 6).Holds x10 := by
        rw [Cond.holds_lt]; simp [x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, hdiv]
      let p := 2 ^ b
      let x11 := x10.set 11 p
      let x12 := x11.set 12 2
      let x13 := x12.set 13 (c₁.fixedY w / p)
      let x14 := x13.set 13 ((c₁.fixedY w / p) % 2)
      let x15 := x14.set 13 (2 * ((c₁.fixedY w / p) % 2))
      let x16 := x15.set 14 (c₁.fixedX w / p)
      let x17 := x16.set 14 ((c₁.fixedX w / p) % 2)
      let q₁ := 2 * ((c₁.fixedY w / p) % 2) + (c₁.fixedX w / p) % 2
      let x18 := x17.set 13 q₁
      let x19 := x18.set 14 (c₂.fixedY w / p)
      let x20 := x19.set 14 ((c₂.fixedY w / p) % 2)
      let x21 := x20.set 14 (2 * ((c₂.fixedY w / p) % 2))
      let x22 := x21.set 15 (c₂.fixedX w / p)
      let x23 := x22.set 15 ((c₂.fixedX w / p) % 2)
      let q₂ := 2 * ((c₂.fixedY w / p) % 2) + (c₂.fixedX w / p) % 2
      let x24 := x23.set 14 q₂
      have h4w : 4 ≤ 2 ^ w := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
      have hq1_lt : q₁ < 2 ^ w := by dsimp only [q₁]; omega
      have hq2_lt : q₂ < 2 ^ w := by dsimp only [q₂]; omega
      have e11 : ExecWithin w (uPow2 11 9) x10 x11 1 := by
        have := exec_uPow2 (w := w) (d := 11) (i := 9) (x := x10)
          (by simpa [x10, x9, x8, x7, x6] using hbw)
        simpa [x11, x10, x9, x8, x7, x6, p] using this
      have e12 : ExecWithin (B := unitRAMBitBasis) w (.op (.const 12 2)) x11 x12 1 :=
        ExecWithin.const (fits_iff.mpr h2w)
      have e13 : ExecWithin w (uBin .div 13 2 11) x12 x13 1 := by
        have := exec_uBin (w := w) (f := .div) (d := 13) (i := 2) (j := 11) (x := x12)
          (by simpa [x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, h2', BinOp.eval, fits_iff]
            using lt_of_le_of_lt (Nat.div_le_self _ _) hy1_lt)
        simpa [x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, h2', BinOp.eval] using this
      have e14 : ExecWithin w (uBin .mod 13 13 12) x13 x14 1 := by
        have := exec_uBin (w := w) (f := .mod) (d := 13) (i := 13) (j := 12) (x := x13)
          (by simpa [x13, x12, BinOp.eval, fits_iff] using lt_trans (Nat.mod_lt _ (by omega)) h2w)
        simpa [x14, x13, x12, BinOp.eval] using this
      have e15 : ExecWithin w (uBin .mul 13 12 13) x14 x15 1 := by
        have := exec_uBin (w := w) (f := .mul) (d := 13) (i := 12) (j := 13) (x := x14)
          (by simpa [x14, x13, x12, BinOp.eval, fits_iff]
            using lt_of_le_of_lt (by omega : 2 * ((c₁.fixedY w / p) % 2) ≤ q₁) hq1_lt)
        simpa [x15, x14, x13, x12, BinOp.eval] using this
      have e16 : ExecWithin w (uBin .div 14 1 11) x15 x16 1 := by
        have := exec_uBin (w := w) (f := .div) (d := 14) (i := 1) (j := 11) (x := x15)
          (by simpa [x15, x14, x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, h1',
            BinOp.eval, fits_iff] using lt_of_le_of_lt (Nat.div_le_self _ _) hx1_lt)
        simpa [x16, x15, x14, x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, h1',
          BinOp.eval] using this
      have e17 : ExecWithin w (uBin .mod 14 14 12) x16 x17 1 := by
        have := exec_uBin (w := w) (f := .mod) (d := 14) (i := 14) (j := 12) (x := x16)
          (by simpa [x16, x15, x14, x13, x12, BinOp.eval, fits_iff]
            using lt_trans (Nat.mod_lt _ (by omega)) h2w)
        simpa [x17, x16, x15, x14, x13, x12, BinOp.eval] using this
      have e18 : ExecWithin w (uBin .add 13 13 14) x17 x18 1 := by
        have := exec_uBin (w := w) (f := .add) (d := 13) (i := 13) (j := 14) (x := x17)
          (by simpa [x17, x16, x15, BinOp.eval, fits_iff] using hq1_lt)
        simpa [x18, x17, x16, x15, BinOp.eval, q₁] using this
      have e19 : ExecWithin w (uBin .div 14 5 11) x18 x19 1 := by
        have := exec_uBin (w := w) (f := .div) (d := 14) (i := 5) (j := 11) (x := x18)
          (by simpa [x18, x17, x16, x15, x14, x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3,
            x2, x1, h5, BinOp.eval, fits_iff] using lt_of_le_of_lt (Nat.div_le_self _ _) hy2_lt)
        simpa [x19, x18, x17, x16, x15, x14, x13, x12, x11, x10, x9, x8, x7, x6, x5, x4, x3,
          x2, x1, h5, BinOp.eval] using this
      have e20 : ExecWithin w (uBin .mod 14 14 12) x19 x20 1 := by
        have := exec_uBin (w := w) (f := .mod) (d := 14) (i := 14) (j := 12) (x := x19)
          (by simpa [x19, x18, x17, x16, x15, x14, x13, x12, BinOp.eval, fits_iff]
            using lt_trans (Nat.mod_lt _ (by omega)) h2w)
        simpa [x20, x19, x18, x17, x16, x15, x14, x13, x12, BinOp.eval] using this
      have e21 : ExecWithin w (uBin .mul 14 12 14) x20 x21 1 := by
        have := exec_uBin (w := w) (f := .mul) (d := 14) (i := 12) (j := 14) (x := x20)
          (by simpa [x20, x19, x18, x17, x16, x15, x14, x13, x12, BinOp.eval, fits_iff]
            using lt_of_le_of_lt (by omega : 2 * ((c₂.fixedY w / p) % 2) ≤ q₂) hq2_lt)
        simpa [x21, x20, x19, x18, x17, x16, x15, x14, x13, x12, BinOp.eval] using this
      have e22 : ExecWithin w (uBin .div 15 4 11) x21 x22 1 := by
        have := exec_uBin (w := w) (f := .div) (d := 15) (i := 4) (j := 11) (x := x21)
          (by simpa [x21, x20, x19, x18, x17, x16, x15, x14, x13, x12, x11, x10, x9, x8, x7,
            x6, x5, x4, x3, x2, x1, h4, BinOp.eval, fits_iff]
            using lt_of_le_of_lt (Nat.div_le_self _ _) hx2_lt)
        simpa [x22, x21, x20, x19, x18, x17, x16, x15, x14, x13, x12, x11, x10, x9, x8, x7,
          x6, x5, x4, x3, x2, x1, h4, BinOp.eval] using this
      have e23 : ExecWithin w (uBin .mod 15 15 12) x22 x23 1 := by
        have := exec_uBin (w := w) (f := .mod) (d := 15) (i := 15) (j := 12) (x := x22)
          (by simpa [x22, x21, x20, x19, x18, x17, x16, x15, x14, x13, x12, BinOp.eval, fits_iff]
            using lt_trans (Nat.mod_lt _ (by omega)) h2w)
        simpa [x23, x22, x21, x20, x19, x18, x17, x16, x15, x14, x13, x12, BinOp.eval] using this
      have e24 : ExecWithin w (uBin .add 14 14 15) x23 x24 1 := by
        have := exec_uBin (w := w) (f := .add) (d := 14) (i := 14) (j := 15) (x := x23)
          (by simpa [x23, x22, x21, BinOp.eval, fits_iff] using hq2_lt)
        simpa [x24, x23, x22, x21, BinOp.eval, q₂] using this
      have hq_branch : ∃ y,
          ExecWithin (B := unitRAMBitBasis) w
            (.branch (.lt 13 14) (.op (.const 0 1)) (.op (.const 0 0))) x24 y 3 ∧
          y.regs 0 = (if q₁ < q₂ then 1 else 0) := by
        by_cases hq : q₁ < q₂
        · have hc : (Cond.lt (r := 16) 13 14).Holds x24 := by
            rw [Cond.holds_lt]; simp [x24, x23, x22, x21, x20, x19, x18, hq]
          exact ⟨x24.set 0 1,
            (ExecWithin.branch_pos hc (ExecWithin.const (fits_one (by omega)))).mono (by omega),
            by simp [hq]⟩
        · have hc : ¬ (Cond.lt (r := 16) 13 14).Holds x24 := by
            rw [Cond.holds_lt]; simp [x24, x23, x22, x21, x20, x19, x18, hq]
          exact ⟨x24.set 0 0, ExecWithin.branch_neg hc (ExecWithin.const (fits_zero w)),
            by simp [hq]⟩
      rcases hq_branch with ⟨y, hy, hy0⟩
      have hbody := e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq (e17.seq
        (e18.seq (e19.seq (e20.seq (e21.seq (e22.seq (e23.seq (e24.seq hy)))))))))))))
      refine ⟨y, ?_, ?_⟩
      · unfold zOrderCompareCode
        exact (hex1.seq (hex2.seq (hex3.seq (hex4.seq (hex5.seq
          (ExecWithin.branch_neg hc0 (hex6.seq (hex7.seq (hex8.seq (hex9.seq (hex10.seq
            (ExecWithin.branch_pos hcd hbody)))))))))))).mono (by omega)
      · rw [hy0, ← hcorr]
        simp [zOrderLTWord, dxy, hd0, b, m, hdiv, p, q₁, q₂]
    · have hcd : ¬ (Cond.lt (r := 16) 10 6).Holds x10 := by
        rw [Cond.holds_lt]; simp [x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, hdiv]
      rcases hcmp_branch x10
        (by simp [x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, h0])
        (by simp [x10, x9, x8, x7, x6, x5, x4, x3, x2, x1, h3]) with ⟨y, hy, hy0⟩
      refine ⟨y, ?_, ?_⟩
      · unfold zOrderCompareCode
        exact (hex1.seq (hex2.seq (hex3.seq (hex4.seq (hex5.seq
          (ExecWithin.branch_neg hc0 (hex6.seq (hex7.seq (hex8.seq (hex9.seq (hex10.seq
            (ExecWithin.branch_neg hcd hy)))))))))))).mono (by omega)
      · rw [hy0, ← hcorr]
        simp [zOrderLTWord, dxy, hd0, b, m, hdiv]

end Papers.arxiv_2211_07039
