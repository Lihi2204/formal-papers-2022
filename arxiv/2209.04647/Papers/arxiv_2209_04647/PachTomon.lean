module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Xu, Zixiang Xu, Gennian Ge, Min-Qian
   Liu, "A generic framework for coded caching and distributed computation schemes",
   arXiv:2209.04647 (v1), https://arxiv.org/abs/2209.04647. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04647.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-!
# Pach--Tomon Construction of $(\alpha, \beta)$-Only Rainbow $3$-APs Sets

This module proves **Theorem II.1** (`\label{thm:pach}`, lines 156--158 of
`main.tex`; Pach--Tomon 2020, *Acta Mathematica Hungarica*
161(2), 507--515) completely and unconditionally under standard Lean axioms for all $C \ge 2$ and
all $d \in \mathbb{N}$: there exist a subset $A \subseteq [C^d]$ and a coloring
$\chi : \mathbb{N} \to \mathbb{N}$ forming an $(\alpha(C), \beta(C))$-only rainbow $3$-APs set.

## Main results

- `Papers.«arxiv-2209.04647».exists_pachTomon_onlyRainbowThreeAPSet`: Theorem II.1
  (`\label{thm:pach}`) for all `C ≥ 2` and all `d : ℕ`.
- `Papers.«arxiv-2209.04647».pachTomonBeta_1000_lt_one`: witness that `pachTomonBeta 1000 < 1`,
  demonstrating genuinely sublinear color count.
- `Papers.«arxiv-2209.04647».exists_pachTomon_onlyRainbowThreeAPSet_dense`: non-degenerate density
  and $3$-AP witness for `C ≥ 2` and `36 * C ^ 6 ≤ d`.
-/

public section

namespace Papers.arxiv_2209_04647

open Finset

/-! ### 1. Base-$C$ Encoding Bijection -/

private def baseVal (C d : ℕ) (v : Fin d → Fin C) : ℕ :=
  ∑ i : Fin d, (v i).1 * C ^ i.1

private def baseShift (C d : ℕ) (v : Fin d → Fin C) : ℕ :=
  baseVal C d v + 1

private lemma baseVal_succ (C d : ℕ) (v : Fin (d + 1) → Fin C) :
    baseVal C (d + 1) v = (v 0).1 + C * baseVal C d (fun i ↦ v i.succ) := by
  simp only [baseVal, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ',
    mul_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

private lemma baseVal_lt {C d : ℕ} (v : Fin d → Fin C) :
    baseVal C d v < C ^ d := by
  induction d with
  | zero => simp [baseVal]
  | succ d ih =>
    rw [baseVal_succ, pow_succ']
    have hv0 := (v 0).2
    have hmul : C * (baseVal C d (fun i ↦ v i.succ) + 1) ≤ C * C ^ d :=
      Nat.mul_le_mul_left C (ih _)
    rw [Nat.mul_add_one] at hmul
    omega

private lemma baseVal_injective {C d : ℕ} :
    Function.Injective (baseVal C d) := by
  induction d with
  | zero => intro v w _; funext i; exact i.elim0
  | succ d ih =>
    intro v w hEq
    rw [baseVal_succ, baseVal_succ] at hEq
    have hv0 := (v 0).2
    have hw0 := (w 0).2
    have htail_eq :
        baseVal C d (fun i ↦ v i.succ) = baseVal C d (fun i ↦ w i.succ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := Nat.mul_le_mul_left C hlt
        rw [Nat.mul_add_one] at h1; omega
      · have h1 := Nat.mul_le_mul_left C hgt
        rw [Nat.mul_add_one] at h1; omega
    rw [htail_eq] at hEq
    have htail : (fun (i : Fin d) ↦ v i.succ) = (fun (i : Fin d) ↦ w i.succ) := ih htail_eq
    funext i
    refine Fin.cases ?_ (fun j ↦ congrFun htail j) i
    exact Fin.ext (by omega)

private lemma baseShift_mem_Icc {C d : ℕ} (v : Fin d → Fin C) :
    baseShift C d v ∈ Icc 1 (C ^ d) :=
  mem_Icc.mpr ⟨Nat.succ_pos _, baseVal_lt v⟩

private lemma baseShift_injective {C d : ℕ} :
    Function.Injective (baseShift C d) :=
  fun _ _ h ↦ baseVal_injective (Nat.succ.inj h)

/-! ### 2. Base-$C$ Carry Sequence and Carry Elimination -/

private def carry (C d : ℕ) (x y z : Fin d → Fin C) (k : ℕ) : ℤ :=
  -(∑ i : Fin d, if k ≤ i.1 then
      (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ (i.1 - k)
    else 0)

private lemma carry_end (C d : ℕ) (x y z : Fin d → Fin C) :
    carry C d x y z d = 0 := by
  simp only [carry, neg_eq_zero]
  refine sum_eq_zero fun i _ ↦ ?_
  split_ifs with h
  · exact absurd h (by omega)
  · rfl

private lemma total_digit_diff_eq_zero {C d : ℕ} {x y z : Fin d → Fin C}
    (hmid : baseVal C d x + baseVal C d z = 2 * baseVal C d y) :
    ∑ i : Fin d, (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 = 0 := by
  have hZ : (baseVal C d x : ℤ) + (baseVal C d z : ℤ) - 2 * (baseVal C d y : ℤ) = 0 := by omega
  rw [← hZ]
  simp only [baseVal, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

private lemma carry_zero {C d : ℕ} {x y z : Fin d → Fin C}
    (hmid : baseVal C d x + baseVal C d z = 2 * baseVal C d y) :
    carry C d x y z 0 = 0 := by
  simp [carry, total_digit_diff_eq_zero hmid]

private lemma carry_mul_pow_eq_prefix {C d : ℕ} {x y z : Fin d → Fin C}
    (hmid : baseVal C d x + baseVal C d z = 2 * baseVal C d y) (k : ℕ) :
    carry C d x y z k * (C : ℤ) ^ k =
      ∑ i : Fin d, if i.1 < k then
        (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 else 0 := by
  have hsplit :
      (∑ i : Fin d, if i.1 < k then
          (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 else 0) +
      (∑ i : Fin d, if k ≤ i.1 then
          (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 else 0) = 0 := by
    calc (∑ i : Fin d, if i.1 < k then
            (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 else 0) +
          (∑ i : Fin d, if k ≤ i.1 then
            (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 else 0)
        = ∑ i : Fin d, (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> omega
      _ = 0 := total_digit_diff_eq_zero hmid
  have hmul : carry C d x y z k * (C : ℤ) ^ k =
      -(∑ i : Fin d, if k ≤ i.1 then
          (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 else 0) := by
    simp only [carry, neg_mul, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    · simp
  linarith

private lemma carry_step {C d : ℕ} (hC : 0 < C) {x y z : Fin d → Fin C}
    (hmid : baseVal C d x + baseVal C d z = 2 * baseVal C d y) {k : ℕ} (hk : k < d) :
    carry C d x y z (k + 1) * (C : ℤ) - carry C d x y z k =
      ((x ⟨k, hk⟩).1 : ℤ) + (z ⟨k, hk⟩).1 - 2 * (y ⟨k, hk⟩).1 := by
  have hdiff : carry C d x y z (k + 1) * (C : ℤ) ^ (k + 1) - carry C d x y z k * (C : ℤ) ^ k =
      (((x ⟨k, hk⟩).1 : ℤ) + (z ⟨k, hk⟩).1 - 2 * (y ⟨k, hk⟩).1) * (C : ℤ) ^ k := by
    rw [carry_mul_pow_eq_prefix hmid (k + 1), carry_mul_pow_eq_prefix hmid k, ← sum_sub_distrib,
      sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      have : i.1 ≠ k := fun h ↦ hne (Fin.ext h)
      split_ifs <;> omega
    · intro hmem; exact absurd (mem_univ _) hmem
  have hfac :
      (carry C d x y z (k + 1) * (C : ℤ) - carry C d x y z k) * (C : ℤ) ^ k =
        (((x ⟨k, hk⟩).1 : ℤ) + (z ⟨k, hk⟩).1 - 2 * (y ⟨k, hk⟩).1) * (C : ℤ) ^ k := by
    rw [sub_mul, mul_assoc, ← pow_succ', hdiff]
  exact mul_right_cancel₀ (pow_ne_zero k (by omega)) hfac

private lemma geom_sum_int (C k : ℕ) :
    ((C : ℤ) - 1) * (∑ j ∈ range k, (C : ℤ) ^ j) = (C : ℤ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih, pow_succ']; ring

private lemma carry_abs_le_one {C d : ℕ} (hC : 2 ≤ C) {x y z : Fin d → Fin C}
    (hmid : baseVal C d x + baseVal C d z = 2 * baseVal C d y) (k : ℕ) :
    -1 ≤ carry C d x y z k ∧ carry C d x y z k ≤ 1 := by
  have hC_pos : (0 : ℤ) < (C : ℤ) := by omega
  have hpow_pos : (0 : ℤ) < (C : ℤ) ^ k := pow_pos hC_pos k
  have habs_mul : |carry C d x y z k| * (C : ℤ) ^ k < 2 * (C : ℤ) ^ k := by
    calc |carry C d x y z k| * (C : ℤ) ^ k
        = |carry C d x y z k * (C : ℤ) ^ k| := by rw [abs_mul, abs_of_pos hpow_pos]
      _ = |∑ i : Fin d, if i.1 < k then
            (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 else 0| := by
          rw [carry_mul_pow_eq_prefix hmid k]
      _ ≤ ∑ i : Fin d, |if i.1 < k then
            (((x i).1 : ℤ) + (z i).1 - 2 * (y i).1) * (C : ℤ) ^ i.1 else 0| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, if i.1 < k then 2 * ((C : ℤ) - 1) * (C : ℤ) ^ i.1 else 0 := by
          refine sum_le_sum fun i _ ↦ ?_
          split_ifs
          · rw [abs_mul, abs_of_pos (pow_pos hC_pos i.1)]
            have hx := (x i).2; have hy := (y i).2; have hz := (z i).2
            exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by omega, by omega⟩)
              (le_of_lt (pow_pos hC_pos i.1))
          · simp
      _ ≤ ∑ j ∈ range k, 2 * ((C : ℤ) - 1) * (C : ℤ) ^ j := by
          have hsub : (univ.filter (fun i : Fin d ↦ i.1 < k)).image Fin.val ⊆ range k := by
            intro j hj
            rcases mem_image.mp hj with ⟨i, hi, rfl⟩
            exact mem_range.mpr (mem_filter.mp hi).2
          have h1 :
              (∑ i : Fin d, if i.1 < k then 2 * ((C : ℤ) - 1) * (C : ℤ) ^ i.1 else 0) =
              ∑ j ∈ (univ.filter (fun i : Fin d ↦ i.1 < k)).image Fin.val,
                2 * ((C : ℤ) - 1) * (C : ℤ) ^ j := by
            rw [← sum_filter, sum_image]
            intro a _ b _ h; exact Fin.ext h
          rw [h1]
          exact sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
            mul_nonneg (by omega) (le_of_lt (pow_pos hC_pos j))
      _ = 2 * ((C : ℤ) ^ k - 1) := by rw [← mul_sum, mul_assoc, geom_sum_int]
      _ < 2 * (C : ℤ) ^ k := by omega
  have habs_lt : |carry C d x y z k| < 2 := by nlinarith
  rw [abs_lt] at habs_lt
  omega

private lemma digits_mid_of_forward {C d : ℕ} (hC : 2 ≤ C) {x y z : Fin d → Fin C}
    (hmid : baseVal C d x + baseVal C d z = 2 * baseVal C d y)
    (hdyad : ∀ i : Fin d,
      0 ≤ 2 * ((y i).1 : ℤ) - (x i).1 ∧ 2 * ((y i).1 : ℤ) - (x i).1 ≤ (C : ℤ) - 1) :
    ∀ i : Fin d, (x i).1 + (z i).1 = 2 * (y i).1 := by
  have hcarry : ∀ k ≤ d, carry C d x y z k = 0 := by
    intro k hk
    induction k with
    | zero => exact carry_zero hmid
    | succ k ih =>
      have hk_lt : k < d := by omega
      have hstep := carry_step (by omega) hmid hk_lt
      rw [ih (by omega), sub_zero] at hstep
      have hd := hdyad ⟨k, hk_lt⟩
      have hz := (z ⟨k, hk_lt⟩).2
      have hbd := carry_abs_le_one hC hmid (k + 1)
      nlinarith
  intro i
  have hstep := carry_step (by omega) hmid i.2
  rw [hcarry (i.1 + 1) i.2, hcarry i.1 (le_of_lt i.2)] at hstep
  simp only [Fin.eta] at hstep
  omega

private lemma digits_mid_of_backward {C d : ℕ} (hC : 2 ≤ C) {x y z : Fin d → Fin C}
    (hmid : baseVal C d x + baseVal C d z = 2 * baseVal C d y)
    (hpar : ∀ i : Fin d, (x i).1 % 2 = (z i).1 % 2) :
    ∀ i : Fin d, (x i).1 + (z i).1 = 2 * (y i).1 := by
  have hcarry_rev : ∀ m ≤ d, carry C d x y z (d - m) = 0 := by
    intro m hm
    induction m with
    | zero => simpa using carry_end C d x y z
    | succ m ih =>
      have hlt : d - (m + 1) < d := by omega
      have hstep := carry_step (by omega) hmid hlt
      rw [show d - (m + 1) + 1 = d - m by omega, ih (by omega), zero_mul, zero_sub] at hstep
      have hp := hpar ⟨d - (m + 1), hlt⟩
      have hbd := carry_abs_le_one hC hmid (d - (m + 1))
      omega
  intro i
  have hci : carry C d x y z i.1 = 0 := by
    have := hcarry_rev (d - i.1) (by omega)
    rwa [Nat.sub_sub_self (le_of_lt i.2)] at this
  have hci1 : carry C d x y z (i.1 + 1) = 0 := by
    have := hcarry_rev (d - (i.1 + 1)) (by omega)
    rwa [Nat.sub_sub_self i.2] at this
  have hstep := carry_step (by omega) hmid i.2
  rw [hci1, hci] at hstep
  simp only [Fin.eta] at hstep
  omega

/-! ### 3. Dyadic + Parity Digit Coloring -/

private def lowerColor (t : ℕ) : ℕ :=
  if t < 2 then t else 2 * Nat.log 2 t + t % 2

private lemma lowerColor_mod_two (t : ℕ) : lowerColor t % 2 = t % 2 := by
  unfold lowerColor; split_ifs <;> omega

private lemma lowerColor_lt {h t : ℕ} (ht : t ≤ h) :
    lowerColor t < 2 * (Nat.log 2 h + 1) := by
  unfold lowerColor
  split_ifs with h2
  · omega
  · have := Nat.log_mono_right (b := 2) ht; omega

private lemma lowerColor_eq_props {C a b : ℕ} (hC : 1 ≤ C)
    (hb : b ≤ (C - 1) / 2) (heq : lowerColor a = lowerColor b) :
    a % 2 = b % 2 ∧
      0 ≤ 2 * (b : ℤ) - (a : ℤ) ∧ 2 * (b : ℤ) - (a : ℤ) ≤ (C : ℤ) - 1 := by
  have hpar : a % 2 = b % 2 := by rw [← lowerColor_mod_two a, ← lowerColor_mod_two b, heq]
  refine ⟨hpar, ?_, by omega⟩
  by_cases ha2 : a < 2 <;> by_cases hb2 : b < 2
  · simp only [lowerColor, ha2, hb2, ↓reduceIte] at heq; omega
  · simp only [lowerColor, ha2, hb2, ↓reduceIte] at heq
    have := Nat.le_log_of_pow_le (by omega : 1 < 2) (by omega : 2 ^ 1 ≤ b); omega
  · simp only [lowerColor, ha2, hb2, ↓reduceIte] at heq
    have := Nat.le_log_of_pow_le (by omega : 1 < 2) (by omega : 2 ^ 1 ≤ a); omega
  · simp only [lowerColor, ha2, hb2, ↓reduceIte] at heq
    have hlog_eq : Nat.log 2 a = Nat.log 2 b := by omega
    have ha_lt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) a
    have hb_ge := Nat.pow_log_le_self 2 (by omega : b ≠ 0)
    rw [hlog_eq, pow_succ'] at ha_lt
    omega

private def dyadicParityBound (C : ℕ) : ℕ :=
  if C ≤ 2 then 2 else 4 * (Nat.log 2 ((C - 1) / 2) + 1)

private lemma dyadicParityBound_le_four_logb {C : ℕ} (hC : 2 ≤ C) :
    (dyadicParityBound C : ℝ) ≤ 4 * Real.logb 2 (C : ℝ) := by
  unfold dyadicParityBound
  split_ifs with h2
  · have hC2 : C = 2 := by omega
    subst hC2
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  · set h := (C - 1) / 2
    set L := Nat.log 2 h + 1
    have hpow_le : 2 ^ L ≤ C := by
      have h1 : 2 ^ Nat.log 2 h ≤ h := Nat.pow_log_le_self 2 (by omega)
      have h2' : 2 ^ L = 2 * 2 ^ Nat.log 2 h := by simp [L, pow_succ']
      omega
    have hL_le : (L : ℝ) ≤ Real.logb 2 (C : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity), Real.rpow_natCast]
      exact_mod_cast hpow_le
    push_cast; linarith

private def dyadicParityColor (C : ℕ) (a : Fin C) : Fin (dyadicParityBound C) :=
  if h2 : C ≤ 2 then
    ⟨a.1, by simp only [dyadicParityBound, h2, ↓reduceIte]; omega⟩
  else if ha : a.1 ≤ (C - 1) / 2 then
    ⟨lowerColor a.1, by
      simp only [dyadicParityBound, h2, ↓reduceIte]
      have := lowerColor_lt ha; omega⟩
  else
    ⟨2 * (Nat.log 2 ((C - 1) / 2) + 1) + lowerColor (C - 1 - a.1), by
      simp only [dyadicParityBound, h2, ↓reduceIte]
      have := lowerColor_lt (h := (C - 1) / 2) (t := C - 1 - a.1) (by omega); omega⟩

private lemma dyadicParityColor_eq_props {C : ℕ} {a b : Fin C}
    (heq : dyadicParityColor C a = dyadicParityColor C b) :
    a.1 % 2 = b.1 % 2 ∧
      0 ≤ 2 * (b.1 : ℤ) - (a.1 : ℤ) ∧ 2 * (b.1 : ℤ) - (a.1 : ℤ) ≤ (C : ℤ) - 1 := by
  have hval := congrArg Fin.val heq
  have ha_lt := a.2; have hb_lt := b.2
  by_cases h2 : C ≤ 2
  · simp only [dyadicParityColor, h2, ↓reduceDIte] at hval; omega
  · by_cases ha : a.1 ≤ (C - 1) / 2 <;> by_cases hb : b.1 ≤ (C - 1) / 2
    · simp only [dyadicParityColor, h2, ha, hb, ↓reduceDIte] at hval
      exact lowerColor_eq_props (by omega) hb hval
    · simp only [dyadicParityColor, h2, ha, hb, ↓reduceDIte] at hval
      have := lowerColor_lt ha; omega
    · simp only [dyadicParityColor, h2, ha, hb, ↓reduceDIte] at hval
      have := lowerColor_lt hb; omega
    · simp only [dyadicParityColor, h2, ha, hb, ↓reduceDIte] at hval
      have hprops := lowerColor_eq_props (C := C) (a := C - 1 - a.1) (b := C - 1 - b.1)
        (by omega) (by omega) (by omega)
      omega

/-! ### 4. Hamming-Ball Greedy Coloring -/

private def hammingDist {C d : ℕ} (x y : Fin d → Fin C) : ℕ :=
  (univ.filter (fun i ↦ x i ≠ y i)).card

private lemma hammingDist_self {C d : ℕ} (x : Fin d → Fin C) : hammingDist x x = 0 := by
  simp [hammingDist]

private lemma hammingDist_comm {C d : ℕ} (x y : Fin d → Fin C) :
    hammingDist x y = hammingDist y x := by
  simp only [hammingDist]; congr 1; ext i; simp [ne_comm]

private lemma hammingDist_le {C d : ℕ} (x y : Fin d → Fin C) : hammingDist x y ≤ d :=
  le_trans (card_filter_le _ _) (by simp)

private def hammingBallVol (C d r : ℕ) : ℕ :=
  ∑ j ∈ range (r + 1), d.choose j * (C - 1) ^ j

private lemma hammingBallVol_pos (C d r : ℕ) : 0 < hammingBallVol C d r := by
  unfold hammingBallVol
  have hmem : 0 ∈ range (r + 1) := mem_range.mpr (Nat.succ_pos r)
  exact lt_of_lt_of_le (by simp) (single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

private lemma card_hammingBall_le {C d : ℕ} (r : ℕ) (x : Fin d → Fin C) :
    (univ.filter (fun y : Fin d → Fin C ↦ hammingDist x y ≤ r)).card ≤
      hammingBallVol C d r := by
  classical
  set supp : (Fin d → Fin C) → Finset (Fin d) := fun y ↦ univ.filter (fun i ↦ x i ≠ y i)
  have hsub : univ.filter (fun y : Fin d → Fin C ↦ hammingDist x y ≤ r) ⊆
      (univ.filter (fun T : Finset (Fin d) ↦ T.card ≤ r)).biUnion
        (fun T ↦ Fintype.piFinset (fun i : Fin d ↦ if i ∈ T then univ.erase (x i) else {x i})) := by
    intro y hy
    rw [mem_biUnion]
    refine ⟨supp y, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    split_ifs with hi
    · exact mem_erase.mpr ⟨(mem_filter.mp hi).2.symm, mem_univ _⟩
    · rw [mem_singleton]; by_contra hne
      exact hi (mem_filter.mpr ⟨mem_univ _, Ne.symm hne⟩)
  calc (univ.filter (fun y : Fin d → Fin C ↦ hammingDist x y ≤ r)).card
      ≤ _ := card_le_card hsub
    _ ≤ ∑ T ∈ univ.filter (fun T : Finset (Fin d) ↦ T.card ≤ r),
          (Fintype.piFinset
            (fun i : Fin d ↦ if i ∈ T then univ.erase (x i) else {x i})).card := card_biUnion_le
    _ = ∑ T ∈ univ.filter (fun T : Finset (Fin d) ↦ T.card ≤ r), (C - 1) ^ T.card := by
        refine sum_congr rfl fun T _ ↦ ?_
        rw [Fintype.card_piFinset]
        have hprod :
            (∏ i : Fin d, (if i ∈ T then univ.erase (x i) else ({x i} : Finset (Fin C))).card) =
            ∏ i : Fin d, if i ∈ T then C - 1 else 1 := by
          refine prod_congr rfl fun i _ ↦ ?_
          split_ifs
          · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          · simp
        rw [hprod, prod_ite, prod_const_one, mul_one, prod_const]
        congr 1; simp
    _ = ∑ j ∈ range (r + 1),
          ∑ T ∈ powersetCard j (univ : Finset (Fin d)), (C - 1) ^ T.card := by
        have hbi : univ.filter (fun T : Finset (Fin d) ↦ T.card ≤ r) =
            (range (r + 1)).biUnion (fun j ↦ powersetCard j (univ : Finset (Fin d))) := by
          ext T
          simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard,
            subset_univ]
          exact ⟨fun h ↦ ⟨T.card, by omega, rfl⟩, fun ⟨j, hj, hEq⟩ ↦ by omega⟩
        rw [hbi, sum_biUnion]
        intro j₁ _ j₂ _ hne
        exact disjoint_left.mpr fun T h1 h2 ↦
          hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    _ = hammingBallVol C d r := by
        unfold hammingBallVol
        refine sum_congr rfl fun j _ ↦ ?_
        calc ∑ T ∈ powersetCard j (univ : Finset (Fin d)), (C - 1) ^ T.card
            = ∑ _T ∈ powersetCard j (univ : Finset (Fin d)), (C - 1) ^ j :=
              sum_congr rfl fun T hT ↦ by rw [(mem_powersetCard.mp hT).2]
          _ = d.choose j * (C - 1) ^ j := by
              rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

private lemma exists_greedy_coloring {V : Type*}
    (adj : V → V → Prop) [DecidableRel adj]
    (h_symm : ∀ x y, adj x y → adj y x) (h_irrefl : ∀ x, ¬ adj x x)
    (D : ℕ) (S : Finset V) (hdeg : ∀ x ∈ S, (S.filter (adj x)).card ≤ D) :
    ∃ χ : V → Fin (D + 1), ∀ x ∈ S, ∀ y ∈ S, adj x y → χ x ≠ χ y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ⟨0, Nat.succ_pos D⟩, by simp⟩
  | @insert a s ha ih =>
    rcases ih (fun x hx ↦ le_trans
      (card_le_card (filter_subset_filter _ (subset_insert a s)))
      (hdeg x (mem_insert_of_mem hx))) with ⟨χ₀, hχ₀⟩
    set forbidden : Finset (Fin (D + 1)) := (s.filter (adj a)).image χ₀
    have hforb_lt : forbidden.card < (univ : Finset (Fin (D + 1))).card := by
      rw [card_univ, Fintype.card_fin]
      have h1 : forbidden.card ≤ (s.filter (adj a)).card := card_image_le
      have h2 := card_le_card (filter_subset_filter (adj a) (subset_insert a s))
      have h3 := hdeg a (mem_insert_self a s)
      omega
    have hex_c : ∃ c : Fin (D + 1), c ∉ forbidden := by
      by_contra hall; push Not at hall
      exact absurd (card_le_card (fun c _ ↦ hall c : univ ⊆ forbidden)) (not_le_of_gt hforb_lt)
    rcases hex_c with ⟨c, hc⟩
    refine ⟨Function.update χ₀ a c, ?_⟩
    intro x hx y hy hadj
    rcases mem_insert.mp hx with hxa | hxs <;> rcases mem_insert.mp hy with hya | hys
    · rw [hxa, hya] at hadj; exact absurd hadj (h_irrefl a)
    · have hne : y ≠ a := fun h ↦ ha (h ▸ hys)
      rw [hxa, Function.update_self, Function.update_of_ne hne]
      exact fun hEq ↦ hc (mem_image.mpr ⟨y, mem_filter.mpr ⟨hys, hxa ▸ hadj⟩, hEq.symm⟩)
    · have hne : x ≠ a := fun h ↦ ha (h ▸ hxs)
      rw [hya, Function.update_of_ne hne, Function.update_self]
      exact fun hEq ↦ hc (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxs, h_symm x a (hya ▸ hadj)⟩, hEq⟩)
    · have hnx : x ≠ a := fun h ↦ ha (h ▸ hxs)
      have hny : y ≠ a := fun h ↦ ha (h ▸ hys)
      rw [Function.update_of_ne hnx, Function.update_of_ne hny]
      exact hχ₀ x hxs y hys hadj

private lemma exists_hamming_coloring (C d r : ℕ) :
    ∃ χ₁ : (Fin d → Fin C) → Fin (hammingBallVol C d r),
      ∀ x y : Fin d → Fin C, x ≠ y → χ₁ x = χ₁ y → r < hammingDist x y := by
  classical
  set V := hammingBallVol C d r
  have hV_pos : 0 < V := hammingBallVol_pos C d r
  set D := V - 1
  have hD : D + 1 = V := Nat.sub_add_cancel hV_pos
  let adj : (Fin d → Fin C) → (Fin d → Fin C) → Prop :=
    fun x y ↦ x ≠ y ∧ hammingDist x y ≤ r
  have hdeg : ∀ x ∈ (univ : Finset (Fin d → Fin C)),
      ((univ : Finset (Fin d → Fin C)).filter (adj x)).card ≤ D := by
    intro x _
    set B := (univ : Finset (Fin d → Fin C)).filter (fun y ↦ hammingDist x y ≤ r)
    have hsub : (univ.filter (adj x)) ⊆ B.erase x := fun y hy ↦ by
      rcases mem_filter.mp hy with ⟨_, hne, hdist⟩
      exact mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, hdist⟩⟩
    have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, by simp [hammingDist_self]⟩
    have hcard := card_erase_of_mem hxB
    have hBle : B.card ≤ V := card_hammingBall_le r x
    have hle := card_le_card hsub
    omega
  rcases exists_greedy_coloring adj
      (fun x y ⟨hne, hd⟩ ↦ ⟨hne.symm, by rwa [hammingDist_comm]⟩)
      (fun x ⟨hne, _⟩ ↦ hne rfl) D univ hdeg with ⟨χ₀, hχ₀⟩
  refine ⟨fun v ↦ Fin.cast hD (χ₀ v), ?_⟩
  intro x y hne hEq
  by_contra hle; push Not at hle
  have hχ₀_eq : χ₀ x = χ₀ y := Fin.ext (by simpa using congrArg Fin.val hEq)
  exact hχ₀ x (mem_univ _) y (mem_univ _) ⟨hne, hle⟩ hχ₀_eq

private lemma hammingBallVol_le_rpow {C d : ℕ} (hC : 2 ≤ C) :
    (hammingBallVol C d (min d ((16 * d) / C)) : ℝ) ≤
      (2 * (C : ℝ) ^ (16 / (C : ℝ))) ^ d := by
  set r := min d ((16 * d) / C)
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast (by omega : 1 ≤ C)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  have hr_le_div : (r : ℝ) ≤ (16 * (d : ℝ)) / (C : ℝ) := by
    have h2 : (r : ℝ) ≤ (((16 * d) / C : ℕ) : ℝ) := by exact_mod_cast min_le_right d ((16 * d) / C)
    have h3 : (((16 * d) / C : ℕ) : ℝ) ≤ ((16 * d : ℕ) : ℝ) / (C : ℝ) := Nat.cast_div_le
    push_cast at h3; linarith
  have hsum_choose : ∑ j ∈ range (r + 1), (d.choose j : ℝ) ≤ (2 : ℝ) ^ d := by
    have hnat : ∑ j ∈ range (r + 1), d.choose j ≤ 2 ^ d :=
      le_trans (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ (min_le_left _ _))))
        (le_of_eq (Nat.sum_range_choose d))
    exact_mod_cast hnat
  calc (hammingBallVol C d r : ℝ)
      = ∑ j ∈ range (r + 1), (d.choose j : ℝ) * ((C - 1 : ℕ) : ℝ) ^ j := by simp [hammingBallVol]
    _ ≤ ∑ j ∈ range (r + 1), (d.choose j : ℝ) * (C : ℝ) ^ r := by
        refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact le_trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le C 1) j)
          (pow_le_pow_right₀ hC1 (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    _ = (∑ j ∈ range (r + 1), (d.choose j : ℝ)) * (C : ℝ) ^ r := by rw [← sum_mul]
    _ ≤ (2 : ℝ) ^ d * (C : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right hsum_choose (pow_nonneg (le_of_lt hC_pos) r)
    _ ≤ (2 : ℝ) ^ d * (C : ℝ) ^ ((16 * (d : ℝ)) / (C : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_natCast (C : ℝ) r]
        exact Real.rpow_le_rpow_of_exponent_le hC1 hr_le_div
    _ = (2 * (C : ℝ) ^ (16 / (C : ℝ))) ^ d := by
        rw [mul_pow, ← Real.rpow_natCast ((C : ℝ) ^ (16 / (C : ℝ))) d,
          ← Real.rpow_mul (le_of_lt hC_pos)]
        congr 2; ring

/-! ### 5. Sum-of-Squares Shell and Rainbow 3-AP Criterion -/

private def sumSq {C d : ℕ} (v : Fin d → Fin C) : ℕ :=
  ∑ i : Fin d, (v i).1 ^ 2

private lemma sumSq_diff_ge_of_digits_mid {C d : ℕ} {x y z u v : Fin d → Fin C}
    (hmid : ∀ i : Fin d, (x i).1 + (z i).1 = 2 * (y i).1)
    (huv : (u = x ∧ v = y) ∨ (u = z ∧ v = y) ∨ (u = x ∧ v = z))
    (hpar : ∀ i : Fin d, (u i).1 % 2 = (v i).1 % 2) :
    2 * (hammingDist u v : ℤ) ≤
      (sumSq x : ℤ) + (sumSq z : ℤ) - 2 * (sumSq y : ℤ) := by
  have hterm_ge : ∀ i : Fin d,
      (if u i ≠ v i then (2 : ℤ) else 0) ≤
        ((x i).1 : ℤ) ^ 2 + ((z i).1 : ℤ) ^ 2 - 2 * ((y i).1 : ℤ) ^ 2 := by
    intro i
    have hmi : ((x i).1 : ℤ) + (z i).1 = 2 * (y i).1 := by exact_mod_cast hmid i
    have hpi := hpar i
    have hident : 2 * (((x i).1 : ℤ) ^ 2 + ((z i).1 : ℤ) ^ 2 - 2 * ((y i).1 : ℤ) ^ 2) =
        (((x i).1 : ℤ) - (z i).1) ^ 2 := by nlinarith
    have hident_xy : ((x i).1 : ℤ) ^ 2 + ((z i).1 : ℤ) ^ 2 - 2 * ((y i).1 : ℤ) ^ 2 =
        2 * (((x i).1 : ℤ) - (y i).1) ^ 2 := by nlinarith
    have hident_zy : ((x i).1 : ℤ) ^ 2 + ((z i).1 : ℤ) ^ 2 - 2 * ((y i).1 : ℤ) ^ 2 =
        2 * (((z i).1 : ℤ) - (y i).1) ^ 2 := by nlinarith
    split_ifs with hne
    · have hne_val : (u i).1 ≠ (v i).1 := fun h ↦ hne (Fin.ext h)
      have hdiff2 : 2 ≤ |((u i).1 : ℤ) - (v i).1| := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      have hsq4 : 4 ≤ (((u i).1 : ℤ) - (v i).1) ^ 2 := by
        have h1 : (2 : ℤ) ^ 2 ≤ |((u i).1 : ℤ) - (v i).1| ^ 2 := by nlinarith
        simpa [sq_abs] using h1
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
    · nlinarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) ↦ hterm_ge i
  have hlhs : ∑ i : Fin d, (if u i ≠ v i then (2 : ℤ) else 0) = 2 * (hammingDist u v : ℤ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
  have hrhs :
      ∑ i : Fin d, (((x i).1 : ℤ) ^ 2 + ((z i).1 : ℤ) ^ 2 - 2 * ((y i).1 : ℤ) ^ 2) =
        (sumSq x : ℤ) + (sumSq z : ℤ) - 2 * (sumSq y : ℤ) := by
    simp only [sumSq, Nat.cast_sum, Nat.cast_pow, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith

private lemma exists_product_coloring_of_shell {C d : ℕ} (hC : 2 ≤ C)
    (S : Finset (Fin d → Fin C))
    (hshell : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      (sumSq x : ℤ) + (sumSq z : ℤ) - 2 * (sumSq y : ℤ) <
        2 * (((min d ((16 * d) / C) : ℕ) : ℤ) + 1)) :
    ∃ χ : ℕ → ℕ,
      IsOnlyRainbowAP (C ^ d) 3 (S.image (baseShift C d)) χ ∧
        (((S.image (baseShift C d)).image χ).card : ℝ) ≤
          ((C ^ d : ℕ) : ℝ) ^ pachTomonBeta C := by
  classical
  set r := min d ((16 * d) / C)
  rcases exists_hamming_coloring C d r with ⟨χ₁, hχ₁⟩
  let κ := Fin (hammingBallVol C d r) × (Fin d → Fin (dyadicParityBound C))
  let χProd : (Fin d → Fin C) → κ := fun v ↦ (χ₁ v, fun i ↦ dyadicParityColor C (v i))
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let χNat : (Fin d → Fin C) → ℕ := fun v ↦ (e (χProd v)).1
  have hχNat_inj : ∀ u v, χNat u = χNat v → χProd u = χProd v :=
    fun _ _ h ↦ e.injective (Fin.ext h)
  let χ : ℕ → ℕ := fun m ↦ if h : ∃ v : Fin d → Fin C, baseShift C d v = m then
    χNat (Classical.choose h) else 0
  have hχ_shift : ∀ v : Fin d → Fin C, χ (baseShift C d v) = χNat v := by
    intro v
    have hex : ∃ w : Fin d → Fin C, baseShift C d w = baseShift C d v := ⟨v, rfl⟩
    simp only [χ, hex, ↓reduceDIte]
    rw [baseShift_injective (Classical.choose_spec hex)]
  refine ⟨χ, ⟨fun m hm ↦ ?_, ?_⟩, ?_⟩
  · rcases mem_image.mp hm with ⟨v, _, rfl⟩
    exact baseShift_mem_Icc v
  · intro Q hQ hQsub p hp q hq hχpq
    rcases mem_arithProgs.mp hQ with ⟨_, a, step, _, hstep, _, rfl⟩
    have hm0 : a ∈ S.image (baseShift C d) :=
      hQsub (mem_arithProg.mpr ⟨0, by omega, by simp⟩)
    have hm1 : a + step ∈ S.image (baseShift C d) :=
      hQsub (mem_arithProg.mpr ⟨1, by omega, by simp⟩)
    have hm2 : a + 2 * step ∈ S.image (baseShift C d) :=
      hQsub (mem_arithProg.mpr ⟨2, by omega, by simp⟩)
    rcases mem_image.mp hm0 with ⟨x, hxS, hx_eq⟩
    rcases mem_image.mp hm1 with ⟨y, hyS, hy_eq⟩
    rcases mem_image.mp hm2 with ⟨z, hzS, hz_eq⟩
    have hmid : baseVal C d x + baseVal C d z = 2 * baseVal C d y := by
      simp only [baseShift] at hx_eq hy_eq hz_eq; omega
    have hxy_ne : x ≠ y := fun h ↦ by subst h; omega
    have hyz_ne : y ≠ z := fun h ↦ by subst h; omega
    have hxz_ne : x ≠ z := fun h ↦ by subst h; omega
    have hnot_xy : χNat x ≠ χNat y := fun hEq ↦ by
      have hp' := hχNat_inj x y hEq
      have h2 := fun i ↦ congrFun (congrArg Prod.snd hp') i
      have hdist := hχ₁ x y hxy_ne (congrArg Prod.fst hp')
      have hdm := digits_mid_of_forward hC hmid (fun i ↦ (dyadicParityColor_eq_props (h2 i)).2)
      have hsq := sumSq_diff_ge_of_digits_mid hdm (Or.inl ⟨rfl, rfl⟩)
        (fun i ↦ (dyadicParityColor_eq_props (h2 i)).1)
      have hsh := hshell x hxS y hyS z hzS
      omega
    have hnot_zy : χNat z ≠ χNat y := fun hEq ↦ by
      have hp' := hχNat_inj z y hEq
      have h2 := fun i ↦ congrFun (congrArg Prod.snd hp') i
      have hdist := hχ₁ z y hyz_ne.symm (congrArg Prod.fst hp')
      have hdm' := digits_mid_of_forward hC (by omega : baseVal C d z + baseVal C d x =
        2 * baseVal C d y) (fun i ↦ (dyadicParityColor_eq_props (h2 i)).2)
      have hsq := sumSq_diff_ge_of_digits_mid (x := x) (fun i ↦ by have := hdm' i; omega)
        (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun i ↦ (dyadicParityColor_eq_props (h2 i)).1)
      have hsh := hshell x hxS y hyS z hzS
      omega
    have hnot_xz : χNat x ≠ χNat z := fun hEq ↦ by
      have hp' := hχNat_inj x z hEq
      have h2 := fun i ↦ congrFun (congrArg Prod.snd hp') i
      have hdist := hχ₁ x z hxz_ne (congrArg Prod.fst hp')
      have hdm := digits_mid_of_backward hC hmid (fun i ↦ (dyadicParityColor_eq_props (h2 i)).1)
      have hsq := sumSq_diff_ge_of_digits_mid hdm (Or.inr (Or.inr ⟨rfl, rfl⟩))
        (fun i ↦ (dyadicParityColor_eq_props (h2 i)).1)
      have hsh := hshell x hxS y hyS z hzS
      omega
    have hχ0 : χ a = χNat x := by rw [← hx_eq, hχ_shift]
    have hχ1 : χ (a + step) = χNat y := by rw [← hy_eq, hχ_shift]
    have hχ2 : χ (a + 2 * step) = χNat z := by rw [← hz_eq, hχ_shift]
    rcases mem_arithProg.mp (mem_coe.mp hp) with ⟨tp, htp, rfl⟩
    rcases mem_arithProg.mp (mem_coe.mp hq) with ⟨tq, htq, rfl⟩
    rcases (by omega : tp = 0 ∨ tp = 1 ∨ tp = 2) with rfl | rfl | rfl <;>
      rcases (by omega : tq = 0 ∨ tq = 1 ∨ tq = 2) with rfl | rfl | rfl
    · rfl
    · simp only [zero_mul, add_zero, one_mul, hχ0, hχ1] at hχpq; exact absurd hχpq hnot_xy
    · simp only [zero_mul, add_zero, hχ0, hχ2] at hχpq; exact absurd hχpq hnot_xz
    · simp only [zero_mul, add_zero, one_mul, hχ0, hχ1] at hχpq; exact absurd hχpq.symm hnot_xy
    · rfl
    · simp only [one_mul, hχ1, hχ2] at hχpq; exact absurd hχpq.symm hnot_zy
    · simp only [zero_mul, add_zero, hχ0, hχ2] at hχpq; exact absurd hχpq.symm hnot_xz
    · simp only [one_mul, hχ1, hχ2] at hχpq; exact absurd hχpq hnot_zy
    · rfl
  · have himg : (S.image (baseShift C d)).image χ = S.image χNat := by
      rw [image_image]; exact image_congr fun v _ ↦ hχ_shift v
    have hcard_nat : (S.image χNat).card ≤ hammingBallVol C d r * (dyadicParityBound C) ^ d := by
      have hsub : S.image χNat ⊆ (univ : Finset (Fin (Fintype.card κ))).image Fin.val := by
        intro c hc; rcases mem_image.mp hc with ⟨v, _, rfl⟩
        exact mem_image.mpr ⟨e (χProd v), mem_univ _, rfl⟩
      calc (S.image χNat).card
          ≤ ((univ : Finset (Fin (Fintype.card κ))).image Fin.val).card := card_le_card hsub
        _ ≤ (univ : Finset (Fin (Fintype.card κ))).card := card_image_le
        _ = Fintype.card κ := by simp
        _ = hammingBallVol C d r * (dyadicParityBound C) ^ d := by
            simp [κ, Fintype.card_prod, Fintype.card_fin]
    have hlog2_pos : 0 < Real.logb 2 (C : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < C))
    have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
    rw [himg, rpow_pachTomonBeta_eq hC]
    calc ((S.image χNat).card : ℝ)
        ≤ (hammingBallVol C d r : ℝ) * (dyadicParityBound C : ℝ) ^ d := by
          exact_mod_cast hcard_nat
      _ ≤ (2 * (C : ℝ) ^ (16 / (C : ℝ))) ^ d * (4 * Real.logb 2 (C : ℝ)) ^ d :=
          mul_le_mul (hammingBallVol_le_rpow hC)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (dyadicParityBound_le_four_logb hC) d)
            (by positivity) (by positivity)
      _ = (8 * (C : ℝ) ^ (16 / (C : ℝ)) * Real.logb 2 (C : ℝ)) ^ d := by
          rw [← mul_pow]; congr 1; ring
      _ ≤ (10 * (C : ℝ) ^ (16 / (C : ℝ)) * Real.logb 2 (C : ℝ)) ^ d := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          have : 0 < (C : ℝ) ^ (16 / (C : ℝ)) * Real.logb 2 (C : ℝ) := by positivity
          nlinarith

/-! ### 6. Case B (`1 ≤ d ≤ C^6`): Chebyshev Variance Bound and Pigeonhole -/

private lemma sumSq_variance_le {C d : ℕ} (hC : 1 ≤ C) :
    let μ : ℝ := (∑ a : Fin C, ((a.1 : ℝ) ^ 2)) / (C : ℝ)
    ∑ v : Fin d → Fin C, ((sumSq v : ℝ) - (d : ℝ) * μ) ^ 2 ≤
      ((C ^ d : ℕ) : ℝ) * (d : ℝ) * (C : ℝ) ^ 4 := by
  intro μ
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  let f : Fin C → ℝ := fun a ↦ (a.1 : ℝ) ^ 2 - μ
  have hsum_f : ∑ a : Fin C, f a = 0 := by
    simp only [f, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
    field_simp; ring
  have hμ_nonneg : 0 ≤ μ := div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (le_of_lt hC_pos)
  have hμ_le : μ ≤ (C : ℝ) ^ 2 := by
    rw [div_le_iff₀ hC_pos]
    calc ∑ a : Fin C, (a.1 : ℝ) ^ 2
        ≤ ∑ _a : Fin C, (C : ℝ) ^ 2 := sum_le_sum fun a _ ↦ by
          have ha : (a.1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_of_lt a.2
          nlinarith [Nat.cast_nonneg (α := ℝ) a.1]
      _ = (C : ℝ) ^ 2 * (C : ℝ) := by simp [mul_comm]
  have hf_sq_le : ∀ a : Fin C, f a ^ 2 ≤ (C : ℝ) ^ 4 := fun a ↦ by
    have ha : (a.1 : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 := by
      have ha1 : (a.1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_of_lt a.2
      nlinarith [Nat.cast_nonneg (α := ℝ) a.1]
    have habs : |f a| ≤ (C : ℝ) ^ 2 := abs_le.mpr ⟨by linarith [sq_nonneg (a.1 : ℝ)], by linarith⟩
    have h1 : |f a| ^ 2 ≤ ((C : ℝ) ^ 2) ^ 2 := by nlinarith [abs_nonneg (f a)]
    rw [sq_abs] at h1; linarith
  have hrewrite : ∀ v : Fin d → Fin C,
      ((sumSq v : ℝ) - (d : ℝ) * μ) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, f (v i) * f (v j) := fun v ↦ by
    have hsub : (sumSq v : ℝ) - (d : ℝ) * μ = ∑ i : Fin d, f (v i) := by
      simp only [sumSq, f, Nat.cast_sum, Nat.cast_pow, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsub, sq, sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
  simp_rw [hrewrite]
  rw [sum_comm, sum_congr rfl fun _ _ ↦ sum_comm]
  have hoff : ∀ i j : Fin d, i ≠ j → ∑ v : Fin d → Fin C, f (v i) * f (v j) = 0 := by
    intro i j hij
    let e := Equiv.piSplitAt i (fun _ : Fin d ↦ Fin C)
    have h1 : (∑ v : Fin d → Fin C, f (v i) * f (v j)) =
        ∑ p : Fin C × ({k : Fin d // k ≠ i} → Fin C), f p.1 * f (p.2 ⟨j, hij.symm⟩) :=
      Fintype.sum_equiv e _ _ fun v ↦ by simp [e, Equiv.piSplitAt]
    rw [h1, Fintype.sum_prod_type]
    simp only [← mul_sum, ← sum_mul, hsum_f, zero_mul]
  have hdiag : ∀ i : Fin d,
      ∑ v : Fin d → Fin C, f (v i) * f (v i) ≤ ((C ^ d : ℕ) : ℝ) * (C : ℝ) ^ 4 := by
    intro i
    let e := Equiv.piSplitAt i (fun _ : Fin d ↦ Fin C)
    have h1 : (∑ v : Fin d → Fin C, f (v i) * f (v i)) =
        ∑ p : Fin C × ({k : Fin d // k ≠ i} → Fin C), f p.1 ^ 2 :=
      Fintype.sum_equiv e _ _ fun v ↦ by simp [e, Equiv.piSplitAt, sq]
    rw [h1, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    have hcard_rest : Fintype.card ({k : Fin d // k ≠ i} → Fin C) = C ^ (d - 1) := by
      rw [Fintype.card_fun, Fintype.card_subtype_compl]
      simp [Fintype.card_fin]
    rw [hcard_rest]
    have hsum_sq : ∑ a : Fin C, f a ^ 2 ≤ (C : ℝ) * (C : ℝ) ^ 4 :=
      le_trans (sum_le_sum fun a _ ↦ hf_sq_le a) (by simp)
    have hd1 : d = (d - 1) + 1 := by have := i.2; omega
    calc ((C ^ (d - 1) : ℕ) : ℝ) * (∑ a : Fin C, f a ^ 2)
        ≤ ((C ^ (d - 1) : ℕ) : ℝ) * ((C : ℝ) * (C : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)
      _ = ((C ^ d : ℕ) : ℝ) * (C : ℝ) ^ 4 := by
          conv_rhs => rw [hd1, pow_succ]
          push_cast; ring
  calc ∑ i : Fin d, ∑ j : Fin d, ∑ v : Fin d → Fin C, f (v i) * f (v j)
      = ∑ i : Fin d, ∑ v : Fin d → Fin C, f (v i) * f (v i) :=
        sum_congr rfl fun i _ ↦ sum_eq_single i (fun j _ hji ↦ hoff i j hji.symm)
          (fun hm ↦ absurd (mem_univ i) hm)
    _ ≤ ∑ _i : Fin d, ((C ^ d : ℕ) : ℝ) * (C : ℝ) ^ 4 := sum_le_sum fun i _ ↦ hdiag i
    _ = ((C ^ d : ℕ) : ℝ) * (d : ℝ) * (C : ℝ) ^ 4 := by simp [mul_assoc, mul_left_comm]

private lemma exists_dense_shell_small_d {C d : ℕ} (hC : 2 ≤ C) (hd1 : 1 ≤ d)
    (hdle : d ≤ C ^ 6) (hr_lt : (16 * d) / C < d) :
    ∃ S : Finset (Fin d → Fin C),
      ((C ^ d : ℕ) : ℝ) - ((C ^ d : ℕ) : ℝ) ^ pachTomonAlpha C ≤ (S.card : ℝ) ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
          (sumSq x : ℤ) + (sumSq z : ℤ) - 2 * (sumSq y : ℤ) <
            2 * (((min d ((16 * d) / C) : ℕ) : ℤ) + 1) := by
  classical
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set r := min d ((16 * d) / C)
  have hr_eq : r = (16 * d) / C := min_eq_right (le_of_lt hr_lt)
  set W : ℕ := r + 1
  have hW_pos : 0 < W := Nat.succ_pos r
  have hW_gt : (16 * (d : ℝ)) / (C : ℝ) < (W : ℝ) := by
    have hnat : 16 * d < C * W := by
      rw [show W = (16 * d) / C + 1 by omega]
      exact Nat.lt_mul_div_succ (16 * d) (by omega)
    have hreal : 16 * (d : ℝ) < (C : ℝ) * (W : ℝ) := by exact_mod_cast hnat
    rw [div_lt_iff₀ hC_pos]; linarith
  set μ : ℝ := (∑ a : Fin C, ((a.1 : ℝ) ^ 2)) / (C : ℝ)
  set R : ℝ := Real.sqrt (2 * (d : ℝ)) * (C : ℝ) ^ 2
  set U : Finset (Fin d → Fin C) :=
    univ.filter (fun v ↦ ((sumSq v : ℝ) - (d : ℝ) * μ) ^ 2 ≤ 2 * (d : ℝ) * (C : ℝ) ^ 4)
  have hU_card : ((C ^ d : ℕ) : ℝ) / 2 ≤ (U.card : ℝ) := by
    have hmarkov : (Uᶜ.card : ℝ) * (2 * (d : ℝ) * (C : ℝ) ^ 4) ≤
        ((C ^ d : ℕ) : ℝ) * (d : ℝ) * (C : ℝ) ^ 4 := by
      calc (Uᶜ.card : ℝ) * (2 * (d : ℝ) * (C : ℝ) ^ 4)
          = ∑ _v ∈ Uᶜ, (2 * (d : ℝ) * (C : ℝ) ^ 4) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Uᶜ, ((sumSq v : ℝ) - (d : ℝ) * μ) ^ 2 := sum_le_sum fun v hv ↦ by
            have : ¬ ((sumSq v : ℝ) - (d : ℝ) * μ) ^ 2 ≤ 2 * (d : ℝ) * (C : ℝ) ^ 4 := by
              simpa [U] using hv
            linarith
        _ ≤ ∑ v : Fin d → Fin C, ((sumSq v : ℝ) - (d : ℝ) * μ) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ ((C ^ d : ℕ) : ℝ) * (d : ℝ) * (C : ℝ) ^ 4 := sumSq_variance_le (by omega)
    have hUc_le : (Uᶜ.card : ℝ) ≤ ((C ^ d : ℕ) : ℝ) / 2 := by
      have hpos : 0 < (d : ℝ) * (C : ℝ) ^ 4 := by positivity
      nlinarith
    have htot_r : (U.card : ℝ) + (Uᶜ.card : ℝ) = ((C ^ d : ℕ) : ℝ) := by
      exact_mod_cast (by rw [card_add_card_compl, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin] : U.card + Uᶜ.card = C ^ d)
    linarith
  set L₀ : ℤ := ⌊(d : ℝ) * μ - R⌋
  set M : ℕ := ⌊(2 * R + 1) / (W : ℝ)⌋₊ + 1
  let bucket : (Fin d → Fin C) → ℕ := fun v ↦ ((sumSq v : ℤ) - L₀).toNat / W
  have hU_mem : ∀ v ∈ U, L₀ ≤ (sumSq v : ℤ) ∧ bucket v ∈ range M := by
    intro v hv
    have hvsq : ((sumSq v : ℝ) - (d : ℝ) * μ) ^ 2 ≤ R ^ 2 := by
      have hRsq : R ^ 2 = 2 * (d : ℝ) * (C : ℝ) ^ 4 := by
        simp only [R, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))]; ring
      rw [hRsq]; exact (mem_filter.mp hv).2
    have habs : |(sumSq v : ℝ) - (d : ℝ) * μ| ≤ R := by
      have hR_nn : 0 ≤ R := by positivity
      nlinarith [sq_abs ((sumSq v : ℝ) - (d : ℝ) * μ), abs_nonneg ((sumSq v : ℝ) - (d : ℝ) * μ)]
    rw [abs_le] at habs
    have hL₀_int : L₀ ≤ (sumSq v : ℤ) := by
      exact_mod_cast le_trans (Int.floor_le _) (by linarith : (d : ℝ) * μ - R ≤ (sumSq v : ℝ))
    have htoNat_lt : (((sumSq v : ℤ) - L₀).toNat : ℝ) < 2 * R + 1 := by
      have hfl := Int.sub_one_lt_floor ((d : ℝ) * μ - R)
      have hcast : (((sumSq v : ℤ) - L₀).toNat : ℝ) = ((sumSq v : ℤ) - L₀ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (sumSq v : ℤ) - L₀)
      push_cast at hcast ⊢; linarith
    have hdiv_lt : (bucket v : ℝ) < (2 * R + 1) / (W : ℝ) :=
      lt_of_le_of_lt Nat.cast_div_le (div_lt_div_of_pos_right htoNat_lt (by positivity))
    have hM_gt : (2 * R + 1) / (W : ℝ) < (M : ℝ) := by
      push_cast [M]; exact Nat.lt_floor_add_one _
    exact ⟨hL₀_int, mem_range.mpr (by exact_mod_cast lt_trans hdiv_lt hM_gt)⟩
  have hpigeon : ∃ k ∈ range M, U.card ≤ M * (U.filter (fun v ↦ bucket v = k)).card := by
    by_contra hall; push Not at hall
    have hpart : U.card = ∑ k ∈ range M, (U.filter (fun v ↦ bucket v = k)).card := by
      rw [← card_biUnion]
      · congr 1; ext v; simp only [mem_biUnion, mem_filter]
        exact ⟨fun hv ↦ ⟨bucket v, (hU_mem v hv).2, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
      · intro k₁ _ k₂ _ hne
        exact disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hsum_lt := sum_lt_sum_of_nonempty ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ hall
    have hM_card : (range M).card = M := card_range M
    rw [← mul_sum, ← hpart, sum_const, hM_card, smul_eq_mul] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rcases hpigeon with ⟨k, _, hk_card⟩
  set S := U.filter (fun v ↦ bucket v = k)
  refine ⟨S, ?_, ?_⟩
  · have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    have hsqrt_d_le : Real.sqrt (d : ℝ) ≤ (C : ℝ) ^ 3 := by
      have hdle_r : (d : ℝ) ≤ ((C : ℝ) ^ 3) ^ 2 := by
        have h1 : (d : ℝ) ≤ (C : ℝ) ^ 6 := by exact_mod_cast hdle
        have h2 : ((C : ℝ) ^ 3) ^ 2 = (C : ℝ) ^ 6 := by ring
        linarith
      calc Real.sqrt (d : ℝ) ≤ Real.sqrt (((C : ℝ) ^ 3) ^ 2) := Real.sqrt_le_sqrt hdle_r
        _ = (C : ℝ) ^ 3 := Real.sqrt_sq (by positivity)
    have hM_le : (M : ℝ) ≤ 3 * (C : ℝ) ^ 3 / Real.sqrt (d : ℝ) := by
      have hM1 : (M : ℝ) ≤ (2 * R + 1) / (W : ℝ) + 1 := by
        have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 * R + 1) / (W : ℝ))
        push_cast [M]; linarith
      have h2RW : 2 * R / (W : ℝ) ≤ (1 / 4 : ℝ) * ((C : ℝ) ^ 3 / Real.sqrt (d : ℝ)) := by
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        have h1 : 2 * R / (W : ℝ) ≤ 2 * R / ((16 * (d : ℝ)) / (C : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_lt hW_gt)
        have h2 : 2 * R / ((16 * (d : ℝ)) / (C : ℝ)) =
            (Real.sqrt 2 / 8) * ((C : ℝ) ^ 3 / Real.sqrt (d : ℝ)) := by
          have hR_eq : R = Real.sqrt 2 * Real.sqrt (d : ℝ) * (C : ℝ) ^ 2 := by
            simp only [R, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          rw [hR_eq]
          have hsq := Real.mul_self_sqrt (le_of_lt hd_pos)
          field_simp; nlinarith
        have h3 := mul_le_mul_of_nonneg_right (by linarith : Real.sqrt 2 / 8 ≤ 1 / 4)
          (by positivity : (0 : ℝ) ≤ (C : ℝ) ^ 3 / Real.sqrt (d : ℝ))
        linarith
      have h1W : 1 / (W : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hW_pos)
      have hone_le : 1 ≤ (C : ℝ) ^ 3 / Real.sqrt (d : ℝ) := (one_le_div hsqrt_d_pos).mpr hsqrt_d_le
      have hsplit : (2 * R + 1) / (W : ℝ) + 1 = 2 * R / (W : ℝ) + 1 / (W : ℝ) + 1 := by ring
      have h3eq : 3 * (C : ℝ) ^ 3 / Real.sqrt (d : ℝ) =
          3 * ((C : ℝ) ^ 3 / Real.sqrt (d : ℝ)) := by ring
      linarith
    have hS_ge_frac : (Real.sqrt (d : ℝ) / (6 * (C : ℝ) ^ 3)) * ((C ^ d : ℕ) : ℝ) ≤
      (S.card : ℝ) := by
      have hk_r : (U.card : ℝ) ≤ (M : ℝ) * (S.card : ℝ) := by exact_mod_cast hk_card
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hS_ge : (U.card : ℝ) / (M : ℝ) ≤ (S.card : ℝ) := by rwa [div_le_iff₀ hM_pos, mul_comm]
      have hdiv : ((C ^ d : ℕ) : ℝ) / 2 / (3 * (C : ℝ) ^ 3 / Real.sqrt (d : ℝ)) ≤
          (U.card : ℝ) / (M : ℝ) :=
        le_trans (div_le_div_of_nonneg_left (by positivity) hM_pos hM_le)
          (div_le_div_of_nonneg_right hU_card (le_of_lt hM_pos))
      have heq : ((C ^ d : ℕ) : ℝ) / 2 / (3 * (C : ℝ) ^ 3 / Real.sqrt (d : ℝ)) =
          (Real.sqrt (d : ℝ) / (6 * (C : ℝ) ^ 3)) * ((C ^ d : ℕ) : ℝ) := by field_simp; ring
      linarith
    rw [rpow_pachTomonAlpha_eq hC]
    have hexp : 1 - Real.exp (-(d : ℝ) / (18 * (C : ℝ) ^ 6)) ≤ (d : ℝ) / (18 * (C : ℝ) ^ 6) := by
      have h1 := Real.add_one_le_exp (-(d : ℝ) / (18 * (C : ℝ) ^ 6))
      have h2 : -(d : ℝ) / (18 * (C : ℝ) ^ 6) = -((d : ℝ) / (18 * (C : ℝ) ^ 6)) := neg_div _ _
      linarith
    have hcomp : (d : ℝ) / (18 * (C : ℝ) ^ 6) ≤ Real.sqrt (d : ℝ) / (6 * (C : ℝ) ^ 3) := by
      have hsq := Real.mul_self_sqrt (le_of_lt hd_pos)
      have hC3 : (0 : ℝ) ≤ (C : ℝ) ^ 3 := by positivity
      have hC6 : (C : ℝ) ^ 6 = (C : ℝ) ^ 3 * (C : ℝ) ^ 3 := by ring
      have hprod : (d : ℝ) ≤ Real.sqrt (d : ℝ) * (C : ℝ) ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_left hsqrt_d_le (le_of_lt hsqrt_d_pos)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hCd_nn : (0 : ℝ) ≤ ((C ^ d : ℕ) : ℝ) := by positivity
    calc ((C ^ d : ℕ) : ℝ) - ((C ^ d : ℕ) : ℝ) * Real.exp (-(d : ℝ) / (18 * (C : ℝ) ^ 6))
        = ((C ^ d : ℕ) : ℝ) * (1 - Real.exp (-(d : ℝ) / (18 * (C : ℝ) ^ 6))) := by ring
      _ ≤ ((C ^ d : ℕ) : ℝ) * ((d : ℝ) / (18 * (C : ℝ) ^ 6)) :=
          mul_le_mul_of_nonneg_left hexp hCd_nn
      _ ≤ ((C ^ d : ℕ) : ℝ) * (Real.sqrt (d : ℝ) / (6 * (C : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hcomp hCd_nn
      _ ≤ (S.card : ℝ) := by linarith
  · intro x hx y hy z hz
    have hbd : ∀ v ∈ S, L₀ + (k : ℤ) * (W : ℤ) ≤ (sumSq v : ℤ) ∧
        (sumSq v : ℤ) ≤ L₀ + ((k : ℤ) + 1) * (W : ℤ) - 1 := fun v hv ↦ by
      have hL₀ := (hU_mem v (mem_filter.mp hv).1).1
      have hvb : bucket v = k := (mem_filter.mp hv).2
      set t := ((sumSq v : ℤ) - L₀).toNat
      have ht_cast : (t : ℤ) = (sumSq v : ℤ) - L₀ := Int.toNat_of_nonneg (by omega)
      have h1 : (k : ℤ) * (W : ℤ) ≤ (t : ℤ) := by
        exact_mod_cast (by rw [← hvb, Nat.mul_comm]; exact Nat.mul_div_le t W : k * W ≤ t)
      have h2 : (t : ℤ) < ((k : ℤ) + 1) * (W : ℤ) := by
        exact_mod_cast (by rw [← hvb, Nat.mul_comm]; exact Nat.lt_mul_div_succ t hW_pos :
          t < (k + 1) * W)
      omega
    have hx' := hbd x hx; have hy' := hbd y hy; have hz' := hbd z hz
    have hmul : ((k : ℤ) + 1) * (W : ℤ) = (k : ℤ) * (W : ℤ) + (W : ℤ) := by ring
    have hWz : (W : ℤ) = (r : ℤ) + 1 := by exact_mod_cast rfl
    omega

/-! ### 7. Case C (`C^6 < d`): Elementary Hoeffding Inequality on Finite Sums -/

private lemma hoeffding_1d {p h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) :
    Real.exp (-p * h) * (1 - p + p * Real.exp h) ≤ Real.exp (h ^ 2 / 8) := by
  by_cases hp_zero : p = 0
  · subst hp_zero; simp only [neg_zero, zero_mul, Real.exp_zero, sub_zero, add_zero, one_mul]
    exact Real.one_le_exp (by positivity)
  by_cases hp_one : p = 1
  · subst hp_one
    rw [show Real.exp (-1 * h) * (1 - 1 + 1 * Real.exp h) = 1 by simp [← Real.exp_add]]
    exact Real.one_le_exp (by positivity)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_one)
  let g : ℝ → ℝ := fun x ↦ 1 - p + p * Real.exp x
  have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦ by dsimp only [g]; positivity
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (p * Real.exp x) x := fun x ↦ by
    simpa [g] using ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
  let ψ : ℝ → ℝ := fun x ↦ -p * x + Real.log (g x)
  let ψ' : ℝ → ℝ := fun x ↦ -p + p * Real.exp x / g x
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t ↦ -p * t) (-p) x := by
      simpa using (hasDerivAt_id x).const_mul (-p)
    exact h1.add ((hg_deriv x).log (ne_of_gt (hg_pos x)))
  let ψ'' : ℝ → ℝ := fun x ↦ p * Real.exp x * (1 - p) / (g x) ^ 2
  have hψ'_deriv : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x := fun x ↦ by
    have hq := ((Real.hasDerivAt_exp x).const_mul p).div (hg_deriv x) (ne_of_gt (hg_pos x))
    rw [show (p * Real.exp x * g x - p * Real.exp x * (p * Real.exp x)) / (g x) ^ 2 = ψ'' x by
      dsimp only [g, ψ'']; ring] at hq
    simpa [ψ'] using hq.const_add (-p)
  have hψ''_le : ∀ x : ℝ, ψ'' x ≤ 1 / 4 := fun x ↦ by
    set q := p * Real.exp x / g x
    have hq_eq : ψ'' x = q * (1 - q) := by
      dsimp only [q, ψ'', g]; have := ne_of_gt (hg_pos x); field_simp; ring
    rw [hq_eq]; nlinarith [sq_nonneg (q - 1 / 2)]
  let φ₁ : ℝ → ℝ := fun x ↦ x / 4 - ψ' x
  have hφ₁_deriv : ∀ x : ℝ, HasDerivAt φ₁ (1 / 4 - ψ'' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const (4 : ℝ)
    exact h1.sub (hψ'_deriv x)
  have hφ₁_mono : Monotone φ₁ :=
    monotone_of_deriv_nonneg (fun x ↦ (hφ₁_deriv x).differentiableAt)
      (fun x ↦ by rw [(hφ₁_deriv x).deriv]; linarith [hψ''_le x])
  have hφ₁_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ φ₁ x := fun x hx ↦ by
    simpa [φ₁, ψ', g] using hφ₁_mono hx
  let φ₂ : ℝ → ℝ := fun x ↦ x ^ 2 / 8 - ψ x
  have hφ₂_deriv : ∀ x : ℝ, HasDerivAt φ₂ (φ₁ x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 8) (x / 4) x := by
      convert (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2)
        (2 * x) x).div_const
        (8 : ℝ) using 1
      ring
    exact h1.sub (hψ_deriv x)
  have hφ₂_mono : MonotoneOn φ₂ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hφ₂_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hφ₂_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hφ₂_deriv x).deriv]; exact hφ₁_nonneg x (le_of_lt hx))
  have hψ_le : ψ h ≤ h ^ 2 / 8 := by
    have h0le : φ₂ 0 ≤ φ₂ h := hφ₂_mono (Set.mem_Ici.mpr le_rfl) hh hh
    have hφ₂_zero : φ₂ 0 = 0 := by simp [φ₂, ψ, g]
    rw [hφ₂_zero] at h0le; dsimp only [φ₂] at h0le; linarith
  calc Real.exp (-p * h) * (1 - p + p * Real.exp h)
      = Real.exp (ψ h) := by dsimp only [ψ, g]; rw [Real.exp_add, Real.exp_log (hg_pos h)]
    _ ≤ Real.exp (h ^ 2 / 8) := Real.exp_le_exp.mpr hψ_le

private lemma hoeffding_mgf_fin {C : ℕ} (hC : 1 ≤ C) {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t)
    (f : Fin C → ℝ) (hf : ∀ a : Fin C, 0 ≤ f a ∧ f a ≤ M) :
    let μ := (∑ a : Fin C, f a) / (C : ℝ)
    ∑ a : Fin C, Real.exp (t * (f a - μ)) ≤ (C : ℝ) * Real.exp (t ^ 2 * M ^ 2 / 8) := by
  intro μ
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  set p := μ / M
  have hμ0 : 0 ≤ μ := div_nonneg (sum_nonneg fun a _ ↦ (hf a).1) (le_of_lt hC_pos)
  have hμM : μ ≤ M := by
    rw [div_le_iff₀ hC_pos]
    exact le_trans (sum_le_sum fun a _ ↦ (hf a).2) (by simp [mul_comm])
  have hconv : ∀ a : Fin C,
      Real.exp (t * f a) ≤ (1 - f a / M) + (f a / M) * Real.exp (t * M) := fun a ↦ by
    set u := f a / M
    have hu0 : 0 ≤ u := div_nonneg (hf a).1 (le_of_lt hM)
    have hu1 : u ≤ 1 := (div_le_one hM).mpr (hf a).2
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * M))
      (by linarith : 0 ≤ 1 - u) hu0 (by ring : (1 - u) + u = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    rwa [show u * (t * M) = t * f a by dsimp only [u]; field_simp] at hc
  have hsum_le :
      (∑ a : Fin C, Real.exp (t * f a)) / (C : ℝ) ≤ 1 - p + p * Real.exp (t * M) := by
    have h1 := sum_le_sum fun a (_ : a ∈ univ) ↦ hconv a
    have h2 : ∑ a : Fin C, ((1 - f a / M) + (f a / M) * Real.exp (t * M)) =
        (C : ℝ) * (1 - p + p * Real.exp (t * M)) := by
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, div_eq_mul_inv, ← sum_mul]
      dsimp only [p, μ]; field_simp
    rw [div_le_iff₀ hC_pos]; linarith
  have hfactor : ∑ a : Fin C, Real.exp (t * (f a - μ)) =
      Real.exp (-t * μ) * ∑ a : Fin C, Real.exp (t * f a) := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hfactor]
  have h1d := hoeffding_1d (div_nonneg hμ0 (le_of_lt hM)) ((div_le_one hM).mpr hμM)
    (mul_nonneg ht (le_of_lt hM))
  rw [show -p * (t * M) = -t * μ by dsimp only [p]; field_simp,
    show (t * M) ^ 2 / 8 = t ^ 2 * M ^ 2 / 8 by ring] at h1d
  calc Real.exp (-t * μ) * ∑ a : Fin C, Real.exp (t * f a)
      = (C : ℝ) * (Real.exp (-t * μ) * ((∑ a : Fin C, Real.exp (t * f a)) / (C : ℝ))) := by
        field_simp
    _ ≤ (C : ℝ) * (Real.exp (-t * μ) * (1 - p + p * Real.exp (t * M))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_le (le_of_lt (Real.exp_pos _))) (le_of_lt hC_pos)
    _ ≤ (C : ℝ) * Real.exp (t ^ 2 * M ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left h1d (le_of_lt hC_pos)

private lemma hoeffding_upper_tail {C d : ℕ} (hC : 1 ≤ C) {M τ : ℝ} (hM : 0 < M) (hτ : 0 ≤ τ)
    (f : Fin C → ℝ) (hf : ∀ a : Fin C, 0 ≤ f a ∧ f a ≤ M) :
    let μ := (∑ a : Fin C, f a) / (C : ℝ)
    ((univ.filter (fun v : Fin d → Fin C ↦
        τ * (d : ℝ) ≤ (∑ i : Fin d, f (v i)) - (d : ℝ) * μ)).card : ℝ) ≤
      ((C ^ d : ℕ) : ℝ) * Real.exp (-2 * (d : ℝ) * τ ^ 2 / M ^ 2) := by
  intro μ
  set t := 4 * τ / M ^ 2
  have ht : 0 ≤ t := by positivity
  set E := univ.filter (fun v : Fin d → Fin C ↦
    τ * (d : ℝ) ≤ (∑ i : Fin d, f (v i)) - (d : ℝ) * μ)
  have hprod_sum :
      ∑ v : Fin d → Fin C, Real.exp (t * ((∑ i : Fin d, f (v i)) - (d : ℝ) * μ)) =
        (∑ a : Fin C, Real.exp (t * (f a - μ))) ^ d := by
    rw [show (∑ a : Fin C, Real.exp (t * (f a - μ))) ^ d =
      ∏ _i : Fin d, ∑ a : Fin C, Real.exp (t * (f a - μ)) by simp, Fintype.prod_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← Real.exp_sum]
    congr 1
    simp only [mul_sub, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hsum_bd :
      ∑ v : Fin d → Fin C, Real.exp (t * ((∑ i : Fin d, f (v i)) - (d : ℝ) * μ)) ≤
        ((C ^ d : ℕ) : ℝ) * Real.exp ((d : ℝ) * (t ^ 2 * M ^ 2 / 8)) := by
    rw [hprod_sum]
    calc (∑ a : Fin C, Real.exp (t * (f a - μ))) ^ d
        ≤ ((C : ℝ) * Real.exp (t ^ 2 * M ^ 2 / 8)) ^ d :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ le_of_lt (Real.exp_pos _))
            (hoeffding_mgf_fin hC hM ht f hf) d
      _ = ((C ^ d : ℕ) : ℝ) * Real.exp ((d : ℝ) * (t ^ 2 * M ^ 2 / 8)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
  have hmarkov : (E.card : ℝ) * Real.exp (t * (τ * (d : ℝ))) ≤
      ((C ^ d : ℕ) : ℝ) * Real.exp ((d : ℝ) * (t ^ 2 * M ^ 2 / 8)) := by
    calc (E.card : ℝ) * Real.exp (t * (τ * (d : ℝ)))
        = ∑ _v ∈ E, Real.exp (t * (τ * (d : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ E, Real.exp (t * ((∑ i : Fin d, f (v i)) - (d : ℝ) * μ)) :=
          sum_le_sum fun v hv ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hv).2 ht)
      _ ≤ ∑ v : Fin d → Fin C, Real.exp (t * ((∑ i : Fin d, f (v i)) - (d : ℝ) * μ)) :=
          sum_le_univ_sum_of_nonneg fun _ ↦ le_of_lt (Real.exp_pos _)
      _ ≤ ((C ^ d : ℕ) : ℝ) * Real.exp ((d : ℝ) * (t ^ 2 * M ^ 2 / 8)) := hsum_bd
  have hexp_eq :
      (d : ℝ) * (t ^ 2 * M ^ 2 / 8) - t * (τ * (d : ℝ)) = -2 * (d : ℝ) * τ ^ 2 / M ^ 2 := by
    dsimp only [t]; field_simp; ring
  rwa [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub, hexp_eq] at hmarkov

private lemma exists_dense_shell_large_d {C d : ℕ} (hC : 2 ≤ C) (hdgt : C ^ 6 < d)
    (hr_lt : (16 * d) / C < d) :
    ∃ S : Finset (Fin d → Fin C),
      ((C ^ d : ℕ) : ℝ) - ((C ^ d : ℕ) : ℝ) ^ pachTomonAlpha C ≤ (S.card : ℝ) ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
          (sumSq x : ℤ) + (sumSq z : ℤ) - 2 * (sumSq y : ℤ) <
            2 * (((min d ((16 * d) / C) : ℕ) : ℤ) + 1) := by
  classical
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  set r := min d ((16 * d) / C)
  have hr_eq : r = (16 * d) / C := min_eq_right (le_of_lt hr_lt)
  have hr_gt : (16 * (d : ℝ)) / (C : ℝ) < (r : ℝ) + 1 := by
    have hnat : 16 * d < C * (r + 1) := by rw [hr_eq]; exact Nat.lt_mul_div_succ (16 * d) (by omega)
    have hreal : 16 * (d : ℝ) < (C : ℝ) * ((r : ℝ) + 1) := by exact_mod_cast hnat
    rw [div_lt_iff₀ hC_pos]; linarith
  set μ : ℝ := (∑ a : Fin C, ((a.1 : ℝ) ^ 2)) / (C : ℝ)
  set τ : ℝ := 8 / (C : ℝ)
  set S : Finset (Fin d → Fin C) :=
    univ.filter (fun v ↦ |(sumSq v : ℝ) - (d : ℝ) * μ| < τ * (d : ℝ))
  let f₁ : Fin C → ℝ := fun a ↦ (a.1 : ℝ) ^ 2
  let f₂ : Fin C → ℝ := fun a ↦ (C : ℝ) ^ 2 - (a.1 : ℝ) ^ 2
  have hf₁ : ∀ a : Fin C, 0 ≤ f₁ a ∧ f₁ a ≤ (C : ℝ) ^ 2 := fun a ↦ by
    refine ⟨sq_nonneg _, ?_⟩
    have ha : (a.1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_of_lt a.2
    nlinarith [Nat.cast_nonneg (α := ℝ) a.1]
  have hf₂ : ∀ a : Fin C, 0 ≤ f₂ a ∧ f₂ a ≤ (C : ℝ) ^ 2 := fun a ↦
    ⟨sub_nonneg.mpr (hf₁ a).2, by linarith [sq_nonneg (a.1 : ℝ)]⟩
  have hμ₂ : (∑ a : Fin C, f₂ a) / (C : ℝ) = (C : ℝ) ^ 2 - μ := by
    simp only [f₂, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
    field_simp
  have hup := hoeffding_upper_tail (d := d) (by omega : 1 ≤ C) (M := (C : ℝ) ^ 2) (τ := τ)
    (by positivity) (by positivity) f₁ hf₁
  have hlo := hoeffding_upper_tail (d := d) (by omega : 1 ≤ C) (M := (C : ℝ) ^ 2) (τ := τ)
    (by positivity) (by positivity) f₂ hf₂
  have hexp_simp : -2 * (d : ℝ) * τ ^ 2 / ((C : ℝ) ^ 2) ^ 2 = -128 * (d : ℝ) / (C : ℝ) ^ 6 := by
    dsimp only [τ]; field_simp; ring
  rw [hexp_simp] at hup hlo
  set E₁ := univ.filter (fun v : Fin d → Fin C ↦
    τ * (d : ℝ) ≤ (∑ i : Fin d, f₁ (v i)) - (d : ℝ) * μ)
  set E₂ := univ.filter (fun v : Fin d → Fin C ↦
    τ * (d : ℝ) ≤ (∑ i : Fin d, f₂ (v i)) - (d : ℝ) * ((∑ a : Fin C, f₂ a) / (C : ℝ)))
  have hsub : Sᶜ ⊆ E₁ ∪ E₂ := by
    intro v hv
    have hnot : τ * (d : ℝ) ≤ |(sumSq v : ℝ) - (d : ℝ) * μ| := by simpa [S, not_lt] using hv
    have hsum1 : ∑ i : Fin d, f₁ (v i) = (sumSq v : ℝ) := by simp [f₁, sumSq]
    have hsum2 : (∑ i : Fin d, f₂ (v i)) - (d : ℝ) * ((∑ a : Fin C, f₂ a) / (C : ℝ)) =
        (d : ℝ) * μ - (sumSq v : ℝ) := by
      rw [hμ₂]; simp only [f₂, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show ∑ i : Fin d, ((v i).1 : ℝ) ^ 2 = (sumSq v : ℝ) by simp [sumSq]]; ring
    rw [mem_union]
    rcases le_abs.mp hnot with hge | hle
    · left; exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
    · right; exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
  have hSc_le : (Sᶜ.card : ℝ) ≤
      2 * ((C ^ d : ℕ) : ℝ) * Real.exp (-128 * (d : ℝ) / (C : ℝ) ^ 6) := by
    have hcard_r : (Sᶜ.card : ℝ) ≤ (E₁.card : ℝ) + (E₂.card : ℝ) := by
      exact_mod_cast le_trans (card_le_card hsub) (card_union_le _ _)
    linarith
  have h2exp : 2 * Real.exp (-128 * (d : ℝ) / (C : ℝ) ^ 6) ≤
      Real.exp (-(d : ℝ) / (18 * (C : ℝ) ^ 6)) := by
    have hratio : (1 : ℝ) ≤ (d : ℝ) / (C : ℝ) ^ 6 :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast le_of_lt hdgt)
    have hgap : (1 : ℝ) ≤ -(d : ℝ) / (18 * (C : ℝ) ^ 6) - (-128 * (d : ℝ) / (C : ℝ) ^ 6) := by
      have : -(d : ℝ) / (18 * (C : ℝ) ^ 6) - (-128 * (d : ℝ) / (C : ℝ) ^ 6) =
          (2303 / 18 : ℝ) * ((d : ℝ) / (C : ℝ) ^ 6) := by ring
      linarith
    have h2le : (2 : ℝ) ≤
        Real.exp (-(d : ℝ) / (18 * (C : ℝ) ^ 6) - (-128 * (d : ℝ) / (C : ℝ) ^ 6)) :=
      le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_le_exp.mpr hgap)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h2le; linarith
  refine ⟨S, ?_, ?_⟩
  · rw [rpow_pachTomonAlpha_eq hC]
    have htot_r : (S.card : ℝ) + (Sᶜ.card : ℝ) = ((C ^ d : ℕ) : ℝ) := by
      exact_mod_cast (by rw [card_add_card_compl, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin] : S.card + Sᶜ.card = C ^ d)
    have hSc_bd : (Sᶜ.card : ℝ) ≤
        ((C ^ d : ℕ) : ℝ) * Real.exp (-(d : ℝ) / (18 * (C : ℝ) ^ 6)) :=
      le_trans (by linarith) (mul_le_mul_of_nonneg_left h2exp (by positivity))
    linarith
  · intro x hx y hy z hz
    have hxa := abs_lt.mp (mem_filter.mp hx).2
    have hya := abs_lt.mp (mem_filter.mp hy).2
    have hza := abs_lt.mp (mem_filter.mp hz).2
    have hreal : (sumSq x : ℝ) + (sumSq z : ℝ) - 2 * (sumSq y : ℝ) < 2 * ((r : ℝ) + 1) := by
      have h4τ : 4 * (τ * (d : ℝ)) = 2 * ((16 * (d : ℝ)) / (C : ℝ)) := by dsimp only [τ]; ring
      linarith
    exact_mod_cast hreal

/-! ### 8. Main Theorem (Theorem II.1) and Non-Degenerate Witnesses -/

/-- **Theorem II.1** (`\label{thm:pach}`, lines 156--158 of
`main.tex`; Pach--Tomon 2020): for every integer `C ≥ 2` and every
`d : ℕ`, there exist a subset `A ⊆ Icc 1 (C ^ d)` and a coloring `χ : ℕ → ℕ` such that `(A, χ)` is
an `(pachTomonAlpha C, pachTomonBeta C)`-only rainbow `3`-APs set in `[C ^ d]`. -/
theorem exists_pachTomon_onlyRainbowThreeAPSet {C d : ℕ} (hC : 2 ≤ C) :
    ∃ (A : Finset ℕ) (χ : ℕ → ℕ),
      IsAlphaBetaOnlyRainbowThreeAPSet (C ^ d) (pachTomonAlpha C) (pachTomonBeta C) A χ := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨{1}, id, ?_⟩
    rw [isAlphaBetaOnlyRainbowThreeAPSet_iff, pow_zero]
    exact ⟨isOnlyRainbowAP_of_injOn (by simp) (by simp), by simp, by simp⟩
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    by_cases hfull : d ≤ (16 * d) / C
    · set r := min d ((16 * d) / C)
      have hr_eq : r = d := min_eq_left hfull
      rcases exists_hamming_coloring C d r with ⟨χ₁, hχ₁⟩
      let χ : ℕ → ℕ := fun m ↦
        if h : ∃ v : Fin d → Fin C, baseShift C d v = m then (χ₁ (Classical.choose h)).1 else 0
      have hχ_shift : ∀ v : Fin d → Fin C, χ (baseShift C d v) = (χ₁ v).1 := fun v ↦ by
        have hex : ∃ w : Fin d → Fin C, baseShift C d w = baseShift C d v := ⟨v, rfl⟩
        simp only [χ, hex, ↓reduceDIte]
        rw [baseShift_injective (Classical.choose_spec hex)]
      set A := (univ : Finset (Fin d → Fin C)).image (baseShift C d)
      refine ⟨A, χ, ?_⟩
      rw [isAlphaBetaOnlyRainbowThreeAPSet_iff]
      refine ⟨isOnlyRainbowAP_of_injOn (fun m hm ↦ ?_) (fun p hp q hq hEq ↦ ?_), ?_, ?_⟩
      · rcases mem_image.mp hm with ⟨v, _, rfl⟩; exact baseShift_mem_Icc v
      · rcases mem_image.mp (mem_coe.mp hp) with ⟨u, _, rfl⟩
        rcases mem_image.mp (mem_coe.mp hq) with ⟨v, _, rfl⟩
        rw [hχ_shift u, hχ_shift v] at hEq
        by_contra hne
        have hgt := hχ₁ u v (fun h ↦ hne (congrArg (baseShift C d) h)) (Fin.ext hEq)
        have hle := hammingDist_le u v
        omega
      · have hcard : A.card = C ^ d := by
          rw [card_image_of_injective _ baseShift_injective, card_univ,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        rw [hcard]; linarith [Real.rpow_nonneg (Nat.cast_nonneg (C ^ d)) (pachTomonAlpha C)]
      · have himg : A.image χ = (univ : Finset (Fin d → Fin C)).image (fun v ↦ (χ₁ v).1) := by
          rw [image_image]; exact image_congr fun v _ ↦ hχ_shift v
        have hcard_le : (A.image χ).card ≤ hammingBallVol C d r := by
          rw [himg]
          have hsub : (univ : Finset (Fin d → Fin C)).image (fun v ↦ (χ₁ v).1) ⊆
              (univ : Finset (Fin (hammingBallVol C d r))).image Fin.val := fun c hc ↦ by
            rcases mem_image.mp hc with ⟨v, _, rfl⟩
            exact mem_image.mpr ⟨χ₁ v, mem_univ _, rfl⟩
          calc ((univ : Finset (Fin d → Fin C)).image (fun v ↦ (χ₁ v).1)).card
              ≤ ((univ : Finset (Fin (hammingBallVol C d r))).image Fin.val).card :=
                card_le_card hsub
            _ ≤ (univ : Finset (Fin (hammingBallVol C d r))).card := card_image_le
            _ = hammingBallVol C d r := by simp
        have hlog2_ge : (1 : ℝ) ≤ Real.logb 2 (C : ℝ) := by
          rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
          norm_num; exact_mod_cast hC
        rw [rpow_pachTomonBeta_eq hC]
        calc ((A.image χ).card : ℝ)
            ≤ (hammingBallVol C d r : ℝ) := by exact_mod_cast hcard_le
          _ ≤ (2 * (C : ℝ) ^ (16 / (C : ℝ))) ^ d := hammingBallVol_le_rpow hC
          _ ≤ (10 * (C : ℝ) ^ (16 / (C : ℝ)) * Real.logb 2 (C : ℝ)) ^ d := by
              refine pow_le_pow_left₀ (by positivity) ?_ d
              have hpos : 0 < (C : ℝ) ^ (16 / (C : ℝ)) := by positivity
              nlinarith
    · have hr_lt : (16 * d) / C < d := Nat.lt_of_not_ge hfull
      have hshell := if hdle : d ≤ C ^ 6 then
          exists_dense_shell_small_d hC hd1 hdle hr_lt
        else
          exists_dense_shell_large_d hC (Nat.lt_of_not_ge hdle) hr_lt
      rcases hshell with ⟨S, hScard, hSwidth⟩
      rcases exists_product_coloring_of_shell hC S hSwidth with ⟨χ, hrain, hcol⟩
      refine ⟨S.image (baseShift C d), χ, ?_⟩
      rw [isAlphaBetaOnlyRainbowThreeAPSet_iff]
      refine ⟨hrain, ?_, hcol⟩
      rw [card_image_of_injective S baseShift_injective]
      exact hScard

/-- Witness that `pachTomonBeta 1000 < 1`, so the coloring uses sublinearly many colors. -/
theorem pachTomonBeta_1000_lt_one : pachTomonBeta 1000 < 1 := by
  rw [pachTomonBeta_def]
  have h1000_gt1 : (1 : ℝ) < (1000 : ℝ) := by norm_num
  have hlog2_pos : 0 < Real.logb 2 (1000 : ℝ) := Real.logb_pos (by norm_num) h1000_gt1
  have hlog2_lt : Real.logb 2 (1000 : ℝ) < 10 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1000)]
    norm_num
  have hrpow_lt : (1000 : ℝ) ^ (16 / (1000 : ℝ)) < 2 := by
    have hpow : ((1000 : ℝ) ^ (16 / (1000 : ℝ))) ^ (125 : ℕ) < (2 : ℝ) ^ (125 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show 16 / (1000 : ℝ) * (125 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    by_contra hge; push Not at hge
    exact not_le_of_gt hpow (pow_le_pow_left₀ (by norm_num) hge 125)
  have hbase_lt :
      10 * (1000 : ℝ) ^ (16 / (1000 : ℝ)) * Real.logb 2 (1000 : ℝ) < (1000 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]; nlinarith
  have hbase_pos : 0 < 10 * (1000 : ℝ) ^ (16 / (1000 : ℝ)) * Real.logb 2 (1000 : ℝ) :=
    mul_pos (mul_pos (by norm_num) (by positivity)) hlog2_pos
  exact (Real.logb_lt_iff_lt_rpow h1000_gt1 hbase_pos).mpr hbase_lt

/-- Non-degenerate density and $3$-AP witness for Theorem II.1: whenever `C ≥ 2` and
`36 * C ^ 6 ≤ d`, the Pach--Tomon set `A ⊆ Icc 1 (C ^ d)` has cardinality at least `C^d / 2` and
contains an explicit $3$-term arithmetic progression in `arithProgs (C ^ d) 3`. -/
theorem exists_pachTomon_onlyRainbowThreeAPSet_dense {C d : ℕ} (hC : 2 ≤ C)
    (hd : 36 * C ^ 6 ≤ d) :
    ∃ (A : Finset ℕ) (χ : ℕ → ℕ),
      IsAlphaBetaOnlyRainbowThreeAPSet (C ^ d) (pachTomonAlpha C) (pachTomonBeta C) A χ ∧
        ((C ^ d : ℕ) : ℝ) / 2 ≤ (A.card : ℝ) ∧
        ∃ Q ∈ arithProgs (C ^ d) 3, Q ⊆ A := by
  rcases exists_pachTomon_onlyRainbowThreeAPSet (d := d) hC with ⟨A, χ, hAB⟩
  set n := C ^ d
  have hA_34 : 3 * (n : ℝ) / 4 ≤ (A.card : ℝ) := by
    have hratio : -(d : ℝ) / (18 * (C : ℝ) ^ 6) ≤ -2 := by
      have hd_r : 36 * (C : ℝ) ^ 6 ≤ (d : ℝ) := by exact_mod_cast hd
      rw [div_le_iff₀ (by positivity)]; linarith
    have hexp_le : Real.exp (-(d : ℝ) / (18 * (C : ℝ) ^ 6)) ≤ 1 / 4 := by
      have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4le : (4 : ℝ) ≤ Real.exp 2 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have hinv : Real.exp (-2) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h4le
      exact le_trans (Real.exp_le_exp.mpr hratio) hinv
    have hcard := hAB.2.1
    rw [rpow_pachTomonAlpha_eq hC] at hcard
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  refine ⟨A, χ, hAB, by linarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
  have hn_ge : 36 ≤ n := by
    have hd36 : 36 ≤ d := by have : 1 ≤ C ^ 6 := one_le_pow₀ (by omega); omega
    calc 36 ≤ 2 ^ 36 := by norm_num
      _ ≤ C ^ 36 := Nat.pow_le_pow_left hC 36
      _ ≤ C ^ d := Nat.pow_le_pow_right (by omega) hd36
  by_contra hno; push Not at hno
  set m := n / 3
  have htriple_card : ∀ k ∈ range m, (A ∩ arithProg (3 * k + 1) 1 3).card ≤ 2 := fun k hk ↦ by
    have hkm : k < m := mem_range.mp hk
    have hQmem : arithProg (3 * k + 1) 1 3 ∈ arithProgs n 3 := by
      rw [mem_arithProgs]; exact ⟨by omega, 3 * k + 1, 1, by omega, by omega, by omega, rfl⟩
    have hlt : (A ∩ arithProg (3 * k + 1) 1 3).card < (arithProg (3 * k + 1) 1 3).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun hEq ↦
        hno _ hQmem (hEq ▸ inter_subset_left)⟩)
    have hcard3 : (arithProg (3 * k + 1) 1 3).card = 3 := card_arithProg (by omega)
    omega
  have hA_sub : A ⊆ ((range m).biUnion (fun k ↦ A ∩ arithProg (3 * k + 1) 1 3)) ∪
      Icc (3 * m + 1) n := fun x hx ↦ by
    have hxIcc := mem_Icc.mp (hAB.1.1 hx)
    rw [mem_union]
    by_cases hx3m : x ≤ 3 * m
    · left; rw [mem_biUnion]
      refine ⟨(x - 1) / 3, mem_range.mpr (by omega), mem_inter.mpr ⟨hx, ?_⟩⟩
      rw [mem_arithProg]; exact ⟨(x - 1) % 3, by omega, by omega⟩
    · right; exact mem_Icc.mpr ⟨by omega, hxIcc.2⟩
  have hA_ub : A.card ≤ 2 * m + 2 := by
    calc A.card
        ≤ _ := card_le_card hA_sub
      _ ≤ ((range m).biUnion (fun k ↦ A ∩ arithProg (3 * k + 1) 1 3)).card +
            (Icc (3 * m + 1) n).card := card_union_le _ _
      _ ≤ (∑ k ∈ range m, (A ∩ arithProg (3 * k + 1) 1 3).card) +
            (Icc (3 * m + 1) n).card := Nat.add_le_add_right card_biUnion_le _
      _ ≤ (∑ _k ∈ range m, 2) + 2 :=
          Nat.add_le_add (sum_le_sum htriple_card) (by rw [Nat.card_Icc]; omega)
      _ = 2 * m + 2 := by simp [mul_comm]
  have hA_ub_r : (A.card : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast hA_ub
  have hm_le : 3 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 3
  have hn_r : (36 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
  linarith

end Papers.arxiv_2209_04647
