module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v2,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/


public import Papers.arxiv_2212_12500.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Rational Intervals and Small-Argument Bounds (`arxiv-2212.12500`)

Computable rational interval arithmetic (`QVal`), dyadic-reduced `atanh` enclosures for
`Real.log`, `binEntropy₂`, and `deriv binEntropy₂`, upper tangent linearization (`qTanUpper`),
partition checking (`checkPartition`), and small-argument `[0, 1/100]^2` binary entropy lower
bounds (`binEntropy₂_indep_ge_86_100`).

## Main declarations

* `QVal`, `qLogBounds`, `qEntBounds`, `qDerivBounds`, `qTanUpper`, `checkPartition`: certified
  computable rational interval estimators and soundness theorems.
* `binEntropy₂_indep_ge_86_100`, `binEntropy₂_self_indep_ge_172_100`,
  `binEntropy₂_double_ge_172_100`: analytic small-argument entropy bounds on `[0, 1/100]`.

## Source correspondence

* `main.tex:590-605`: supporting interval arithmetic and
  small-argument estimates for certified verification.
-/

public section

namespace Papers.arxiv_2212_12500

section FastRationalIntervals

/-- Rational value represented by integer numerator `num` and positive natural denominator `den`.
-/
structure QVal where
  /-- Rational numerator. -/
  num : ℤ
  /-- Positive natural denominator. -/
  den : ℕ
  /-- Positivity proof for `den`. -/
  den_pos : 0 < den

/-- Real value `(a.num : ℝ) / (a.den : ℝ)` represented by `a : QVal`. -/
noncomputable def QVal.toReal (a : QVal) : ℝ := (a.num : ℝ) / (a.den : ℝ)
/-- Embed an integer `z` into `QVal`. -/
@[expose] def qInt (z : ℤ) : QVal := ⟨z, 1, Nat.one_pos⟩
/-- Construct `n / d` as a `QVal`, defaulting to `1` when `d = 0`. -/
@[expose] def qf (n : ℤ) (d : ℕ) : QVal := if h : 0 < d then ⟨n, d, h⟩ else qInt 1
/-- Rational constant `0`. -/
@[expose] def qZero : QVal := qInt 0
/-- Rational constant `1`. -/
@[expose] def qOne : QVal := qInt 1
/-- Rational constant `2`. -/
@[expose] def qTwo : QVal := qInt 2
/-- Rational constant `1 / 2`. -/
@[expose] def qHalf : QVal := qf 1 2
/-- Rational constant `1 / 4`. -/
@[expose] def qQuarter : QVal := qf 1 4
/-- Rational constant `1 / 100`. -/
@[expose] def qCent : QVal := qf 1 100
/-- Rational constant `alpha₀ = 0.0356069`. -/
@[expose] def qα : QVal := qf 356069 10000000
/-- Rational constant `c₀ = 0.3823455`. -/
@[expose] def qc₀ : QVal := qf 3823455 10000000
/-- Rational lower bound `0.69314718` for `Real.log 2`. -/
@[expose] def qLog2Lo : QVal := qf 34657359 50000000
/-- Rational upper bound `0.69314719` for `Real.log 2`. -/
@[expose] def qLog2Hi : QVal := qf 69314719 100000000
/-- Rational addition on `QVal`. -/
@[expose] def qAdd (a b : QVal) : QVal :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
/-- Rational subtraction on `QVal`. -/
@[expose] def qSub (a b : QVal) : QVal :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
/-- Rational multiplication on `QVal`. -/
@[expose] def qMul (a b : QVal) : QVal :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩
/-- Rational division on `QVal` when `0 < b.num` (returning `0` otherwise). -/
@[expose] def qDiv (a b : QVal) : QVal :=
  if h : 0 < b.num then
    ⟨a.num * b.den, a.den * b.num.natAbs, Nat.mul_pos a.den_pos (Int.natAbs_pos.2 h.ne')⟩
  else qZero
/-- Rational exponentiation `a ^ k` on `QVal`. -/
@[expose] def qPow (a : QVal) (k : ℕ) : QVal := ⟨a.num ^ k, a.den ^ k, pow_pos a.den_pos k⟩
/-- Rational negation `-a` on `QVal`. -/
@[expose] def qNeg (a : QVal) : QVal := ⟨-a.num, a.den, a.den_pos⟩
/-- Exact Boolean comparison `a ≤ b` on `QVal`. -/
@[expose] def qLe (a b : QVal) : Bool := decide (a.num * b.den ≤ b.num * a.den)
/-- Exact Boolean comparison `a < b` on `QVal`. -/
@[expose] def qLt (a b : QVal) : Bool := decide (a.num * b.den < b.num * a.den)
/-- Exact maximum `max a b` on `QVal`. -/
@[expose] def qMax (a b : QVal) : QVal := if qLe a b then b else a
/-- Exact minimum `min a b` on `QVal`. -/
@[expose] def qMin (a b : QVal) : QVal := if qLe a b then a else b
/-- Fixed dyadic rounding grid denominator `2^28`. -/
@[expose] def qD : ℕ := 268435456
/-- Downward rounding of `a : QVal` onto the grid `ℤ / qD`. -/
@[expose] def qFloor (a : QVal) : QVal := ⟨(a.num * qD) / (a.den : ℤ), qD, by decide⟩
/-- Upward rounding of `a : QVal` onto the grid `ℤ / qD`. -/
@[expose] def qCeil (a : QVal) : QVal :=
  ⟨(a.num * qD + ((a.den : ℤ) - 1)) / (a.den : ℤ), qD, by decide⟩

lemma alpha₀_eq : (alpha₀ : ℝ) = 356069 / 10000000 := by
  have h : alpha₀ = 356069 / 10000000 := rfl; rw [h]; norm_num
lemma c₀_eq : (c₀ : ℝ) = 3823455 / 10000000 := by
  have h : c₀ = 3823455 / 10000000 := rfl; rw [h]; norm_num

lemma QVal.den_ne (a : QVal) : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 a.den_pos.ne'
lemma qInt_toReal (z : ℤ) : (qInt z).toReal = (z : ℝ) := by simp [qInt, QVal.toReal]
lemma qf_toReal {n : ℤ} {d : ℕ} (hd : 0 < d) : (qf n d).toReal = (n : ℝ) / (d : ℝ) := by
  simp [qf, hd, QVal.toReal]
lemma qZero_real : qZero.toReal = 0 := by simp [qZero, qInt_toReal]
lemma qOne_real : qOne.toReal = 1 := by simp [qOne, qInt_toReal]
lemma qTwo_real : qTwo.toReal = 2 := by simp [qTwo, qInt_toReal]
lemma qHalf_real : qHalf.toReal = 1 / 2 := by norm_num [qHalf, qf_toReal]
lemma qQuarter_real : qQuarter.toReal = 1 / 4 := by norm_num [qQuarter, qf_toReal]
lemma qCent_real : qCent.toReal = 1 / 100 := by norm_num [qCent, qf_toReal]
lemma qα_real : qα.toReal = (alpha₀ : ℝ) := by rw [alpha₀_eq]; norm_num [qα, qf_toReal]
lemma qc₀_real : qc₀.toReal = (c₀ : ℝ) := by rw [c₀_eq]; norm_num [qc₀, qf_toReal]

lemma log_two_bounds :
    qLog2Lo.toReal ≤ Real.log 2 ∧ Real.log 2 ≤ qLog2Hi.toReal := by
  have hlo := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 9
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 9
  rw [show (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 by norm_num] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi
  norm_num [qLog2Lo, qLog2Hi, qf_toReal] at *; constructor <;> linarith

lemma qAdd_toReal (a b : QVal) : (qAdd a b).toReal = a.toReal + b.toReal := by
  dsimp [QVal.toReal, qAdd]; push_cast; field_simp [a.den_ne, b.den_ne]
lemma qSub_toReal (a b : QVal) : (qSub a b).toReal = a.toReal - b.toReal := by
  dsimp [QVal.toReal, qSub]; push_cast; field_simp [a.den_ne, b.den_ne]
lemma qMul_toReal (a b : QVal) : (qMul a b).toReal = a.toReal * b.toReal := by
  dsimp [QVal.toReal, qMul]; push_cast; ring
lemma qPow_toReal (a : QVal) (k : ℕ) : (qPow a k).toReal = a.toReal ^ k := by
  cases a; dsimp [QVal.toReal, qPow]; push_cast; rw [div_pow]
lemma qNeg_toReal (a : QVal) : (qNeg a).toReal = -a.toReal := by
  cases a; dsimp [QVal.toReal, qNeg]; push_cast; ring

lemma qDiv_toReal_of_pos {a b : QVal} (hb : 0 < b.toReal) :
    (qDiv a b).toReal = a.toReal / b.toReal := by
  have hb_num : 0 < b.num := by
    by_contra hc; push Not at hc
    have : b.toReal ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hc) (Nat.cast_nonneg _)
    linarith
  have hbn : (b.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb_num.ne'
  have hc : (b.num.natAbs : ℝ) = (b.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hb_num.le]
  dsimp [QVal.toReal, qDiv]; rw [dite_eq_left hb_num]; push_cast; rw [hc]
  field_simp [a.den_ne, b.den_ne, hbn]

lemma qLe_sound {a b : QVal} (h : qLe a b = true) : a.toReal ≤ b.toReal := by
  have h1 : (a.num : ℝ) * b.den ≤ (b.num : ℝ) * a.den := by exact_mod_cast of_decide_eq_true h
  rwa [QVal.toReal, QVal.toReal,
    div_le_div_iff₀ (Nat.cast_pos.2 a.den_pos) (Nat.cast_pos.2 b.den_pos)]

lemma qLt_sound {a b : QVal} (h : qLt a b = true) : a.toReal < b.toReal := by
  have h1 : (a.num : ℝ) * b.den < (b.num : ℝ) * a.den := by exact_mod_cast of_decide_eq_true h
  rwa [QVal.toReal, QVal.toReal,
    div_lt_div_iff₀ (Nat.cast_pos.2 a.den_pos) (Nat.cast_pos.2 b.den_pos)]

lemma qMax_toReal (a b : QVal) : (qMax a b).toReal = max a.toReal b.toReal := by
  dsimp [qMax]; split_ifs with h
  · exact (max_eq_right (qLe_sound h)).symm
  · have hlt : b.toReal < a.toReal := by
      rw [QVal.toReal, QVal.toReal,
        div_lt_div_iff₀ (Nat.cast_pos.2 b.den_pos) (Nat.cast_pos.2 a.den_pos)]
      exact_mod_cast Int.lt_of_not_ge fun hc ↦ h (decide_eq_true hc)
    exact (max_eq_left hlt.le).symm

lemma qMin_toReal (a b : QVal) : (qMin a b).toReal = min a.toReal b.toReal := by
  dsimp [qMin]; split_ifs with h
  · exact (min_eq_left (qLe_sound h)).symm
  · have hlt : b.toReal < a.toReal := by
      rw [QVal.toReal, QVal.toReal,
        div_lt_div_iff₀ (Nat.cast_pos.2 b.den_pos) (Nat.cast_pos.2 a.den_pos)]
      exact_mod_cast Int.lt_of_not_ge fun hc ↦ h (decide_eq_true hc)
    exact (min_eq_right hlt.le).symm

lemma qFloor_le (a : QVal) : (qFloor a).toReal ≤ a.toReal := by
  have hreal : (((a.num * qD) / (a.den : ℤ) : ℤ) : ℝ) * a.den ≤ (a.num : ℝ) * qD := by
    exact_mod_cast Int.ediv_mul_le (a.num * qD) (Int.natCast_pos.2 a.den_pos).ne'
  rw [QVal.toReal, QVal.toReal, qFloor,
    div_le_div_iff₀ (by norm_num [qD] : (0 : ℝ) < qD) (Nat.cast_pos.2 a.den_pos)]
  exact hreal

lemma le_qCeil (a : QVal) : a.toReal ≤ (qCeil a).toReal := by
  have hdp : (0 : ℤ) < (a.den : ℤ) := Int.natCast_pos.2 a.den_pos
  have hrem := Int.emod_lt_of_pos (a.num * qD + ((a.den : ℤ) - 1)) hdp
  have hdiv := Int.mul_ediv_add_emod (a.num * qD + ((a.den : ℤ) - 1)) (a.den : ℤ)
  rw [mul_comm (a.den : ℤ)] at hdiv
  have hreal : (a.num : ℝ) * qD ≤
      (((a.num * qD + ((a.den : ℤ) - 1)) / (a.den : ℤ) : ℤ) : ℝ) * a.den := by
    exact_mod_cast (by omega :
      a.num * qD ≤ ((a.num * qD + ((a.den : ℤ) - 1)) / (a.den : ℤ)) * a.den)
  rw [QVal.toReal, QVal.toReal, qCeil,
    div_le_div_iff₀ (Nat.cast_pos.2 a.den_pos) (by norm_num [qD] : (0 : ℝ) < qD)]
  exact hreal

/-- Dyadic shift `y * 2 ^ (-k)` evaluated exactly in `QVal`. -/
@[expose] def qPow2Shift (y : QVal) (k : ℤ) : QVal :=
  if 0 ≤ k then qDiv y ⟨2 ^ k.natAbs, 1, Nat.one_pos⟩
  else qMul y ⟨2 ^ (-k).natAbs, 1, Nat.one_pos⟩

lemma qPow2Shift_toReal (y : QVal) (k : ℤ) :
    (qPow2Shift y k).toReal = y.toReal * (2 : ℝ) ^ (-k) := by
  dsimp [qPow2Shift]; split_ifs with hk
  · have h2p : 0 < (⟨(2 ^ k.natAbs : ℤ), 1, Nat.one_pos⟩ : QVal).toReal := by
      dsimp [QVal.toReal]; positivity
    rw [qDiv_toReal_of_pos h2p, div_eq_mul_inv, zpow_neg]
    have h2k : (⟨(2 ^ k.natAbs : ℤ), 1, Nat.one_pos⟩ : QVal).toReal = (2 : ℝ) ^ k := by
      dsimp only [QVal.toReal]; push_cast; rw [div_one, ← zpow_natCast, Int.natAbs_of_nonneg hk]
    rw [h2k]
  · rw [qMul_toReal]
    have h2k : (⟨(2 ^ (-k).natAbs : ℤ), 1, Nat.one_pos⟩ : QVal).toReal = (2 : ℝ) ^ (-k) := by
      dsimp only [QVal.toReal]; push_cast
      rw [div_one, ← zpow_natCast, Int.natAbs_of_nonneg (by omega)]
    rw [h2k]

/-- Integer exponent `k` scaling `y` into `[1, 2)` via `qPow2Shift y k`. -/
@[expose] def qScalePow2 (y : QVal) : ℤ :=
  let k0 : ℤ := (Nat.log 2 y.num.natAbs : ℤ) - (Nat.log 2 y.den : ℤ)
  if qLt (qPow2Shift y k0) qOne then k0 - 1 else k0

/-- Rational `n`-term partial sum of `atanh x = ∑ x^(2i+1)/(2i+1)`. -/
@[expose] def qAtanhSum (x : QVal) : ℕ → QVal
  | 0 => qZero
  | n + 1 => qAdd (qAtanhSum x n) (qDiv (qPow x (2 * n + 1)) ⟨2 * n + 1, 1, Nat.one_pos⟩)

lemma qAtanhSum_toReal (x : QVal) (n : ℕ) :
    (qAtanhSum x n).toReal =
      ∑ i ∈ Finset.range n, x.toReal ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
  induction n with
  | zero => simp [qAtanhSum, qZero_real]
  | succ n ih =>
    have hpos : 0 < (⟨2 * n + 1, 1, Nat.one_pos⟩ : QVal).toReal := by
      dsimp [QVal.toReal]; positivity
    rw [qAtanhSum, qAdd_toReal, ih, Finset.sum_range_succ, qDiv_toReal_of_pos hpos, qPow_toReal]
    simp [QVal.toReal]

/-- Certified lower (`isLo = true`) or upper (`isLo = false`) bound for `k * Real.log 2`. -/
@[expose] def qLogScale (k : ℤ) (isLo : Bool) : QVal :=
  qMul (qInt k) (if (decide (0 ≤ k)) == isLo then qLog2Lo else qLog2Hi)

lemma qLogScale_sound (k : ℤ) :
    (qLogScale k true).toReal ≤ (k : ℝ) * Real.log 2 ∧
      (k : ℝ) * Real.log 2 ≤ (qLogScale k false).toReal := by
  obtain ⟨hl, hu⟩ := log_two_bounds
  by_cases hk : 0 ≤ k
  · have hkn : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg hk
    simp [qLogScale, qMul_toReal, qInt_toReal, hk,
      mul_le_mul_of_nonneg_left hl hkn, mul_le_mul_of_nonneg_left hu hkn]
  · have hkn : (k : ℝ) ≤ 0 := Int.cast_nonpos.2 (by omega)
    simp [qLogScale, qMul_toReal, qInt_toReal, hk,
      mul_le_mul_of_nonpos_left hu hkn, mul_le_mul_of_nonpos_left hl hkn]

/-- Dyadic-reduced rational enclosure `(lo, hi)` for `Real.log y.toReal` at `atanh` depth `n`. -/
@[expose] def qLogBounds (y : QVal) (n : ℕ) : Option (QVal × QVal) :=
  if 0 < n && 0 < y.num then
    let k := qScalePow2 y; let m := qPow2Shift y k
    if qLe qOne m && qLt m qTwo then
      let x := qDiv (qSub m qOne) (qAdd m qOne); let s := qAtanhSum x n
      let lo := qAdd (qLogScale k true) (qMul qTwo s)
      let hi := qAdd (qLogScale k false)
        (qMul qTwo (qAdd s (qDiv (qPow x (2 * n + 1)) (qSub qOne (qPow x 2)))))
      some (qFloor lo, qCeil hi)
    else none
  else none

lemma qLogBounds_sound {y lo hi : QVal} {n : ℕ} (h : qLogBounds y n = some (lo, hi)) :
    0 < n ∧ 0 < y.toReal ∧ lo.toReal ≤ Real.log y.toReal ∧ Real.log y.toReal ≤ hi.toReal := by
  dsimp [qLogBounds] at h; split_ifs at h with hyn hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hyn hm
  set k := qScalePow2 y; set m := qPow2Shift y k
  have hm1 : 1 ≤ m.toReal := by simpa [qOne_real] using qLe_sound hm.1
  have hm2 : m.toReal < 2 := by simpa [qTwo_real] using qLt_sound hm.2
  have hm_eq : m.toReal = y.toReal * (2 : ℝ) ^ (-k) := qPow2Shift_toReal y k
  have hy_pos : 0 < y.toReal := div_pos (Int.cast_pos.2 hyn.2) (Nat.cast_pos.2 y.den_pos)
  have hlog_eq : Real.log y.toReal = (k : ℝ) * Real.log 2 + Real.log m.toReal := by
    have hy_eq : y.toReal = (2 : ℝ) ^ k * m.toReal := by
      rw [hm_eq, ← mul_assoc, mul_comm ((2 : ℝ) ^ k) y.toReal, mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
    rw [hy_eq, Real.log_mul (zpow_ne_zero _ (by norm_num)) (by linarith), Real.log_zpow]
  set x := qDiv (qSub m qOne) (qAdd m qOne)
  have hx_eq : x.toReal = (m.toReal - 1) / (m.toReal + 1) := by
    rw [qDiv_toReal_of_pos (by rw [qAdd_toReal, qOne_real]; linarith),
      qSub_toReal, qAdd_toReal, qOne_real]
  have hx0 : 0 ≤ x.toReal := by rw [hx_eq]; exact div_nonneg (by linarith) (by linarith)
  have hx1 : x.toReal < 1 := by rw [hx_eq, div_lt_one (by linarith)]; linarith
  have h1x : (1 + x.toReal) / (1 - x.toReal) = m.toReal := by
    rw [hx_eq]; field_simp [show m.toReal + 1 ≠ 0 by linarith]; ring
  have hser_lo := Real.sum_range_le_log_div hx0 hx1 n
  have hser_hi := Real.log_div_le_sum_range_add hx0 hx1 n
  rw [h1x] at hser_lo hser_hi
  obtain ⟨hkl, hku⟩ := qLogScale_sound k
  obtain ⟨rfl, rfl⟩ := Option.some.inj h
  refine ⟨hyn.1, hy_pos, (qFloor_le _).trans ?_, le_trans ?_ (le_qCeil _)⟩
  · rw [qAdd_toReal, qMul_toReal, qAtanhSum_toReal, hlog_eq, qTwo_real]; linarith
  · have h1x2 : 0 < (qSub qOne (qPow x 2)).toReal := by
      rw [qSub_toReal, qPow_toReal, qOne_real]; nlinarith
    rw [qAdd_toReal, qMul_toReal, qAdd_toReal, qDiv_toReal_of_pos h1x2,
      qSub_toReal, qPow_toReal, qPow_toReal, qAtanhSum_toReal, hlog_eq, qTwo_real, qOne_real]
    linarith

/-- Certified rational enclosure `(lo, hi)` for `binEntropy₂ p.toReal` at `atanh` depth `n`. -/
@[expose] def qEntBounds (p : QVal) (n : ℕ) : Option (QVal × QVal) :=
  if 0 < n then
    if qLt qZero p && qLt p qOne then
      match qLogBounds p n, qLogBounds (qSub qOne p) n with
      | some (lp, up), some (lq, uq) =>
        let vlo := qNeg (qAdd (qMul p up) (qMul (qSub qOne p) uq))
        let vhi := qNeg (qAdd (qMul p lp) (qMul (qSub qOne p) lq))
        some (qFloor (qDiv (qMax qZero vlo) qLog2Hi), qCeil (qDiv vhi qLog2Lo))
      | _, _ => none
    else if (qLe qZero p && qLe p qZero) || (qLe qOne p && qLe p qOne) then
      some (qZero, qZero)
    else none
  else none

lemma qEntBounds_sound {p lo hi : QVal} {n : ℕ} (h : qEntBounds p n = some (lo, hi)) :
    0 ≤ lo.toReal ∧ lo.toReal ≤ binEntropy₂ p.toReal ∧ binEntropy₂ p.toReal ≤ hi.toReal := by
  dsimp [qEntBounds] at h; split_ifs at h with hn hp h01
  · simp only [Bool.and_eq_true] at hp
    match h1 : qLogBounds p n, h2 : qLogBounds (qSub qOne p) n with
    | some (lp, up), some (lq, uq) =>
      rw [h1, h2] at h
      obtain ⟨_, hp_pos, _, hup_ge⟩ := qLogBounds_sound h1
      obtain ⟨_, _, hlq_le, huq_ge⟩ := qLogBounds_sound h2
      have hp1r : p.toReal < 1 := by simpa [qOne_real] using qLt_sound hp.2
      rw [qSub_toReal, qOne_real] at hlq_le huq_ge
      have hbin_eq : Real.binEntropy p.toReal =
          -(p.toReal * Real.log p.toReal + (1 - p.toReal) * Real.log (1 - p.toReal)) := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; dsimp only
        ring
      have hbin_nn := Real.binEntropy_nonneg hp_pos.le hp1r.le
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      obtain ⟨hl2_le, hu2_ge⟩ := log_two_bounds
      have hl2_pos : 0 < qLog2Lo.toReal := by norm_num [qLog2Lo, qf_toReal]
      have hl2hi_pos : 0 < qLog2Hi.toReal := hlog2_pos.trans_le hu2_ge
      set vlo := qNeg (qAdd (qMul p up) (qMul (qSub qOne p) uq))
      set vhi := qNeg (qAdd (qMul p lp) (qMul (qSub qOne p) lq))
      have hvlo_le : vlo.toReal ≤ Real.binEntropy p.toReal := by
        dsimp [vlo]; rw [qNeg_toReal, qAdd_toReal, qMul_toReal, qMul_toReal, qSub_toReal,
          qOne_real, hbin_eq]; nlinarith
      have hvhi_ge : Real.binEntropy p.toReal ≤ vhi.toReal := by
        dsimp [vhi]; rw [qNeg_toReal, qAdd_toReal, qMul_toReal, qMul_toReal, qSub_toReal,
          qOne_real, hbin_eq]; nlinarith
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      have hmax0 : (0 : ℝ) ≤ max qZero.toReal vlo.toReal := by simp [qZero_real]
      have hfloor_nn : 0 ≤ (qFloor (qDiv (qMax qZero vlo) qLog2Hi)).toReal := by
        set dv := qDiv (qMax qZero vlo) qLog2Hi
        have hdv_nn : 0 ≤ dv.toReal := by
          rw [qDiv_toReal_of_pos hl2hi_pos, qMax_toReal]; exact div_nonneg hmax0 hl2hi_pos.le
        have hnum_nn : 0 ≤ dv.num := by
          by_contra hc; push Not at hc
          have hd_neg : dv.toReal < 0 :=
            div_neg_of_neg_of_pos (Int.cast_lt_zero.2 hc) (Nat.cast_pos.2 dv.den_pos)
          linarith
        dsimp [QVal.toReal, qFloor]
        exact div_nonneg (Int.cast_nonneg (Int.ediv_nonneg
          (mul_nonneg hnum_nn (by positivity)) (by omega))) (by norm_num [qD])
      refine ⟨hfloor_nn, (qFloor_le _).trans ?_, le_trans ?_ (le_qCeil _)⟩
      · rw [qDiv_toReal_of_pos hl2hi_pos, qMax_toReal, binEntropy₂_def]
        exact (div_le_div_of_nonneg_left hmax0 hlog2_pos hu2_ge).trans
          (div_le_div_of_nonneg_right (by rw [qZero_real]; exact max_le hbin_nn hvlo_le)
            hlog2_pos.le)
      · rw [qDiv_toReal_of_pos hl2_pos, binEntropy₂_def]
        exact (div_le_div_of_nonneg_left hbin_nn hl2_pos hl2_le).trans
          (div_le_div_of_nonneg_right hvhi_ge hl2_pos.le)
    | some _, none => rw [h1, h2] at h; simp at h
    | none, _ => rw [h1] at h; simp at h
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at h01
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    have hp_eq : p.toReal = 0 ∨ p.toReal = 1 := by
      rcases h01 with ⟨h0a, h0b⟩ | ⟨h1a, h1b⟩
      · left; exact le_antisymm (by simpa [qZero_real] using qLe_sound h0b)
          (by simpa [qZero_real] using qLe_sound h0a)
      · right; exact le_antisymm (by simpa [qOne_real] using qLe_sound h1b)
          (by simpa [qOne_real] using qLe_sound h1a)
    refine ⟨by simp [qZero_real], ?_, ?_⟩ <;>
      · rcases hp_eq with hpeq | hpeq <;> simp [hpeq, qZero_real]

/-- Certified rational lower bound for `binEntropy₂ p.toReal` at `atanh` depth `n`. -/
@[expose] def qEntLo (p : QVal) (n : ℕ) : Option QVal := (qEntBounds p n).map Prod.fst
/-- Certified rational upper bound for `binEntropy₂ p.toReal` at `atanh` depth `n`. -/
@[expose] def qEntHi (p : QVal) (n : ℕ) : Option QVal := (qEntBounds p n).map Prod.snd

lemma qEntLo_sound {p lo : QVal} {n : ℕ} (h : qEntLo p n = some lo) :
    0 ≤ lo.toReal ∧ lo.toReal ≤ binEntropy₂ p.toReal := by
  dsimp [qEntLo] at h; match he : qEntBounds p n with
  | some (l, _) =>
    rw [he] at h; obtain rfl := Option.some.inj h
    exact ⟨(qEntBounds_sound he).1, (qEntBounds_sound he).2.1⟩
  | none => rw [he] at h; simp at h

lemma qEntHi_sound {p hi : QVal} {n : ℕ} (h : qEntHi p n = some hi) :
    binEntropy₂ p.toReal ≤ hi.toReal := by
  dsimp [qEntHi] at h; match he : qEntBounds p n with
  | some (_, u) => rw [he] at h; obtain rfl := Option.some.inj h; exact (qEntBounds_sound he).2.2
  | none => rw [he] at h; simp at h

/-- Certified rational lower bound for `binEntropy₂` across the interval `[a, b]`. -/
@[expose] def qEntIvLo (a b : QVal) (n : ℕ) : Option QVal :=
  if qLe a b then
    if qLe b qHalf then qEntLo a n else if qLe qHalf a then qEntLo b n
    else match qEntLo a n, qEntLo b n with
      | some la, some lb => some (qMin la lb) | _, _ => none
  else none

/-- Certified rational upper bound for `binEntropy₂` across the interval `[a, b]`. -/
@[expose] def qEntIvHi (a b : QVal) (n : ℕ) : Option QVal :=
  if qLe a b then
    if qLe b qHalf then qEntHi b n else if qLe qHalf a then qEntHi a n else some qOne
  else none

lemma qEntIvLo_sound {a b lo : QVal} {n : ℕ} {x : ℝ}
    (h : qEntIvLo a b n = some lo) (h0a : 0 ≤ a.toReal) (hb1 : b.toReal ≤ 1)
    (hax : a.toReal ≤ x) (hxb : x ≤ b.toReal) : 0 ≤ lo.toReal ∧ lo.toReal ≤ binEntropy₂ x := by
  dsimp [qEntIvLo] at h; split_ifs at h with hab hb2 ha2
  · have hbr : b.toReal ≤ 2⁻¹ := by simpa [qHalf_real, one_div] using qLe_sound hb2
    exact ⟨(qEntLo_sound h).1, (qEntLo_sound h).2.trans (binEntropy₂_monoOn
      ⟨h0a, (hax.trans hxb).trans hbr⟩ ⟨h0a.trans hax, hxb.trans hbr⟩ hax)⟩
  · have har : (2⁻¹ : ℝ) ≤ a.toReal := by simpa [qHalf_real, one_div] using qLe_sound ha2
    exact ⟨(qEntLo_sound h).1, (qEntLo_sound h).2.trans (binEntropy₂_antiOn
      ⟨har.trans hax, hxb.trans hb1⟩ ⟨har.trans (hax.trans hxb), hb1⟩ hxb)⟩
  · match he1 : qEntLo a n, he2 : qEntLo b n with
    | some la, some lb =>
      rw [he1, he2] at h; obtain rfl := Option.some.inj h; rw [qMin_toReal]
      refine ⟨le_min (qEntLo_sound he1).1 (qEntLo_sound he2).1, ?_⟩
      rcases le_total x (2⁻¹ : ℝ) with hx2 | hx2
      · exact (min_le_left _ _).trans ((qEntLo_sound he1).2.trans (binEntropy₂_monoOn
          ⟨h0a, hax.trans hx2⟩ ⟨h0a.trans hax, hx2⟩ hax))
      · exact (min_le_right _ _).trans ((qEntLo_sound he2).2.trans (binEntropy₂_antiOn
          ⟨hx2, hxb.trans hb1⟩ ⟨hx2.trans hxb, hb1⟩ hxb))
    | some _, none => rw [he1, he2] at h; simp at h
    | none, _ => rw [he1] at h; simp at h

lemma qEntIvHi_sound {a b hi : QVal} {n : ℕ} {x : ℝ}
    (h : qEntIvHi a b n = some hi) (h0a : 0 ≤ a.toReal) (hb1 : b.toReal ≤ 1)
    (hax : a.toReal ≤ x) (hxb : x ≤ b.toReal) : binEntropy₂ x ≤ hi.toReal := by
  dsimp [qEntIvHi] at h; split_ifs at h with hab hb2 ha2
  · have hbr : b.toReal ≤ 2⁻¹ := by simpa [qHalf_real, one_div] using qLe_sound hb2
    exact (binEntropy₂_monoOn ⟨h0a.trans hax, hxb.trans hbr⟩
      ⟨h0a.trans (hax.trans hxb), hbr⟩ hxb).trans (qEntHi_sound h)
  · have har : (2⁻¹ : ℝ) ≤ a.toReal := by simpa [qHalf_real, one_div] using qLe_sound ha2
    exact (binEntropy₂_antiOn ⟨har, (hax.trans hxb).trans hb1⟩
      ⟨har.trans hax, hxb.trans hb1⟩ hax).trans (qEntHi_sound h)
  · obtain rfl := Option.some.inj h; simpa [qOne_real] using binEntropy₂_le_one x

/-- Certified rational enclosure `(lo, hi)` for `deriv binEntropy₂ p.toReal`. -/
@[expose] def qDerivBounds (p : QVal) (n : ℕ) : Option (QVal × QVal) :=
  match qLogBounds p n, qLogBounds (qSub qOne p) n with
  | some (lp, up), some (lq, uq) =>
    let nlo := qSub lq up; let nhi := qSub uq lp
    let dlo := if 0 ≤ nlo.num then qDiv nlo qLog2Hi else qDiv nlo qLog2Lo
    let dhi := if 0 ≤ nhi.num then qDiv nhi qLog2Lo else qDiv nhi qLog2Hi
    some (qFloor dlo, qCeil dhi)
  | _, _ => none

lemma qDerivBounds_sound {p lo hi : QVal} {n : ℕ} (h : qDerivBounds p n = some (lo, hi)) :
    0 < p.toReal ∧ p.toReal < 1 ∧
      lo.toReal ≤ (Real.log (1 - p.toReal) - Real.log p.toReal) / Real.log 2 ∧
      (Real.log (1 - p.toReal) - Real.log p.toReal) / Real.log 2 ≤ hi.toReal := by
  dsimp [qDerivBounds] at h
  match h1 : qLogBounds p n, h2 : qLogBounds (qSub qOne p) n with
  | some (lp, up), some (lq, uq) =>
    rw [h1, h2] at h; dsimp only at h
    obtain ⟨_, hp_pos, _, _⟩ := qLogBounds_sound h1
    obtain ⟨_, hq_pos, _, _⟩ := qLogBounds_sound h2
    rw [qSub_toReal, qOne_real] at hq_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨hl2_le, hu2_ge⟩ := log_two_bounds
    have hl2lo : 0 < qLog2Lo.toReal := by norm_num [qLog2Lo, qf_toReal]
    have hl2hi : 0 < qLog2Hi.toReal := hlog2.trans_le hu2_ge
    set nlo := qSub lq up; set nhi := qSub uq lp
    have hnlo : nlo.toReal ≤ Real.log (1 - p.toReal) - Real.log p.toReal := by
      rw [qSub_toReal]; linarith [(qLogBounds_sound h1).2.2.2,
        show lq.toReal ≤ Real.log (1 - p.toReal) by
          simpa [qSub_toReal, qOne_real] using (qLogBounds_sound h2).2.2.1]
    have hnhi : Real.log (1 - p.toReal) - Real.log p.toReal ≤ nhi.toReal := by
      rw [qSub_toReal]; linarith [(qLogBounds_sound h1).2.2.1,
        show Real.log (1 - p.toReal) ≤ uq.toReal by
          simpa [qSub_toReal, qOne_real] using (qLogBounds_sound h2).2.2.2]
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    refine ⟨hp_pos, by linarith, (qFloor_le _).trans ?_, le_trans ?_ (le_qCeil _)⟩
    · split_ifs with hnn
      · rw [qDiv_toReal_of_pos hl2hi]
        exact (div_le_div_of_nonneg_left (div_nonneg (Int.cast_nonneg hnn)
          (Nat.cast_pos.2 nlo.den_pos).le) hlog2 hu2_ge).trans
          (div_le_div_of_nonneg_right hnlo hlog2.le)
      · rw [qDiv_toReal_of_pos hl2lo]
        have hnlo_neg : nlo.toReal ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (Int.cast_nonpos.2 (by omega)) (Nat.cast_pos.2 nlo.den_pos).le
        rw [div_eq_mul_inv nlo.toReal]
        exact (mul_le_mul_of_nonpos_left (inv_anti₀ hl2lo hl2_le) hnlo_neg).trans
          (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right hnlo hlog2.le)
    · split_ifs with hnn
      · rw [qDiv_toReal_of_pos hl2lo]
        exact (div_le_div_of_nonneg_right hnhi hlog2.le).trans
          (div_le_div_of_nonneg_left (div_nonneg (Int.cast_nonneg hnn)
            (Nat.cast_pos.2 nhi.den_pos).le) hl2lo hl2_le)
      · rw [qDiv_toReal_of_pos hl2hi]
        have hnhi_neg : nhi.toReal ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (Int.cast_nonpos.2 (by omega)) (Nat.cast_pos.2 nhi.den_pos).le
        exact (div_le_div_of_nonneg_right hnhi hlog2.le).trans
          (by rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonpos_left (inv_anti₀ hlog2 hu2_ge) hnhi_neg)
  | some _, none => rw [h1, h2] at h; simp at h
  | none, _ => rw [h1] at h; simp at h

private lemma concave_le_tangent {f : ℝ → ℝ} {s : Set ℝ} (hc : ConcaveOn ℝ s f)
    {c x : ℝ} (hcs : c ∈ s) (hxs : x ∈ s) {d : ℝ} (hd : HasDerivAt f d c) :
    f x ≤ f c + d * (x - c) := by
  rcases lt_trichotomy c x with hcx | rfl | hxc
  · have hs := hc.slope_le_deriv hcs hxs hcx hd.differentiableAt
    rw [slope_def_field, hd.deriv] at hs
    have hmul := mul_le_mul_of_nonneg_right hs (sub_pos.2 hcx).le
    rw [div_mul_cancel₀ _ (sub_pos.2 hcx).ne'] at hmul; linarith
  · simp
  · have hs := hc.deriv_le_slope hxs hcs hxc hd.differentiableAt
    rw [slope_def_field, hd.deriv] at hs
    have hmul := mul_le_mul_of_nonneg_right hs (sub_pos.2 hxc).le
    rw [div_mul_cancel₀ _ (sub_pos.2 hxc).ne'] at hmul; linarith

/-- Certified midpoint-tangent upper-bound endpoints `(u0, u1)` for `binEntropy₂` on `[a, b]`. -/
@[expose] def qTanUpper (a b : QVal) (n : ℕ) : Option (QVal × QVal) :=
  let m := qDiv (qAdd a b) qTwo; let half := qDiv (qSub b a) qTwo
  match qEntHi m n, qDerivBounds m n with
  | some hm, some (dlo, dhi) =>
    some (qCeil (qSub hm (qMul dlo half)), qCeil (qAdd hm (qMul dhi half)))
  | _, _ => none

lemma qTanUpper_sound {a b u0 u1 : QVal} {n : ℕ}
    (h : qTanUpper a b n = some (u0, u1)) (h0a : 0 ≤ a.toReal) (hab : a.toReal < b.toReal)
    (hb1 : b.toReal ≤ 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binEntropy₂ ((1 - t) * a.toReal + t * b.toReal) ≤ (1 - t) * u0.toReal + t * u1.toReal := by
  dsimp [qTanUpper] at h
  set m := qDiv (qAdd a b) qTwo; set half := qDiv (qSub b a) qTwo
  match he : qEntHi m n, hd : qDerivBounds m n with
  | some hm, some (dlo, dhi) =>
    rw [he, hd] at h; obtain ⟨rfl, rfl⟩ := Option.some.inj h
    have hhm := qEntHi_sound he; obtain ⟨hm0, hm1, hdlo, hdhi⟩ := qDerivBounds_sound hd
    have hm_r : m.toReal = (a.toReal + b.toReal) / 2 := by
      rw [qDiv_toReal_of_pos (by rw [qTwo_real]; norm_num), qAdd_toReal, qTwo_real]
    have hh_r : half.toReal = (b.toReal - a.toReal) / 2 := by
      rw [qDiv_toReal_of_pos (by rw [qTwo_real]; norm_num), qSub_toReal, qTwo_real]
    have hx0 : 0 ≤ (1 - t) * a.toReal + t * b.toReal :=
      add_nonneg (mul_nonneg (sub_nonneg.2 ht1) h0a) (mul_nonneg ht0 (h0a.trans hab.le))
    have htang := concave_le_tangent concave_binEntropy₂ ⟨hm0.le, hm1.le⟩
      ⟨hx0, by nlinarith⟩ (hasDerivAt_binEntropy₂ hm0.ne' hm1.ne)
    rw [show (1 - t) * a.toReal + t * b.toReal - m.toReal = (2 * t - 1) * half.toReal by
      rw [hm_r, hh_r]; ring] at htang
    have hh_nn : 0 ≤ half.toReal := by rw [hh_r]; linarith
    set d := (Real.log (1 - m.toReal) - Real.log m.toReal) / Real.log 2
    have hnn : 0 ≤ (1 - t) * (d - dlo.toReal) + t * (dhi.toReal - d) :=
      add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (by linarith)) (mul_nonneg ht0 (by linarith))
    have hd_bnd : d * ((2 * t - 1) * half.toReal) ≤
        ((1 - t) * (-dlo.toReal) + t * dhi.toReal) * half.toReal := by nlinarith
    have hu0 := le_qCeil (qSub hm (qMul dlo half))
    have hu1 := le_qCeil (qAdd hm (qMul dhi half))
    rw [qSub_toReal, qMul_toReal] at hu0; rw [qAdd_toReal, qMul_toReal] at hu1
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hu0 (sub_nonneg.2 ht1))
      (mul_le_mul_of_nonneg_left hu1 ht0)
    have hlin : (1 - t) * (hm.toReal - dlo.toReal * half.toReal) +
        t * (hm.toReal + dhi.toReal * half.toReal) =
        hm.toReal + ((1 - t) * (-dlo.toReal) + t * dhi.toReal) * half.toReal := by ring
    linarith [htang, hcomb, hlin]
  | some _, none => rw [he, hd] at h; simp at h
  | none, _ => rw [he] at h; simp at h

/-- Boolean checker verifying `P a b = true` on every adjacent pair of a rational partition. -/
@[expose] def checkPartition (P : QVal → QVal → Bool) : List QVal → Bool
  | a :: b :: rest => P a b && checkPartition P (b :: rest)
  | _ => true

lemma checkPartition_sound {P : QVal → QVal → Bool} :
    ∀ (rest : List QVal) (a m : QVal) {x : ℝ},
    checkPartition P (a :: m :: rest) = true → a.toReal ≤ x →
    (∀ last ∈ (a :: m :: rest).getLast?, x ≤ last.toReal) →
    ∃ lo hi : QVal, P lo hi = true ∧ lo.toReal ≤ x ∧ x ≤ hi.toReal := by
  intro rest; induction rest with
  | nil =>
    intro a m x hc hax hxb; dsimp [checkPartition] at hc; rw [Bool.and_true] at hc
    exact ⟨a, m, hc, hax, hxb m rfl⟩
  | cons c rest ih =>
    intro a m x hc hax hxb; dsimp [checkPartition] at hc; rw [Bool.and_eq_true] at hc
    rcases le_total x m.toReal with hxm | hmx
    · exact ⟨a, m, hc.1, hax, hxm⟩
    · exact ih m c hc.2 hmx fun last hlast ↦ hxb last (by simpa using hlast)

end FastRationalIntervals

section SmallArgumentEntropy

private lemma log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  have h := log_two_bounds.2; norm_num [qLog2Hi, qf_toReal] at h; linarith

private lemma four_six_le_log_hundred : (46 / 10 : ℝ) ≤ Real.log 100 := by
  have hdec : (match qLogBounds (qInt 100) 4 with
      | some (lo, _) => qLe (qf 46 10) lo | none => false) = true := by decide
  match h1 : qLogBounds (qInt 100) 4 with
  | some (lo, _) =>
    rw [h1] at hdec; have hlo := (qLogBounds_sound h1).2.2.1; have hqr := qLe_sound hdec
    norm_num [qInt_toReal, qf_toReal] at hlo hqr; linarith
  | none => rw [h1] at hdec; simp at hdec

private lemma binEntropy_x_div_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x + y) * Real.binEntropy (x / (x + y)) =
      -(x * Real.log x + y * Real.log y - (x + y) * Real.log (x + y)) := by
  have hxy : 0 < x + y := add_pos hx hy
  have h1 : 1 - x / (x + y) = y / (x + y) := by field_simp [hxy.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; dsimp only
  rw [h1, Real.log_div hx.ne' hxy.ne', Real.log_div hy.ne' hxy.ne']; field_simp [hxy.ne']; ring

private lemma neg_one_sub_mul_log_one_sub_le {t : ℝ} (ht1 : t < 1) :
    -(1 - t) * Real.log (1 - t) ≤ t := by
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have h := Real.one_sub_inv_le_log_of_pos h1t
  have hle : -Real.log (1 - t) ≤ t / (1 - t) := by
    have : -(1 - (1 - t)⁻¹) = t / (1 - t) := by field_simp [h1t.ne']; ring
    linarith
  have hprod := mul_le_mul_of_nonneg_left hle h1t.le
  rw [show (1 - t) * (-Real.log (1 - t)) = -(1 - t) * Real.log (1 - t) by ring,
    mul_div_cancel₀ t h1t.ne'] at hprod
  exact hprod

lemma binEntropy₂_indep_ge_86_100 {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 100) :
    (86 / 100 : ℝ) * (binEntropy₂ x + binEntropy₂ y) ≤ binEntropy₂ (x + y - x * y) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [zero_add, zero_mul, sub_zero, binEntropy₂_zero]
    linarith [binEntropy₂_nonneg (hx0.trans hxy) (by linarith)]
  have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hxy_pos : 0 < x + y := add_pos hx_pos hy_pos
  have hz_pos : 0 < x + y - x * y := by nlinarith
  have hlog_xy_ge : (46 / 10 : ℝ) - Real.log 2 ≤ -Real.log (x + y) := by
    have h1 := Real.log_le_log hxy_pos (by linarith : x + y ≤ 1 / 50)
    rw [show (1 / 50 : ℝ) = 2 / 100 by norm_num, Real.log_div (by norm_num) (by norm_num)] at h1
    linarith [four_six_le_log_hundred]
  have hsplit := mul_le_mul_of_nonneg_left (Real.binEntropy_le_log_two (p := x / (x + y)))
    hxy_pos.le
  rw [binEntropy_x_div_add hx_pos hy_pos] at hsplit
  have hlog1 := neg_one_sub_mul_log_one_sub_le (t := x) (by linarith)
  have hlog2 := neg_one_sub_mul_log_one_sub_le (t := y) (by linarith)
  have hsum_ent : Real.binEntropy x + Real.binEntropy y =
      -(x * Real.log x + y * Real.log y) +
        (-(1 - x) * Real.log (1 - x) + -(1 - y) * Real.log (1 - y)) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring
  have hsum_ub : Real.binEntropy x + Real.binEntropy y ≤
      (x + y) * (-Real.log (x + y) + Real.log 2 + 1) := by nlinarith
  set z := x + y - x * y
  have h1z_pos : 0 < 1 - z := by dsimp [z]; nlinarith
  have h1z_ent : (1 - z) * z ≤ -(1 - z) * Real.log (1 - z) := by
    rw [show -(1 - z) * Real.log (1 - z) = (1 - z) * (-Real.log (1 - z)) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos h1z_pos]) h1z_pos.le
  have hz_ent : -z * Real.log z + (1 - z) * z ≤ Real.binEntropy z := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; linarith
  have hneg_log_z : -z * Real.log (x + y) ≤ -z * Real.log z := by
    have := hz_pos.le; nlinarith [Real.log_le_log hz_pos (by dsimp [z]; nlinarith : z ≤ x + y)]
  have hcoeff : z ≥ (199 / 200 : ℝ) * (x + y) := by dsimp [z]; nlinarith
  have h1z_lb : (1 - z) * z ≥ (975 / 1000 : ℝ) * (x + y) := by dsimp [z]; nlinarith
  have hmain1 := mul_le_mul_of_nonneg_right hcoeff
    (by linarith [log_two_le_seven_tenths] : 0 ≤ -Real.log (x + y))
  have h86 : (86 / 100 : ℝ) * (-Real.log (x + y) + Real.log 2 + 1) ≤
      (199 / 200 : ℝ) * (-Real.log (x + y)) + (975 / 1000 : ℝ) := by
    linarith [log_two_le_seven_tenths]
  have hmul_86 : (86 / 100 : ℝ) * ((x + y) * (-Real.log (x + y) + Real.log 2 + 1)) ≤
      (199 / 200 : ℝ) * (x + y) * (-Real.log (x + y)) + (975 / 1000 : ℝ) * (x + y) := by nlinarith
  have hnat : (86 / 100 : ℝ) * (Real.binEntropy x + Real.binEntropy y) ≤ Real.binEntropy z := by
    nlinarith
  rw [binEntropy₂_def, binEntropy₂_def, binEntropy₂_def]
  calc (86 / 100 : ℝ) * (Real.binEntropy x / Real.log 2 + Real.binEntropy y / Real.log 2)
      = (86 / 100 : ℝ) * (Real.binEntropy x + Real.binEntropy y) / Real.log 2 := by ring
    _ ≤ Real.binEntropy z / Real.log 2 :=
        div_le_div_of_nonneg_right hnat (Real.log_pos one_lt_two).le

lemma binEntropy₂_self_indep_ge_172_100 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
    (172 / 100 : ℝ) * binEntropy₂ x ≤ binEntropy₂ (2 * x - x ^ 2) := by
  have h := binEntropy₂_indep_ge_86_100 hx0 le_rfl hx1
  rw [show x + x - x * x = 2 * x - x ^ 2 by ring] at h; linarith

lemma binEntropy₂_double_ge_172_100 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
    (172 / 100 : ℝ) * binEntropy₂ x ≤ binEntropy₂ (2 * x) :=
  (binEntropy₂_self_indep_ge_172_100 hx0 hx1).trans (binEntropy₂_monoOn
    (⟨by nlinarith, by nlinarith⟩ : 2 * x - x ^ 2 ∈ Set.Icc (0 : ℝ) 2⁻¹)
    (⟨by linarith, by linarith⟩ : 2 * x ∈ Set.Icc (0 : ℝ) 2⁻¹) (by nlinarith))

end SmallArgumentEntropy

end Papers.arxiv_2212_12500
