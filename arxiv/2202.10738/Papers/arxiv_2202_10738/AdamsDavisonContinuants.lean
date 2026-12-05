module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10738.Convergence
public import PaperLib.Algebra.ContinuedFractions.Evaluation

import PaperLib.Dynamics.Circle.ConvergentError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Adams–Davison Continued Fraction Continuants and Sign Normalization

Defines the regular continued fraction parameters of `α⁻¹`, the Adams–Davison partial
denominators `b_{n+1} = (b^{q_n} - b^{q_{n-1}}) / (b^{q_n} - 1)` in exact integer polynomial form,
the cumulative sign-normalization sequence transforming negative partial denominators into an SRCF
with `a_n ∈ {-1, 1}` and `b_n ≥ 1`, and the algebraic continuant identities for the unnormalized
and sign-normalized continuants.

## Main declarations

- `Papers.arxiv_2202_10738.adHead`, `Papers.arxiv_2202_10738.adDigit`,
  `Papers.arxiv_2202_10738.adNum`, `Papers.arxiv_2202_10738.adFracNum`,
  `Papers.arxiv_2202_10738.adDen`, `Papers.arxiv_2202_10738.adPredDen`: regular continued
  fraction head, partial quotients, and continuant sequences of `α⁻¹`.
- `Papers.arxiv_2202_10738.adCoeff`, `Papers.arxiv_2202_10738.adCoeff_mul_sub_one`,
  `Papers.arxiv_2202_10738.two_le_natAbs_adCoeff_succ`,
  `Papers.arxiv_2202_10738.four_le_natAbs_adCoeff_ge_three`: Adams–Davison integer coefficients
  and lower bounds.
- `Papers.arxiv_2202_10738.adSignSeq`, `Papers.arxiv_2202_10738.adSignA`,
  `Papers.arxiv_2202_10738.adNatB`: sign normalization into SRCF sequences.
- `Papers.arxiv_2202_10738.signedDen`, `Papers.arxiv_2202_10738.signedNum`,
  `Papers.arxiv_2202_10738.signedDen_mul_sub_one`,
  `Papers.arxiv_2202_10738.signedNum_succ_mul_signedDen_sub`,
  `Papers.arxiv_2202_10738.srcfDen_adSignA_adNatB`,
  `Papers.arxiv_2202_10738.srcfNum_zero_adSignA_adNatB`,
  `Papers.arxiv_2202_10738.srcfGCF_adamsDavison_convs`: continuant identities and convergent
  reduction for the sign-normalized Adams–Davison continued fraction.

## Source correspondence

- `main.tex`, Section 7 Example 3 (`main.tex:1746-1774`).

## Formalization Notes

None in the definitions of `c_n`, `p_n`, `q_n`, or `b_n`.
-/

public section

namespace Papers.arxiv_2202_10738

open Finset

/-! ### Canonical RCF parameters of `α⁻¹` and Adams–Davison coefficients -/

/-- The integer head `c₀ = ⌊α⁻¹⌋` of the regular continued fraction of `α⁻¹`. -/
noncomputable def adHead (α : ℝ) : ℤ := ⌊α⁻¹⌋

/-- Definitional formula for `adHead`. -/
theorem adHead_def (α : ℝ) : adHead α = ⌊α⁻¹⌋ := by rfl

/-- When `0 ≤ α`, the integer head `adHead α` is nonnegative. -/
theorem adHead_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ adHead α :=
  Int.floor_nonneg.mpr (inv_nonneg.mpr hα)

/-- For positive `α : ℝ`, `adHead α = 0` if and only if `1 < α`. -/
theorem adHead_eq_zero_iff {α : ℝ} (hα : 0 < α) : adHead α = 0 ↔ 1 < α := by
  rw [adHead_def, Int.floor_eq_zero_iff, Set.mem_Ico]
  exact ⟨fun ⟨_, h⟩ ↦ (inv_lt_one_iff₀.mp h).resolve_left hα.not_ge,
    fun h1 ↦ ⟨(inv_pos.mpr hα).le, inv_lt_one_of_one_lt₀ h1⟩⟩

/-- The `1`-indexed regular continued fraction partial quotients of `Int.fract α⁻¹`. -/
noncomputable def adDigit (α : ℝ) : ℕ → ℕ := GenContFract.cfDigit (Int.fract α⁻¹)

/-- Definitional formula for `adDigit`. -/
theorem adDigit_def (α : ℝ) : adDigit α = GenContFract.cfDigit (Int.fract α⁻¹) := by rfl

/-- Zero-th partial quotient `adDigit α 0 = 0`. -/
@[simp, grind =]
theorem adDigit_zero (α : ℝ) : adDigit α 0 = 0 := by rw [adDigit_def, GenContFract.cfDigit_zero]

/-- When `α` is irrational, every positive-index partial quotient `adDigit α (n + 1)` is `≥ 1`. -/
theorem one_le_adDigit_succ {α : ℝ} (hα : Irrational α) (n : ℕ) : 1 ≤ adDigit α (n + 1) :=
  (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩).mp
    (hα.inv.sub_intCast ⌊α⁻¹⌋) (n + 1) (Nat.succ_pos n)

/-- When `α` is irrational, `1 ≤ adDigit α n` for every `n ≥ 1`. -/
theorem one_le_adDigit_of_pos {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ adDigit α n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact one_le_adDigit_succ hα k

/-- For irrational `α : ℝ`, `adDigit α (k + 1)` coincides with `(α⁻¹).partialQuotient k`. -/
theorem adDigit_succ_eq_partialQuotient {α : ℝ} (hα : Irrational α) (k : ℕ) :
    adDigit α (k + 1) = (α⁻¹).partialQuotient k := by
  have hmem : Int.fract α⁻¹ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [adDigit_def, GenContFract.cfDigit_eq_cfPartQuotNat hmem k, Dynamics.cfPartQuotNat_succ,
    Int.fract_fract, ← Dynamics.cfPartQuotNat_succ,
    PaperLib.Dynamics.cfPartQuotNat_succ_eq_partialQuotient hα.inv k]

/-- The `n`-th convergent numerator `p_n` of the regular continued fraction of `α⁻¹`. -/
noncomputable def adNum (α : ℝ) (n : ℕ) : ℤ :=
  GenContFract.cfNumSeqInt (adHead α) (adDigit α) n

/-- Definitional formula for `adNum`. -/
theorem adNum_def (α : ℝ) (n : ℕ) :
    adNum α n = GenContFract.cfNumSeqInt (adHead α) (adDigit α) n := by rfl

/-- Initial numerator `adNum α 0 = adHead α`. -/
@[simp, grind =]
theorem adNum_zero (α : ℝ) : adNum α 0 = adHead α := by simp [adNum_def]

/-- First numerator `adNum α 1 = adHead α * adDigit α 1 + 1`. -/
@[simp, grind =]
theorem adNum_one (α : ℝ) : adNum α 1 = adHead α * (adDigit α 1 : ℤ) + 1 := by simp [adNum_def]

/-- Recurrence for `adNum`. -/
@[simp, grind =]
theorem adNum_add_two (α : ℝ) (n : ℕ) :
    adNum α (n + 2) = (adDigit α (n + 2) : ℤ) * adNum α (n + 1) + adNum α n := by simp [adNum_def]

/-- The `n`-th convergent numerator `p̃_n` of `Int.fract α⁻¹`. -/
noncomputable def adFracNum (α : ℝ) (n : ℕ) : ℕ := GenContFract.cfNumSeq (adDigit α) n

/-- Definitional formula for `adFracNum`. -/
theorem adFracNum_def (α : ℝ) (n : ℕ) :
    adFracNum α n = GenContFract.cfNumSeq (adDigit α) n := by rfl

/-- Initial fractional numerator `adFracNum α 0 = 0`. -/
@[simp, grind =]
theorem adFracNum_zero (α : ℝ) : adFracNum α 0 = 0 := by simp [adFracNum_def]

/-- First fractional numerator `adFracNum α 1 = 1`. -/
@[simp, grind =]
theorem adFracNum_one (α : ℝ) : adFracNum α 1 = 1 := by simp [adFracNum_def]

/-- Recurrence for `adFracNum`. -/
@[simp, grind =]
theorem adFracNum_add_two (α : ℝ) (n : ℕ) :
    adFracNum α (n + 2) = adDigit α (n + 2) * adFracNum α (n + 1) + adFracNum α n := by
  simp [adFracNum_def]

/-- The `n`-th convergent denominator `q_n` of the regular continued fraction of `α⁻¹`. -/
noncomputable def adDen (α : ℝ) (n : ℕ) : ℕ := GenContFract.cfDenSeq (adDigit α) n

/-- Definitional formula for `adDen`. -/
theorem adDen_def (α : ℝ) (n : ℕ) : adDen α n = GenContFract.cfDenSeq (adDigit α) n := by rfl

/-- Initial denominator `adDen α 0 = 1`. -/
@[simp, grind =]
theorem adDen_zero (α : ℝ) : adDen α 0 = 1 := by simp [adDen_def]

/-- First denominator `adDen α 1 = adDigit α 1`. -/
@[simp, grind =]
theorem adDen_one (α : ℝ) : adDen α 1 = adDigit α 1 := by simp [adDen_def]

/-- Recurrence for `adDen`. -/
@[simp, grind =]
theorem adDen_add_two (α : ℝ) (n : ℕ) :
    adDen α (n + 2) = adDigit α (n + 2) * adDen α (n + 1) + adDen α n := by simp [adDen_def]

/-- Head-splitting identity `adNum α n = adHead α * adDen α n + adFracNum α n`. -/
theorem adNum_eq_add (α : ℝ) (n : ℕ) :
    adNum α n = adHead α * (adDen α n : ℤ) + (adFracNum α n : ℤ) := by
  rw [adNum_def, GenContFract.cfNumSeqInt_def, adDen_def, adFracNum_def,
    GenContFract.cfNumSeq_def, adDigit_zero, zero_mul, zero_add]

/-- Shifted denominator identity for `adFracNum`. -/
theorem adFracNum_succ_eq_cfDenSeq (α : ℝ) (n : ℕ) :
    adFracNum α (n + 1) = GenContFract.cfDenSeq (fun i ↦ adDigit α (i + 1)) n :=
  GenContFract.cfNumSeq_zero_head_succ (adDigit_zero α) n

/-- Positivity `1 ≤ adDen α n` for irrational `α : ℝ`. -/
theorem one_le_adDen {α : ℝ} (hα : Irrational α) (n : ℕ) : 1 ≤ adDen α n :=
  GenContFract.one_le_cfDenSeq fun _ hj _ ↦ one_le_adDigit_of_pos hα hj

/-- Linear growth bound `n ≤ adDen α n` for irrational `α : ℝ`. -/
theorem le_adDen {α : ℝ} (hα : Irrational α) (n : ℕ) : n ≤ adDen α n :=
  GenContFract.le_cfDenSeq fun _ hj _ ↦ one_le_adDigit_of_pos hα hj

/-- Lower bound `2 ≤ adDen α (n + 2)` for irrational `α : ℝ`. -/
theorem two_le_adDen_add_two {α : ℝ} (hα : Irrational α) (n : ℕ) : 2 ≤ adDen α (n + 2) := by
  have h2 : 2 ≤ adDen α 2 := by
    rw [adDen_add_two, adDen_one, adDen_zero]
    nlinarith [one_le_adDigit_succ hα 0, one_le_adDigit_succ hα 1]
  exact h2.trans (GenContFract.cfDenSeq_mono (fun _ hj _ ↦ one_le_adDigit_of_pos hα hj) (by omega))

/-- Positivity `1 ≤ adFracNum α n` for `n ≥ 1` and irrational `α : ℝ`. -/
theorem one_le_adFracNum {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ adFracNum α n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [adFracNum_succ_eq_cfDenSeq]
  exact GenContFract.one_le_cfDenSeq fun j _ _ ↦ one_le_adDigit_succ hα j

/-- Linear growth bound `n ≤ adFracNum α (n + 1)` for irrational `α : ℝ`. -/
theorem le_adFracNum_succ {α : ℝ} (hα : Irrational α) (n : ℕ) : n ≤ adFracNum α (n + 1) := by
  rw [adFracNum_succ_eq_cfDenSeq]
  exact GenContFract.le_cfDenSeq fun j _ _ ↦ one_le_adDigit_succ hα j

/-- Shifted previous continuant denominator `q_{n-1}` (`0` at `0`, `q_{n-1}` at `n ≥ 1`). -/
noncomputable def adPredDen (α : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => adDen α n

/-- Definitional formula for `adPredDen`. -/
theorem adPredDen_def (α : ℝ) (n : ℕ) :
    adPredDen α n = match n with | 0 => 0 | k + 1 => adDen α k := by cases n <;> rfl

/-- Zero-th previous denominator `adPredDen α 0 = 0`. -/
@[simp, grind =]
theorem adPredDen_zero (α : ℝ) : adPredDen α 0 = 0 := by rfl

/-- Successor previous denominator `adPredDen α (n + 1) = adDen α n`. -/
@[simp, grind =]
theorem adPredDen_succ (α : ℝ) (n : ℕ) : adPredDen α (n + 1) = adDen α n := by rfl

/-- Unified recurrence `q_{n+1} = c_{n+1} * q_n + q_{n-1}` for all `n : ℕ`. -/
theorem adDen_succ_eq_mul_add_pred (α : ℝ) (n : ℕ) :
    adDen α (n + 1) = adDigit α (n + 1) * adDen α n + adPredDen α n := by
  cases n with | zero => simp | succ k => rw [adDen_add_two, adPredDen_succ]

/-- Strict inequality `adPredDen α n < adDen α (n + 1)` for irrational `α : ℝ`. -/
theorem adPredDen_lt_adDen_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    adPredDen α n < adDen α (n + 1) := by
  rw [adDen_succ_eq_mul_add_pred]; nlinarith [one_le_adDigit_succ hα n, one_le_adDen hα n]

/-- Divisibility `adDen α n ∣ adDen α (n + 1) - adPredDen α n` (`q_n ∣ q_{n+1} - q_{n-1}`). -/
theorem adDen_mul_sub_pred_dvd (α : ℝ) (n : ℕ) :
    adDen α (n + 1) - adPredDen α n = adDigit α (n + 1) * adDen α n ∧
      adDen α n ∣ (adDen α (n + 1) - adPredDen α n) := by
  have heq : adDen α (n + 1) - adPredDen α n = adDigit α (n + 1) * adDen α n := by
    rw [adDen_succ_eq_mul_add_pred]; omega
  exact ⟨heq, heq ▸ dvd_mul_left _ _⟩

/-! ### Adams–Davison partial denominators and sign-normalized SRCF parameters -/

/-- `0`-indexed Adams–Davison partial denominator `b_{n+1}` (`n ≥ 0`), defined in exact integer
form so `adCoeff α b n * (b ^ q_n - 1) = b^{q_{n+1}} - b^{q_{n-1}}`. -/
noncomputable def adCoeff (α : ℝ) (b : ℤ) (n : ℕ) : ℤ :=
  b ^ adPredDen α n * ∑ j ∈ Finset.range (adDigit α (n + 1)), b ^ (j * adDen α n)

/-- Definitional formula for `adCoeff`. -/
theorem adCoeff_def (α : ℝ) (b : ℤ) (n : ℕ) :
    adCoeff α b n =
      b ^ adPredDen α n * ∑ j ∈ Finset.range (adDigit α (n + 1)), b ^ (j * adDen α n) := by rfl

/-- Initial Adams–Davison coefficient `b_1 = ∑_{j < q_1} b^j`. -/
theorem adCoeff_zero (α : ℝ) (b : ℤ) :
    adCoeff α b 0 = ∑ j ∈ Finset.range (adDen α 1), b ^ j := by simp [adCoeff_def]

/-- Shifted Adams–Davison coefficient `b_{m+2} = b^{q_m} * ∑_{j < c_{m+2}} b^{j q_{m+1}}`. -/
theorem adCoeff_succ (α : ℝ) (b : ℤ) (m : ℕ) :
    adCoeff α b (m + 1) =
      b ^ adDen α m * ∑ j ∈ Finset.range (adDigit α (m + 2)), b ^ (j * adDen α (m + 1)) := by
  simp [adCoeff_def]

/-- Key defining identity `adCoeff α b n * (b ^ adDen α n - 1) = b ^ adDen α (n + 1) -
b ^ adPredDen α n`. -/
theorem adCoeff_mul_sub_one (α : ℝ) (b : ℤ) (n : ℕ) :
    adCoeff α b n * (b ^ adDen α n - 1) = b ^ adDen α (n + 1) - b ^ adPredDen α n := by
  have hgeom : (∑ j ∈ range (adDigit α (n + 1)), b ^ (j * adDen α n)) * (b ^ adDen α n - 1) =
      b ^ (adDigit α (n + 1) * adDen α n) - 1 := by
    have hpow : ∀ j : ℕ, b ^ (j * adDen α n) = (b ^ adDen α n) ^ j := fun j ↦ by
      rw [← pow_mul, mul_comm]
    simp_rw [hpow]
    rw [geom_sum_mul, ← pow_mul, mul_comm (adDen α n)]
  rw [adCoeff_def, mul_assoc, hgeom, mul_sub, mul_one, ← pow_add, add_comm (adPredDen α n),
    ← adDen_succ_eq_mul_add_pred]

/-- For irrational `α` and `1 < b.natAbs`, every `adCoeff α b n` is nonzero. -/
theorem adCoeff_ne_zero {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) (n : ℕ) :
    adCoeff α b n ≠ 0 := by
  intro h0
  have hmul := adCoeff_mul_sub_one α b n
  rw [h0, zero_mul] at hmul
  have hnat := congrArg Int.natAbs (sub_eq_zero.mp hmul.symm)
  simp only [Int.natAbs_pow] at hnat
  have hlt := Nat.pow_lt_pow_right hb (adPredDen_lt_adDen_succ hα n)
  omega

private lemma pow_le_natAbs_adCoeff_succ {α : ℝ} (hα : Irrational α) {b : ℤ}
    (hb : 1 < b.natAbs) (n : ℕ) : b.natAbs ^ adDen α n ≤ (adCoeff α b (n + 1)).natAbs := by
  have hne := adCoeff_ne_zero hα hb (n + 1)
  rw [adCoeff_succ] at hne ⊢
  have hS : 1 ≤ (∑ j ∈ range (adDigit α (n + 2)), b ^ (j * adDen α (n + 1))).natAbs :=
    Int.natAbs_pos.mpr fun h0 ↦ hne (by rw [h0, mul_zero])
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.le_mul_of_pos_right _ hS

/-- Lower bound `2 ≤ (adCoeff α b (n + 1)).natAbs` when `α` is irrational and `1 < b.natAbs`. -/
theorem two_le_natAbs_adCoeff_succ {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs)
    (n : ℕ) : 2 ≤ (adCoeff α b (n + 1)).natAbs :=
  ((Nat.succ_le_of_lt hb).trans
    (Nat.le_self_pow (Nat.ne_of_gt (one_le_adDen hα n)) b.natAbs)).trans
    (pow_le_natAbs_adCoeff_succ hα hb n)

/-- Lower bound `4 ≤ (adCoeff α b (n + 3)).natAbs` when `α` is irrational and `1 < b.natAbs`. -/
theorem four_le_natAbs_adCoeff_ge_three {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs)
    (n : ℕ) : 4 ≤ (adCoeff α b (n + 3)).natAbs :=
  ((show 4 = 2 ^ 2 by decide).le.trans
    ((Nat.pow_le_pow_left hb 2).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hb) (two_le_adDen_add_two hα n)))).trans
    (pow_le_natAbs_adCoeff_succ hα hb (n + 2))

/-- When `2 ≤ b`, every Adams–Davison coefficient `adCoeff α b n` is strictly positive. -/
theorem adCoeff_pos_of_pos {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 2 ≤ b) (n : ℕ) :
    0 < adCoeff α b n := by
  have hb0 : (0 : ℤ) ≤ b := by omega
  have hnn : 0 ≤ adCoeff α b n := by
    rw [adCoeff_def]
    exact mul_nonneg (pow_nonneg hb0 _) (sum_nonneg fun _ _ ↦ pow_nonneg hb0 _)
  exact lt_of_le_of_ne hnn (adCoeff_ne_zero hα (by omega) n).symm

/-- Cumulative sign sequence normalizing `adCoeff` into nonnegative `srcfGCF` partial
denominators (`1` at `0`, and `sign (adCoeff α b k)` at `k + 1`). -/
noncomputable def adSignSeq (α : ℝ) (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => if 0 ≤ adCoeff α b k then 1 else -1

/-- Definitional formula for `adSignSeq`. -/
theorem adSignSeq_def (α : ℝ) (b : ℤ) (k : ℕ) :
    adSignSeq α b k =
      match k with | 0 => 1 | j + 1 => if 0 ≤ adCoeff α b j then 1 else -1 := by
  cases k <;> rfl

/-- Initial cumulative sign `adSignSeq α b 0 = 1`. -/
@[simp, grind =]
theorem adSignSeq_zero (α : ℝ) (b : ℤ) : adSignSeq α b 0 = 1 := by rfl

/-- Successor cumulative sign `adSignSeq α b (k + 1)`. -/
@[simp, grind =]
theorem adSignSeq_succ (α : ℝ) (b : ℤ) (k : ℕ) :
    adSignSeq α b (k + 1) = if 0 ≤ adCoeff α b k then 1 else -1 := by rfl

/-- Sign-cancellation product `adSignSeq α b (k + 1) * adCoeff α b k = (adCoeff α b k).natAbs`. -/
theorem adSignSeq_succ_mul_adCoeff (α : ℝ) (b : ℤ) (k : ℕ) :
    adSignSeq α b (k + 1) * adCoeff α b k = ((adCoeff α b k).natAbs : ℤ) := by
  rw [adSignSeq_succ]
  split_ifs with h
  · rw [one_mul, Int.natAbs_of_nonneg h]
  · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]

/-- Sign-normalized `a`-sequence: `adSignA α b k = adSignSeq α b k * adSignSeq α b (k + 1)`. -/
noncomputable def adSignA (α : ℝ) (b : ℤ) (k : ℕ) : ℤ :=
  adSignSeq α b k * adSignSeq α b (k + 1)

/-- Definitional formula for `adSignA`. -/
theorem adSignA_def (α : ℝ) (b : ℤ) (k : ℕ) :
    adSignA α b k = adSignSeq α b k * adSignSeq α b (k + 1) := by rfl

/-- Every sign-normalized numerator coefficient `adSignA α b k` lies in `{-1, 1}`. -/
theorem adSignA_pm (α : ℝ) (b : ℤ) (k : ℕ) :
    adSignA α b k = -1 ∨ adSignA α b k = 1 := by
  rw [adSignA_def]
  cases k with
  | zero => simp only [adSignSeq_zero, adSignSeq_succ, one_mul]; split_ifs <;> simp
  | succ _ => simp only [adSignSeq_succ]; split_ifs <;> simp

/-- Sign-normalized `b`-sequence: `adNatB α b k = (adCoeff α b k).natAbs`. -/
noncomputable def adNatB (α : ℝ) (b : ℤ) (k : ℕ) : ℕ := (adCoeff α b k).natAbs

/-- Definitional formula for `adNatB`. -/
theorem adNatB_def (α : ℝ) (b : ℤ) (k : ℕ) :
    adNatB α b k = (adCoeff α b k).natAbs := by rfl

/-- Unnormalized signed continuant denominators `D_n`. -/
noncomputable def signedDen (α : ℝ) (b : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => adCoeff α b 0
  | n + 2 => adCoeff α b (n + 1) * signedDen α b (n + 1) + signedDen α b n

/-- Base value `signedDen α b 0 = 1`. -/
@[simp, grind =]
theorem signedDen_zero (α : ℝ) (b : ℤ) : signedDen α b 0 = 1 := by rfl

/-- Base value `signedDen α b 1 = adCoeff α b 0`. -/
@[simp, grind =]
theorem signedDen_one (α : ℝ) (b : ℤ) : signedDen α b 1 = adCoeff α b 0 := by rfl

/-- Two-step recurrence for `signedDen`. -/
@[simp, grind =]
theorem signedDen_add_two (α : ℝ) (b : ℤ) (n : ℕ) :
    signedDen α b (n + 2) = adCoeff α b (n + 1) * signedDen α b (n + 1) + signedDen α b n := by rfl

/-- Unnormalized signed continuant numerators `N_n` of the fractional tail. -/
noncomputable def signedNum (α : ℝ) (b : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => adCoeff α b (n + 1) * signedNum α b (n + 1) + signedNum α b n

/-- Base value `signedNum α b 0 = 0`. -/
@[simp, grind =]
theorem signedNum_zero (α : ℝ) (b : ℤ) : signedNum α b 0 = 0 := by rfl

/-- Base value `signedNum α b 1 = 1`. -/
@[simp, grind =]
theorem signedNum_one (α : ℝ) (b : ℤ) : signedNum α b 1 = 1 := by rfl

/-- Two-step recurrence for `signedNum`. -/
@[simp, grind =]
theorem signedNum_add_two (α : ℝ) (b : ℤ) (n : ℕ) :
    signedNum α b (n + 2) = adCoeff α b (n + 1) * signedNum α b (n + 1) + signedNum α b n := by rfl

/-- Exact algebraic formula `signedDen α b n * (b - 1) = b ^ adDen α n - 1`. -/
theorem signedDen_mul_sub_one (α : ℝ) (b : ℤ) (n : ℕ) :
    signedDen α b n * (b - 1) = b ^ adDen α n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simpa using adCoeff_mul_sub_one α b 0
    · rw [signedDen_add_two, add_mul, mul_assoc, ih (k + 1) (by omega), ih k (by omega),
        adCoeff_mul_sub_one α b (k + 1), adPredDen_succ]
      ring

/-- Nonvanishing of `signedDen α b n` when `α` is irrational and `1 < b.natAbs`. -/
theorem signedDen_ne_zero {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs) (n : ℕ) :
    signedDen α b n ≠ 0 := by
  intro h0
  have hmul := signedDen_mul_sub_one α b n
  rw [h0, zero_mul] at hmul
  have hnat := congrArg Int.natAbs (sub_eq_zero.mp hmul.symm)
  simp only [Int.natAbs_pow, Int.natAbs_one] at hnat
  have hge2 := hb.trans_le (Nat.le_self_pow (Nat.ne_of_gt (one_le_adDen hα n)) b.natAbs)
  omega

/-- Euler–Cassini determinant identity for `(signedNum, signedDen)`. -/
theorem signedNum_succ_mul_signedDen_sub (α : ℝ) (b : ℤ) (n : ℕ) :
    signedNum α b (n + 1) * signedDen α b n - signedNum α b n * signedDen α b (n + 1) =
      (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [signedNum_add_two, signedDen_add_two, pow_succ]; linear_combination -ih

/-- Relation between `srcfDen (adSignA α b) (adNatB α b)` and `signedDen α b`. -/
theorem srcfDen_adSignA_adNatB (α : ℝ) (b : ℤ) (n : ℕ) :
    srcfDen (adSignA α b) (adNatB α b) n =
      (∏ j ∈ Finset.range n, adSignSeq α b (j + 1)) * signedDen α b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp only [Nat.zero_add, srcfDen_one, range_one, prod_singleton, signedDen_one, adNatB_def]
      exact (adSignSeq_succ_mul_adCoeff α b 0).symm
    · rw [srcfDen_add_two, ih (k + 1) (by omega), ih k (by omega), adNatB_def,
        ← adSignSeq_succ_mul_adCoeff α b (k + 1), adSignA_def, signedDen_add_two,
        prod_range_succ (fun j ↦ adSignSeq α b (j + 1)) (k + 1),
        prod_range_succ (fun j ↦ adSignSeq α b (j + 1)) k, show k + 1 + 1 = k + 2 from rfl]
      ring

/-- Relation between `srcfNum 0 (adSignA α b) (adNatB α b)` and `signedNum α b`. -/
theorem srcfNum_zero_adSignA_adNatB (α : ℝ) (b : ℤ) (n : ℕ) :
    srcfNum 0 (adSignA α b) (adNatB α b) n =
      (∏ j ∈ Finset.range n, adSignSeq α b (j + 1)) * signedNum α b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp
    · simp [adSignA_def]
    · rw [srcfNum_add_two, ih (k + 1) (by omega), ih k (by omega), adNatB_def,
        ← adSignSeq_succ_mul_adCoeff α b (k + 1), adSignA_def, signedNum_add_two,
        prod_range_succ (fun j ↦ adSignSeq α b (j + 1)) (k + 1),
        prod_range_succ (fun j ↦ adSignSeq α b (j + 1)) k, show k + 1 + 1 = k + 2 from rfl]
      ring

/-- Nonvanishing of `srcfDen (adSignA α b) (adNatB α b) n`. -/
theorem srcfDen_adSignA_adNatB_ne_zero {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs)
    (n : ℕ) : srcfDen (adSignA α b) (adNatB α b) n ≠ 0 := by
  rw [srcfDen_adSignA_adNatB]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ by
    simp only [adSignSeq_succ]; split_ifs <;> decide) (signedDen_ne_zero hα hb n)

/-- Convergent formula for the sign-normalized Adams–Davison continued fraction. -/
theorem srcfGCF_adamsDavison_convs {α : ℝ} (hα : Irrational α) {b : ℤ} (hb : 1 < b.natAbs)
    (n : ℕ) :
    (srcfGCF (adHead α * b) (adSignA α b) (adNatB α b)).convs n =
      ((adHead α * b : ℤ) : ℝ) + (signedNum α b n : ℝ) / (signedDen α b n : ℝ) := by
  rw [srcfGCF_convs, srcfNum_eq_add, srcfDen_adSignA_adNatB, srcfNum_zero_adSignA_adNatB]
  have hP : (∏ j ∈ range n, (adSignSeq α b (j + 1) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ ↦ by simp only [adSignSeq_succ]; split_ifs <;> norm_num
  have hD : (signedDen α b n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (signedDen_ne_zero hα hb n)
  push_cast
  field_simp [hP, hD]

end Papers.arxiv_2202_10738
