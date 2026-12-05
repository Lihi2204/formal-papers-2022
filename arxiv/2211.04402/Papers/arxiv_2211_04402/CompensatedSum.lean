module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Summation Problem Revisited
   -- More Robust Computation", arXiv:2211.04402, https://arxiv.org/abs/2211.04402. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2211_04402.IEEE754BitOps

import Mathlib.Tactic

/-!
# Binary Floating-Point Exactness, Sterbenz's Lemma, Dekker's FastTwoSum, and Kahan Summation

Formalizes Sections 2.1–2.2 (Eqs. (8)–(10) and Algorithm 1: `Compensated_Sum`) of Vaclav Skala,
*Summation Problem Revisited -- More Robust Computation* (`arXiv:2211.04402`), together with
the underlying binary floating-point exactness theory (Sterbenz's lemma and Dekker's FastTwoSum
error-free transformation).

## Main definitions

- `Papers.«arxiv-2211.04402».IsBinaryFloat`: Exact representability in precision-`p` binary
  floating point (`m * 2^e` with `|m| < 2^p`).
- `Papers.«arxiv-2211.04402».IsNearestRounding`: Faithful round-to-nearest model on
  precision-`p` binary floats.
- `Papers.«arxiv-2211.04402».compensatedSumStep`, `compensatedSum`: Algorithm 1 (`paper.md:167-191`)
  parameterized by addition and subtraction operations.
- `Papers.«arxiv-2211.04402».naiveSum`: Standard left-to-right sequential summation.

## Main results

- `IEEE754Bits.isBinaryFloat_toReal`: Every finite (normal or subnormal) IEEE 754 encoding
  in format `fmt` satisfies `IsBinaryFloat fmt.precision x.toReal`.
- `sterbenz_lemma`: Exact subtraction of nearby precision-`p` binary floats.
- `literal_eq9_counterexample`: Counterexample showing the literal recurrence in Eq. (9)
  (`paper.md:150-156`) with `t := s - b` fails `e = 0` and `a + b = s + e`.
- `fastTwoSum_exact`: Dekker's exact error-free transformation (`s + e = a + b` with zero
  rounding error under `|a| ≥ |b|`) for the repaired Eq. (9) (`t := s - a`, `e := b - t`).
- `compensatedSum_exact`: Exactness of Algorithm 1 under real arithmetic.
- `kahan_step_error_identity`: Exact cancellation of first-order `O(u) * S` rounding error
  in Algorithm 1 under a standard relative-error model.
- `naiveSum_error_bound`: Standard forward and condition-number relative error bound
  illustrating Eq. (10) (`paper.md:161-164`).
-/

public section

namespace Papers.arxiv_2211_04402

/-! ### Precision-`p` Binary Floating-Point Numbers and Sterbenz's Lemma -/

/-- Exact representability of a real number `x` in precision-`p` binary floating point:
`x = m * 2^e` for some integers `m, e` with `|m| < 2^p`. -/
def IsBinaryFloat (p : ℕ) (x : ℝ) : Prop :=
  ∃ m e : ℤ, m.natAbs < 2 ^ p ∧ x = (m : ℝ) * (2 : ℝ) ^ e

/-- Characterization of `IsBinaryFloat`. -/
theorem isBinaryFloat_iff {p : ℕ} {x : ℝ} :
    IsBinaryFloat p x ↔ ∃ m e : ℤ, m.natAbs < 2 ^ p ∧ x = (m : ℝ) * (2 : ℝ) ^ e := by rfl

/-- `0` is a precision-`p` binary float for every `p`. -/
theorem isBinaryFloat_zero (p : ℕ) : IsBinaryFloat p 0 :=
  ⟨0, 0, by positivity, by simp⟩

/-- Negation preserves precision-`p` binary floating-point representability. -/
theorem IsBinaryFloat.neg {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) :
    IsBinaryFloat p (-x) := by
  rcases hx with ⟨m, e, hm, rfl⟩
  exact ⟨-m, e, by simpa using hm, by push_cast; ring⟩

/-- Scaling by an arbitrary power of `2` preserves precision-`p` binary floats. -/
theorem IsBinaryFloat.mul_zpow {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) (k : ℤ) :
    IsBinaryFloat p (x * (2 : ℝ) ^ k) := by
  rcases hx with ⟨m, e, hm, rfl⟩
  refine ⟨m, e + k, hm, ?_⟩
  rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Multiplying by `2` preserves precision-`p` binary floats. -/
theorem IsBinaryFloat.mul_two {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) :
    IsBinaryFloat p (2 * x) := by
  have h := hx.mul_zpow 1
  simpa [mul_comm] using h

/-- Dividing by `2` preserves precision-`p` binary floats. -/
theorem IsBinaryFloat.div_two {p : ℕ} {x : ℝ} (hx : IsBinaryFloat p x) :
    IsBinaryFloat p (x / 2) := by
  have h := hx.mul_zpow (-1)
  simpa [div_eq_mul_inv] using h

/-- Every exact power of `2` is a precision-`p` binary float when `1 ≤ p`. -/
theorem isBinaryFloat_zpow {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    IsBinaryFloat p ((2 : ℝ) ^ k) := by
  refine ⟨1, k, ?_, by simp⟩
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  omega

/-- Every finite (normal or subnormal) IEEE 754 encoding in format `fmt` represents an exact
`fmt.precision`-bit binary floating-point number. -/
theorem IEEE754Bits.isBinaryFloat_toReal {fmt : IEEE754Format} (x : IEEE754Bits fmt) :
    IsBinaryFloat fmt.precision x.toReal := by
  rw [IEEE754Format.precision_eq]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hmant : x.mantissa < 2 ^ fmt.mantBits := x.mantissa_lt
  by_cases h0 : x.biasedExp = 0
  · rw [x.toReal_of_biasedExp_eq_zero h0]
    cases hs : x.sign
    · refine ⟨(x.mantissa : ℤ), fmt.eMin - (fmt.mantBits : ℤ), ?_, ?_⟩
      · simp only [Int.natAbs_natCast, pow_succ]; omega
      · rw [zpow_sub₀ h2ne, zpow_natCast]
        simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
        ring
    · refine ⟨-(x.mantissa : ℤ), fmt.eMin - (fmt.mantBits : ℤ), ?_, ?_⟩
      · simp only [Int.natAbs_neg, Int.natAbs_natCast, pow_succ]; omega
      · rw [zpow_sub₀ h2ne, zpow_natCast]
        simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast]
        ring
  · rw [x.toReal_of_biasedExp_ne_zero h0]
    let sig : ℕ := 2 ^ fmt.mantBits + x.mantissa
    have hpow : (2 : ℝ) ^ fmt.mantBits ≠ 0 := by positivity
    cases hs : x.sign
    · refine ⟨(sig : ℤ), (x.biasedExp : ℤ) - (fmt.bias : ℤ) - (fmt.mantBits : ℤ), ?_, ?_⟩
      · simp only [Int.natAbs_natCast, sig, pow_succ]; omega
      · simp only [sig, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
        rw [show ((x.biasedExp : ℤ) - (fmt.bias : ℤ) - (fmt.mantBits : ℤ)) =
            ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) - (fmt.mantBits : ℤ) from rfl]
        conv_rhs => rw [zpow_sub₀ h2ne, zpow_natCast]
        push_cast
        field_simp
    · refine ⟨-(sig : ℤ), (x.biasedExp : ℤ) - (fmt.bias : ℤ) - (fmt.mantBits : ℤ), ?_, ?_⟩
      · simp only [Int.natAbs_neg, Int.natAbs_natCast, sig, pow_succ]; omega
      · simp only [sig, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
        rw [show ((x.biasedExp : ℤ) - (fmt.bias : ℤ) - (fmt.mantBits : ℤ)) =
            ((x.biasedExp : ℤ) - (fmt.bias : ℤ)) - (fmt.mantBits : ℤ) from rfl]
        conv_rhs => rw [zpow_sub₀ h2ne, zpow_natCast]
        push_cast
        field_simp

/-- Every positive real number lies in a unique dyadic bracket `[2^E, 2^(E+1))`. -/
theorem exists_zpow_bracket {x : ℝ} (hx : 0 < x) :
    ∃ E : ℤ, (2 : ℝ) ^ E ≤ x ∧ x < (2 : ℝ) ^ (E + 1) := by
  have h1 : ∃ n : ℕ, x < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    exact_mod_cast Nat.lt_two_pow_self.le
  have h2 : ∃ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) ≤ x := by
    obtain ⟨m, hm⟩ := exists_nat_gt x⁻¹
    refine ⟨m, ?_⟩
    have hm' : x⁻¹ < (2 : ℝ) ^ m := lt_of_lt_of_le hm (by exact_mod_cast Nat.lt_two_pow_self.le)
    rw [zpow_neg, zpow_natCast]
    exact (inv_le_comm₀ hx (by positivity)).mp hm'.le
  rcases h1 with ⟨n, hn⟩
  rcases h2 with ⟨m, hm⟩
  have hshift : ∃ k : ℕ, x < (2 : ℝ) ^ ((k : ℤ) - (m : ℤ)) :=
    ⟨n + m, by simpa [add_sub_cancel_right] using hn⟩
  classical
  let k₀ := Nat.find hshift
  have hk₀_spec : x < (2 : ℝ) ^ ((k₀ : ℤ) - (m : ℤ)) := Nat.find_spec hshift
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0] at hk₀_spec
    simp only [Nat.cast_zero, zero_sub] at hk₀_spec
    linarith
  refine ⟨((k₀ - 1 : ℕ) : ℤ) - (m : ℤ), ?_, ?_⟩
  · have hnot : ¬ x < (2 : ℝ) ^ (((k₀ - 1 : ℕ) : ℤ) - (m : ℤ)) :=
      Nat.find_min hshift (by omega)
    exact le_of_not_gt hnot
  · have heq : (((k₀ - 1 : ℕ) : ℤ) - (m : ℤ)) + 1 = (k₀ : ℤ) - (m : ℤ) := by omega
    rw [heq]
    exact hk₀_spec

private lemma abs_intCast_eq_natAbs (m : ℤ) : |(m : ℝ)| = (m.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- Any precision-`p` binary float with `x = 0` or `2^E ≤ |x|` is an integer multiple of
`2^(E + 1 - p)`. -/
theorem IsBinaryFloat.exists_int_mul_zpow_of_le_abs {p : ℕ} {x : ℝ} {E : ℤ}
    (hx : IsBinaryFloat p x) (hE : x = 0 ∨ (2 : ℝ) ^ E ≤ |x|) :
    ∃ k : ℤ, x = (k : ℝ) * (2 : ℝ) ^ (E + 1 - (p : ℤ)) := by
  rcases hE with rfl | hle
  · exact ⟨0, by simp⟩
  · rcases hx with ⟨m, e, hm, rfl⟩
    have hm_lt : (m.natAbs : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast hm
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have habs : |(m : ℝ) * (2 : ℝ) ^ e| = (m.natAbs : ℝ) * (2 : ℝ) ^ e := by
      rw [abs_mul, abs_of_pos hpow_pos, abs_intCast_eq_natAbs]
    have hlt : (2 : ℝ) ^ E < (2 : ℝ) ^ (e + (p : ℤ)) := by
      calc (2 : ℝ) ^ E
          ≤ |(m : ℝ) * (2 : ℝ) ^ e| := hle
        _ = (m.natAbs : ℝ) * (2 : ℝ) ^ e := habs
        _ < (2 : ℝ) ^ p * (2 : ℝ) ^ e := mul_lt_mul_of_pos_right hm_lt hpow_pos
        _ = (2 : ℝ) ^ (e + (p : ℤ)) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm]
    have hElt : E < e + (p : ℤ) := by
      by_contra hge
      push Not at hge
      have : (2 : ℝ) ^ (e + (p : ℤ)) ≤ (2 : ℝ) ^ E :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
      linarith
    have hd_nonneg : 0 ≤ e - (E + 1 - (p : ℤ)) := by omega
    let d : ℕ := (e - (E + 1 - (p : ℤ))).toNat
    have hd_eq : (d : ℤ) = e - (E + 1 - (p : ℤ)) := Int.toNat_of_nonneg hd_nonneg
    refine ⟨m * (2 : ℤ) ^ d, ?_⟩
    have he_eq : e = (d : ℤ) + (E + 1 - (p : ℤ)) := by omega
    rw [he_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    push_cast
    ring

/-- Conversely, any integer multiple `k * 2^e` with `|k * 2^e| < 2^(e + p)` is a precision-`p`
binary float. -/
theorem isBinaryFloat_of_int_mul_zpow {p : ℕ} {x : ℝ} {e k : ℤ}
    (hx : x = (k : ℝ) * (2 : ℝ) ^ e) (hbound : |x| < (2 : ℝ) ^ (e + (p : ℤ))) :
    IsBinaryFloat p x := by
  refine ⟨k, e, ?_, hx⟩
  rw [hx] at hbound
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have habs : |(k : ℝ) * (2 : ℝ) ^ e| = (k.natAbs : ℝ) * (2 : ℝ) ^ e := by
    rw [abs_mul, abs_of_pos hpow_pos, abs_intCast_eq_natAbs]
  rw [habs, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm ((2 : ℝ) ^ e)] at hbound
  have hlt : (k.natAbs : ℝ) < (2 : ℝ) ^ p := lt_of_mul_lt_mul_right hbound hpow_pos.le
  exact_mod_cast hlt

/-- **Sterbenz's Lemma**: if `a` and `b` are precision-`p` binary floating-point numbers with
`0 ≤ b`, `b / 2 ≤ a`, and `a ≤ 2 * b`, then `a - b` is an exact precision-`p` binary float. -/
theorem sterbenz_lemma {p : ℕ} {a b : ℝ}
    (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (hb0 : 0 ≤ b) (hlo : b / 2 ≤ a) (hhi : a ≤ 2 * b) :
    IsBinaryFloat p (a - b) := by
  by_cases hbz : b = 0
  · subst hbz
    have ha0 : a = 0 := by linarith
    subst ha0
    simpa using isBinaryFloat_zero p
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    have ha_pos : 0 < a := by linarith
    have hmin_pos : 0 < min a b := lt_min ha_pos hb_pos
    obtain ⟨E, hE_lo, hE_hi⟩ := exists_zpow_bracket hmin_pos
    have ha_ge : (2 : ℝ) ^ E ≤ |a| := by
      rw [abs_of_pos ha_pos]
      exact le_trans hE_lo (min_le_left a b)
    have hb_ge : (2 : ℝ) ^ E ≤ |b| := by
      rw [abs_of_pos hb_pos]
      exact le_trans hE_lo (min_le_right a b)
    obtain ⟨ka, hka⟩ := ha.exists_int_mul_zpow_of_le_abs (Or.inr ha_ge)
    obtain ⟨kb, hkb⟩ := hb.exists_int_mul_zpow_of_le_abs (Or.inr hb_ge)
    have hsub : a - b = ((ka - kb : ℤ) : ℝ) * (2 : ℝ) ^ (E + 1 - (p : ℤ)) := by
      rw [hka, hkb]
      push_cast
      ring
    have habs : |a - b| < (2 : ℝ) ^ ((E + 1 - (p : ℤ)) + (p : ℤ)) := by
      have hsimp : (E + 1 - (p : ℤ)) + (p : ℤ) = E + 1 := by ring
      rw [hsimp]
      have hle_min : |a - b| ≤ min a b := by
        rcases le_total a b with hab | hba
        · rw [min_eq_left hab, abs_le]
          constructor <;> linarith
        · rw [min_eq_right hba, abs_le]
          constructor <;> linarith
      exact lt_of_le_of_lt hle_min hE_hi
    exact isBinaryFloat_of_int_mul_zpow hsub habs

/-! ### Section 2.1: Eq. (9) Counterexample and Dekker's FastTwoSum -/

/-- Counterexample showing that the literal recurrence in Section 2.1 Eq. (9)
(`paper.md:150-156`: `s := a + b; t := s - b; e := b - t`) does not satisfy `e = 0` or
`a + b = s + e` in exact real arithmetic even under `|a| ≥ |b|`. -/
theorem literal_eq9_counterexample :
    ∃ a b : ℝ, |a| ≥ |b| ∧
      let s := a + b
      let t := s - b
      let e := b - t
      e ≠ 0 ∧ a + b ≠ s + e := by
  refine ⟨2, 1, by norm_num, ?_, ?_⟩ <;> norm_num

/-- Exact-arithmetic identity for the repaired Eq. (9) compensated step
(`s := a + b; t := s - a; e := b - t`): `e = 0` and `s + e = a + b`. -/
theorem compensatedStep_exact (a b : ℝ) :
    let s := a + b
    let t := s - a
    let e := b - t
    e = 0 ∧ s + e = a + b := by
  constructor <;> ring

/-- A nearest-rounding map onto precision-`p` binary floating-point numbers (valid for any
tie-breaking rule, including IEEE 754 round-to-nearest-even). -/
structure IsNearestRounding (p : ℕ) (fl : ℝ → ℝ) : Prop where
  /-- Every rounded value is a precision-`p` binary float. -/
  mem : ∀ x : ℝ, IsBinaryFloat p (fl x)
  /-- Nearest-neighbor optimality: `fl x` minimizes distance to `x` among all precision-`p`
  binary floats. -/
  nearest : ∀ x y : ℝ, IsBinaryFloat p y → |fl x - x| ≤ |y - x|

namespace IsNearestRounding

/-- Any precision-`p` binary float is fixed by a nearest-rounding map. -/
theorem apply_eq_self {p : ℕ} {fl : ℝ → ℝ} (hfl : IsNearestRounding p fl)
    {x : ℝ} (hx : IsBinaryFloat p x) : fl x = x := by
  have h := hfl.nearest x x hx
  rw [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Lower monotonicity against precision-`p` floats: `u ≤ x → u ≤ fl x`. -/
theorem le_apply {p : ℕ} {fl : ℝ → ℝ} (hfl : IsNearestRounding p fl)
    {u x : ℝ} (hu : IsBinaryFloat p u) (hux : u ≤ x) : u ≤ fl x := by
  by_contra hlt
  push Not at hlt
  have h := hfl.nearest x u hu
  rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h
  linarith

/-- Upper monotonicity against precision-`p` floats: `x ≤ v → fl x ≤ v`. -/
theorem apply_le {p : ℕ} {fl : ℝ → ℝ} (hfl : IsNearestRounding p fl)
    {v x : ℝ} (hv : IsBinaryFloat p v) (hxv : x ≤ v) : fl x ≤ v := by
  by_contra hlt
  push Not at hlt
  have h := hfl.nearest x v hv
  rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at h
  linarith

/-- Negation duality: if `fl` is a nearest-rounding map, so is `fun x ↦ -fl (-x)`. -/
theorem neg_conj {p : ℕ} {fl : ℝ → ℝ} (hfl : IsNearestRounding p fl) :
    IsNearestRounding p (fun x ↦ -fl (-x)) where
  mem x := (hfl.mem (-x)).neg
  nearest x y hy := by
    have h := hfl.nearest (-x) (-y) hy.neg
    have h1 : |-fl (-x) - x| = |fl (-x) - -x| := by
      rw [← abs_neg]; congr 1; ring
    have h2 : |-y - -x| = |y - x| := by
      rw [← abs_neg]; congr 1; ring
    rw [h1, ← h2]
    exact h

end IsNearestRounding

private lemma fastTwoSum_exact_of_pos {p : ℕ} {fl : ℝ → ℝ} (hfl : IsNearestRounding p fl)
    {a b : ℝ} (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b)
    (ha_pos : 0 < a) (hab : |b| ≤ a) :
    let s := fl (a + b)
    let t := fl (s - a)
    let e := fl (b - t)
    t = s - a ∧ e = b - t ∧ s + e = a + b := by
  by_cases hbz : b = 0
  · subst hbz
    have hs : fl (a + 0) = a := by rw [add_zero]; exact hfl.apply_eq_self ha
    have ht : fl (fl (a + 0) - a) = 0 := by
      rw [hs, sub_self]; exact hfl.apply_eq_self (isBinaryFloat_zero p)
    have he : fl (0 - fl (fl (a + 0) - a)) = 0 := by
      rw [ht, sub_self]; exact hfl.apply_eq_self (isBinaryFloat_zero p)
    refine ⟨?_, ?_, ?_⟩
    · rw [ht, hs, sub_self]
    · rw [he, ht, sub_self]
    · rw [he, hs, add_zero]
  · have hb_abs_pos : 0 < |b| := abs_pos.mpr hbz
    obtain ⟨Eb, hEb_lo, hEb_hi⟩ := exists_zpow_bracket hb_abs_pos
    have ha_ge : (2 : ℝ) ^ Eb ≤ |a| := by
      rw [abs_of_pos ha_pos]
      exact le_trans hEb_lo hab
    have hclose : |(a + b) - fl (a + b)| < (2 : ℝ) ^ ((Eb + 1 - (p : ℤ)) + (p : ℤ)) := by
      have hsimp : (Eb + 1 - (p : ℤ)) + (p : ℤ) = Eb + 1 := by ring
      rw [hsimp, abs_sub_comm]
      calc |fl (a + b) - (a + b)|
          ≤ |a - (a + b)| := hfl.nearest (a + b) a ha
        _ = |b| := by rw [show a - (a + b) = -b by ring, abs_neg]
        _ < (2 : ℝ) ^ (Eb + 1) := hEb_hi
    rcases le_or_gt 0 b with hb0 | hbneg
    · have hs_lo : a ≤ fl (a + b) := hfl.le_apply ha (by linarith)
      have hs_hi : fl (a + b) ≤ 2 * a := hfl.apply_le ha.mul_two (by
        have hba : b ≤ a := by rwa [abs_of_nonneg hb0] at hab
        linarith)
      have hsub_fl : IsBinaryFloat p (fl (a + b) - a) :=
        sterbenz_lemma (hfl.mem (a + b)) ha ha_pos.le (by linarith) (by linarith)
      have ht : fl (fl (a + b) - a) = fl (a + b) - a := hfl.apply_eq_self hsub_fl
      have hs_ge : (2 : ℝ) ^ Eb ≤ |fl (a + b)| := by
        rw [abs_of_pos (lt_of_lt_of_le ha_pos hs_lo)]
        exact le_trans hEb_lo (le_trans hab hs_lo)
      obtain ⟨ka, hka⟩ := ha.exists_int_mul_zpow_of_le_abs (Or.inr ha_ge)
      obtain ⟨kb, hkb⟩ := hb.exists_int_mul_zpow_of_le_abs (Or.inr hEb_lo)
      obtain ⟨ks, hks⟩ := (hfl.mem (a + b)).exists_int_mul_zpow_of_le_abs (Or.inr hs_ge)
      have herr_eq : b - (fl (a + b) - a) =
          ((ka + kb - ks : ℤ) : ℝ) * (2 : ℝ) ^ (Eb + 1 - (p : ℤ)) := by
        have hrew : b - (fl (a + b) - a) = a + b - fl (a + b) := by ring
        rw [hrew, hks, hka, hkb]
        push_cast
        ring
      have herr_fl : IsBinaryFloat p (b - (fl (a + b) - a)) :=
        isBinaryFloat_of_int_mul_zpow herr_eq (by
          simpa [show b - (fl (a + b) - a) = (a + b) - fl (a + b) by ring] using hclose)
      have he : fl (b - fl (fl (a + b) - a)) = b - (fl (a + b) - a) := by
        rw [ht]
        exact hfl.apply_eq_self herr_fl
      refine ⟨ht, by rw [he, ht], by rw [he]; ring⟩
    · have hnb_pos : 0 < -b := by linarith
      have hnb_le : -b ≤ a := by rwa [abs_of_neg hbneg] at hab
      rcases le_or_gt (a / 2) (-b) with hclose_ab | hsmall_b
      · have hab_fl : IsBinaryFloat p (a + b) := by
          simpa [sub_neg_eq_add] using
            sterbenz_lemma ha hb.neg hnb_pos.le (by linarith) (by linarith)
        have hs : fl (a + b) = a + b := hfl.apply_eq_self hab_fl
        have ht : fl (fl (a + b) - a) = b := by
          rw [hs, show a + b - a = b by ring]
          exact hfl.apply_eq_self hb
        have he : fl (b - fl (fl (a + b) - a)) = 0 := by
          rw [ht, sub_self]
          exact hfl.apply_eq_self (isBinaryFloat_zero p)
        refine ⟨?_, ?_, ?_⟩
        · rw [ht, hs]; ring
        · rw [he, ht, sub_self]
        · rw [he, hs, add_zero]
      · have hs_lo : a / 2 ≤ fl (a + b) := hfl.le_apply ha.div_two (by linarith)
        have hs_hi : fl (a + b) ≤ a := hfl.apply_le ha (by linarith)
        have hsub_fl : IsBinaryFloat p (fl (a + b) - a) :=
          sterbenz_lemma (hfl.mem (a + b)) ha ha_pos.le hs_lo (by linarith)
        have ht : fl (fl (a + b) - a) = fl (a + b) - a := hfl.apply_eq_self hsub_fl
        have hs_ge : (2 : ℝ) ^ Eb ≤ |fl (a + b)| := by
          rw [abs_of_pos (by linarith)]
          have habs_b : |b| = -b := abs_of_neg hbneg
          linarith
        obtain ⟨ka, hka⟩ := ha.exists_int_mul_zpow_of_le_abs (Or.inr ha_ge)
        obtain ⟨kb, hkb⟩ := hb.exists_int_mul_zpow_of_le_abs (Or.inr hEb_lo)
        obtain ⟨ks, hks⟩ := (hfl.mem (a + b)).exists_int_mul_zpow_of_le_abs (Or.inr hs_ge)
        have herr_eq : b - (fl (a + b) - a) =
            ((ka + kb - ks : ℤ) : ℝ) * (2 : ℝ) ^ (Eb + 1 - (p : ℤ)) := by
          have hrew : b - (fl (a + b) - a) = a + b - fl (a + b) := by ring
          rw [hrew, hks, hka, hkb]
          push_cast
          ring
        have herr_fl : IsBinaryFloat p (b - (fl (a + b) - a)) :=
          isBinaryFloat_of_int_mul_zpow herr_eq (by
            simpa [show b - (fl (a + b) - a) = (a + b) - fl (a + b) by ring] using hclose)
        have he : fl (b - fl (fl (a + b) - a)) = b - (fl (a + b) - a) := by
          rw [ht]
          exact hfl.apply_eq_self herr_fl
        refine ⟨ht, by rw [he, ht], by rw [he]; ring⟩

/-- **Dekker's FastTwoSum Theorem** (repaired Section 2.1 Eq. (9), `paper.md:148-156`):
for any precision-`p` binary floats `a, b` with `|b| ≤ |a|` and any nearest-rounding map `fl`,
setting `s := fl (a + b)`, `t := fl (s - a)`, and `e := fl (b - t)` yields exact intermediate
subtractions and exact recovery `s + e = a + b`. -/
theorem fastTwoSum_exact {p : ℕ} {fl : ℝ → ℝ} (hfl : IsNearestRounding p fl)
    {a b : ℝ} (ha : IsBinaryFloat p a) (hb : IsBinaryFloat p b) (hab : |b| ≤ |a|) :
    let s := fl (a + b)
    let t := fl (s - a)
    let e := fl (b - t)
    t = s - a ∧ e = b - t ∧ s + e = a + b := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hpos : 0 < -a := by linarith
    have hab' : |-b| ≤ -a := by
      rw [abs_neg]
      rw [abs_of_neg ha_neg] at hab
      exact hab
    have h := fastTwoSum_exact_of_pos hfl.neg_conj ha.neg hb.neg hpos hab'
    have hs_eq : -fl (-(-a + -b)) = -fl (a + b) := by
      congr 2; ring
    have ht_eq : -fl (-(-fl (-(-a + -b)) - -a)) = -fl (fl (a + b) - a) := by
      rw [hs_eq]
      congr 2
      ring
    have he_eq : -fl (-(-b - -fl (-(-fl (-(-a + -b)) - -a)))) =
        -fl (b - fl (fl (a + b) - a)) := by
      rw [ht_eq]
      congr 2
      ring
    rcases h with ⟨ht', he', hsum'⟩
    rw [ht_eq, hs_eq] at ht'
    rw [he_eq, ht_eq] at he'
    rw [he_eq, hs_eq] at hsum'
    refine ⟨by linarith, by linarith, by linarith⟩
  · have hb0 : b = 0 := by
      rw [abs_zero] at hab
      exact abs_nonpos_iff.mp hab
    subst hb0
    have h0 : fl 0 = 0 := hfl.apply_eq_self (isBinaryFloat_zero p)
    simp [h0]
  · exact fastTwoSum_exact_of_pos hfl ha hb ha_pos (by rw [abs_of_pos ha_pos] at hab; exact hab)

/-! ### Section 2.2: Algorithm 1 (`Compensated_Sum`) and Error Bounds (Eq. (10)) -/

/-- One iteration of Algorithm 1 (`Compensated_Sum`, `paper.md:178-188`) parameterized by
addition `opAdd` and subtraction `opSub`. -/
def compensatedSumStep (opAdd opSub : ℝ → ℝ → ℝ) (state : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  let temp := state.1
  let q := opAdd x state.2
  let sNew := opAdd temp q
  let errNew := opAdd (opSub temp sNew) q
  (sNew, errNew)

/-- Full execution of Algorithm 1 (`Compensated_Sum`, `paper.md:167-191`) over a list `xs`. -/
def compensatedSum (opAdd opSub : ℝ → ℝ → ℝ) (xs : List ℝ) : ℝ × ℝ :=
  xs.foldl (compensatedSumStep opAdd opSub) (0, 0)

/-- Exact-arithmetic invariant of Algorithm 1: under exact `+` and `-`,
`compensatedSum (· + ·) (· - ·) xs = (xs.sum, 0)`. -/
theorem compensatedSum_exact (xs : List ℝ) :
    compensatedSum (· + ·) (· - ·) xs = (xs.sum, 0) := by
  have hfold : ∀ (ys : List ℝ) (s : ℝ),
      ys.foldl (compensatedSumStep (· + ·) (· - ·)) (s, 0) = (s + ys.sum, 0) := by
    intro ys
    induction ys with
    | nil => intro s; simp
    | cons x rest ih =>
      intro s
      simp only [List.foldl_cons, List.sum_cons, compensatedSumStep, add_zero]
      have hzero : s - (s + x) + x = 0 := by ring
      rw [hzero, ih, add_assoc]
  simpa [compensatedSum] using hfold xs 0

/-- Exact single-step perturbation identity for Algorithm 1 under relative rounding errors
`d₁, d₂, d₃, d₄`: the `O(u) * S₀` error cancels completely, leaving only an `O(u)` term
proportional to `q` and an `O(u²)` term proportional to `S₀ + q`. -/
theorem kahan_step_error_identity (S₀ a e₀ d₁ d₂ d₃ d₄ : ℝ) :
    let q := (a + e₀) * (1 + d₁)
    let S₁ := (S₀ + q) * (1 + d₂)
    let t := (S₀ - S₁) * (1 + d₃)
    let e₁ := (t + q) * (1 + d₄)
    (S₁ + e₁) - (S₀ + q) =
      -d₃ * (1 + d₄) * q - d₂ * (d₃ + d₄ + d₃ * d₄) * (S₀ + q) := by
  dsimp only
  ring

/-- Naive left-to-right sequential summation parameterized by an addition operation `opAdd`. -/
def naiveSum (opAdd : ℝ → ℝ → ℝ) (xs : List ℝ) : ℝ :=
  xs.foldl opAdd 0

/-- Forward error bound for naive left-to-right summation under a standard relative-error model
`|opAdd x y - (x + y)| ≤ u * |x + y|` (`u ≥ 0`):
`|naiveSum opAdd xs - xs.sum| ≤ ((1 + u)^xs.length - 1) * (xs.map |·|).sum`. -/
theorem naiveSum_error_bound {opAdd : ℝ → ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hround : ∀ x y : ℝ, |opAdd x y - (x + y)| ≤ u * |x + y|) (xs : List ℝ) :
    |naiveSum opAdd xs - xs.sum| ≤ ((1 + u) ^ xs.length - 1) * (xs.map (|·|)).sum := by
  have hfold : ∀ (ys : List ℝ) (s₀ s : ℝ) (M : ℝ),
      0 ≤ M → |s₀ - s| ≤ M →
      |ys.foldl opAdd s₀ - (s + ys.sum)| ≤
        (1 + u) ^ ys.length * M + ((1 + u) ^ ys.length - 1) * (|s| + (ys.map (|·|)).sum) := by
    intro ys
    induction ys with
    | nil =>
      intro s₀ s M _ hM
      simp only [List.foldl_nil, List.sum_nil, List.length_nil, pow_zero, one_mul, sub_self,
        zero_mul, add_zero]
      exact hM
    | cons x rest ih =>
      intro s₀ s M hM0 hM
      simp only [List.foldl_cons, List.sum_cons, List.length_cons, List.map_cons]
      have hstep : |opAdd s₀ x - (s + x)| ≤ (1 + u) * M + u * (|s| + |x|) := by
        have htri : |opAdd s₀ x - (s + x)| ≤
            |opAdd s₀ x - (s₀ + x)| + |(s₀ + x) - (s + x)| := abs_sub_le _ _ _
        have h1 : |opAdd s₀ x - (s₀ + x)| ≤ u * |s₀ + x| := hround s₀ x
        have h2 : |s₀ + x| ≤ |s₀ - s| + |s| + |x| := by
          have : s₀ + x = (s₀ - s) + (s + x) := by ring
          rw [this]
          calc |(s₀ - s) + (s + x)| ≤ |s₀ - s| + |s + x| := abs_add_le _ _
            _ ≤ |s₀ - s| + (|s| + |x|) := by linarith [abs_add_le s x]
            _ = |s₀ - s| + |s| + |x| := by ring
        have h3 : |(s₀ + x) - (s + x)| = |s₀ - s| := by congr 1; ring
        nlinarith
      have hM' : 0 ≤ (1 + u) * M + u * (|s| + |x|) := by positivity
      have hih := ih (opAdd s₀ x) (s + x) ((1 + u) * M + u * (|s| + |x|)) hM' hstep
      rw [show s + (x + rest.sum) = (s + x) + rest.sum by ring]
      have hpow_nonneg : 0 ≤ (1 + u) ^ rest.length - 1 := by
        have : (1 : ℝ) ≤ (1 + u) ^ rest.length := one_le_pow₀ (by linarith)
        linarith
      have habs_sx : |s + x| ≤ |s| + |x| := abs_add_le s x
      have hpow_succ : (1 + u) ^ (rest.length + 1) = (1 + u) ^ rest.length * (1 + u) :=
        pow_succ _ _
      calc |rest.foldl opAdd (opAdd s₀ x) - (s + x + rest.sum)|
          ≤ (1 + u) ^ rest.length * ((1 + u) * M + u * (|s| + |x|)) +
              ((1 + u) ^ rest.length - 1) * (|s + x| + (rest.map (|·|)).sum) := hih
        _ ≤ (1 + u) ^ rest.length * ((1 + u) * M + u * (|s| + |x|)) +
              ((1 + u) ^ rest.length - 1) * (|s| + |x| + (rest.map (|·|)).sum) := by
            nlinarith
        _ ≤ (1 + u) ^ (rest.length + 1) * M +
              ((1 + u) ^ (rest.length + 1) - 1) * (|s| + (|x| + (rest.map (|·|)).sum)) := by
            rw [hpow_succ]
            have hrest_nonneg : 0 ≤ (rest.map (|·|)).sum :=
              List.sum_nonneg (by intro y hy; simp only [List.mem_map] at hy
                                  rcases hy with ⟨z, _, rfl⟩; exact abs_nonneg z)
            have hpu_rest : 0 ≤ (1 + u) ^ rest.length * u * (rest.map (|·|)).sum := by positivity
            linarith
  have h0 := hfold xs 0 0 0 le_rfl (by simp)
  simpa [naiveSum] using h0

/-- Condition-number relative error bound illustrating Section 2.1 Eq. (10)
(`paper.md:160-164`): when `|xs.sum| > 0`, the relative error scales with the summation
condition number `κ = (∑ |a_i|) / |∑ a_i|`. -/
theorem naiveSum_rel_error_bound {opAdd : ℝ → ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hround : ∀ x y : ℝ, |opAdd x y - (x + y)| ≤ u * |x + y|)
    {xs : List ℝ} (hsum : xs.sum ≠ 0) :
    |naiveSum opAdd xs - xs.sum| / |xs.sum| ≤
      ((1 + u) ^ xs.length - 1) * ((xs.map (|·|)).sum / |xs.sum|) := by
  have hpos : 0 < |xs.sum| := abs_pos.mpr hsum
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (naiveSum_error_bound hu hround xs) hpos.le

/-- Non-degenerate witness for `fastTwoSum_exact`: on precision-53 floats `a = 3` and
`b = 2^(-52)` (with `|b| ≤ |a|`), rounding to precision `53` yields an exact error-free pair. -/
theorem fastTwoSum_nonvacuity :
    ∃ a b : ℝ, IsBinaryFloat 53 a ∧ IsBinaryFloat 53 b ∧ 0 < |b| ∧ |b| ≤ |a| ∧ a ≠ b := by
  refine ⟨3, (2 : ℝ) ^ (-52 : ℤ), ⟨3, 0, by norm_num, by norm_num⟩,
    isBinaryFloat_zpow (by norm_num) (-52), by positivity, ?_, ?_⟩
  · rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)]
    have hlt : (2 : ℝ) ^ (-52 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  · have hlt : (2 : ℝ) ^ (-52 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith

end Papers.arxiv_2211_04402
