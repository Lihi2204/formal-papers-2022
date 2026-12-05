module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noble Mushtak, Daniel Lemire, "Fast Number
   Parsing Without Fallback", arXiv:2212.06644 (v1), https://arxiv.org/abs/2212.06644, DOI:
   https://doi.org/10.1002/spe.3198. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06644.AlgorithmTable
public import Papers.arxiv_2212_06644.ConvergentRescale

/-!
# Elimination of the Fallback Path in Lemire's Number-Parsing Algorithm

Lean 4 formalization of the main no-fallback verification and Section 4 elimination theorems from
Noble Mushtak and Daniel Lemire, *Fast Number Parsing Without Fallback*
(`arXiv:2212.06644v1`, `shortfastfloat.tex`).

All declarations live in `namespace Papers.arxiv_2212_06644`. Using fuel-bounded binary
exponentiation and 16-bit-strided binary logarithm helpers, we certify under standard Lean axioms
via kernel `decide` (through `noFallbackConvergentCheck`) that every entry of Lemire's 128-bit
table `lemireTable` for decimal exponents `q ∈ [-342, 308]` is strictly below `2 ^ 128` and admits
no continued-fraction convergent with denominator `< 2 ^ 64` hitting the fallback residue interval
`[2 ^ 137 - 2 ^ 64, 2 ^ 137)`, and likewise for the unrounded table `truncatedPowerFiveTable`
outside `[-27, -1]`. Consequently, neither 64-bit nor 32-bit decimal-to-binary significand parsing
ever triggers the fallback branch.

## Main declarations

* `lemireTableNat_lt_two_pow_128`, `lemireTable_lt_two_pow_128`:
  128-bit strict upper bound `lemireTable q < 2 ^ 128` for all `-342 ≤ q ≤ 308`.
* `lemireTable_convs_den_emod_lt`, `lemireTable_no_bad_convergent`,
  `truncatedPowerFiveTable_no_bad_convergent`:
  convergent-level no-fallback guarantees for `lemireTable` on `[-342, 308]` and
  `truncatedPowerFiveTable` on `[-342, 308] \ [-27, -1]`.
* `lemireTable_mul_emod_lt`, `truncatedPowerFiveTable_mul_emod_lt`:
  uniform 137-bit modular remainder bound `(T q * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64` for all
  `1 ≤ v < 2 ^ 64`.
* `truncatedProduct128_lemireTable_emod_73_ne`,
  `truncatedProduct128_lemireTable_emod_102_ne`:
  unconditional bitwise non-all-ones bounds on the bottom 73 and 102 bits of
  `truncatedProduct128 (lemireTable q) (normalizeSignificand64 w)` for all `1 ≤ w < 2 ^ 64`
  and `-342 ≤ q ≤ 308`.
* `not_needsFallback64_lemireTable`, `not_needsFallback32_lemireTable`,
  `computeSignificandWithFallback64_lemireTable`,
  `computeSignificandWithFallback32_lemireTable`,
  `not_needsFallback64_truncatedPowerFiveTable`,
  `not_needsFallback32_truncatedPowerFiveTable`,
  `computeSignificandWithFallback64_truncatedPowerFiveTable`,
  `computeSignificandWithFallback32_truncatedPowerFiveTable`:
  elimination of the 64-bit and 32-bit fallback branches and equivalence between fallback-checked
  and fallback-free significand extraction for both `lemireTable` and `truncatedPowerFiveTable`.
* `not_needsFallback64_lemireTable_of_lt_ten_pow_19`,
  `not_needsFallback32_lemireTable_of_lt_ten_pow_19`,
  `computeSignificandWithFallback64_lemireTable_of_lt_ten_pow_19`,
  `computeSignificandWithFallback32_lemireTable_of_lt_ten_pow_19`:
  19-digit (`1 ≤ w < 10 ^ 19`) corollaries specializing the no-fallback and equivalence theorems.
* `fastFloat_domain_benchmark`:
  intended-domain non-vacuity and boundary sharpness witness at `(w = 314, q = 10)` and
  `(w = 5, q = -1)`.

## Source correspondence

In `shortfastfloat.tex`:
* Abstract (lines 120–122) & Introduction (lines 174–177),
  `\label{line:failure}` (lines 195–213), and Section 4 (lines 374–376):
  `not_needsFallback64_lemireTable`, `not_needsFallback32_lemireTable`,
  `computeSignificandWithFallback64_lemireTable`,
  `computeSignificandWithFallback32_lemireTable`,
  `not_needsFallback64_truncatedPowerFiveTable`,
  `not_needsFallback32_truncatedPowerFiveTable`,
  `computeSignificandWithFallback64_truncatedPowerFiveTable`,
  `computeSignificandWithFallback32_truncatedPowerFiveTable`,
  together with their 19-digit corollaries `*_of_lt_ten_pow_19`.
* Section 1 (lines 147–148): `fastFloat_domain_benchmark`.
* Section 4 (lines 281–282 & 369–375):
  `lemireTableNat_lt_two_pow_128`, `lemireTable_lt_two_pow_128`,
  `lemireTable_convs_den_emod_lt`, `lemireTable_no_bad_convergent`,
  `truncatedPowerFiveTable_no_bad_convergent`,
  `lemireTable_mul_emod_lt`, `truncatedPowerFiveTable_mul_emod_lt`,
  `truncatedProduct128_lemireTable_emod_73_ne`,
  `truncatedProduct128_lemireTable_emod_102_ne`.
-/

public section

namespace Papers.arxiv_2212_06644

/-! ### Fuel-Bounded Arithmetic Helpers for Verification (under standard Lean axioms) -/

private def fastPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, b, n =>
    if n = 0 then acc
    else
      let acc' := if n % 2 = 1 then acc * b else acc
      fastPowAux fuel acc' (b * b) (n / 2)

private def fastPow (b n : ℕ) : ℕ :=
  fastPowAux 16 1 b n

private theorem fastPowAux_eq :
    ∀ (fuel acc b n : ℕ), n < 2 ^ fuel → fastPowAux fuel acc b n = acc * b ^ n
  | 0, acc, b, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [fastPowAux]
  | fuel + 1, acc, b, n, hn => by
    rw [fastPowAux]
    split_ifs with h0 hmod
    · subst h0
      simp
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hn
        omega
      rw [fastPowAux_eq fuel (acc * b) (b * b) (n / 2) hlt, ← sq, ← pow_mul, mul_assoc,
        ← pow_succ', show 2 * (n / 2) + 1 = n from by omega]
    · have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hn
        omega
      rw [fastPowAux_eq fuel acc (b * b) (n / 2) hlt, ← sq, ← pow_mul,
        show 2 * (n / 2) = n from by omega]

private theorem fastPow_eq {b n : ℕ} (hn : n < 2 ^ 16) : fastPow b n = b ^ n := by
  simpa [fastPow] using fastPowAux_eq 16 1 b n hn

private def fastLog2Aux : ℕ → ℕ → ℕ → ℕ
  | 0, acc, _ => acc
  | fuel + 1, acc, x =>
    if 65536 ≤ x then fastLog2Aux fuel (acc + 16) (x / 65536)
    else if 2 ≤ x then fastLog2Aux fuel (acc + 1) (x / 2)
    else acc

private def fastLog2 (x : ℕ) : ℕ :=
  fastLog2Aux 80 0 x

private theorem nat_log2_eq_add_of_two_pow_le {x m : ℕ} (hx : 2 ^ m ≤ x) :
    Nat.log2 x = Nat.log2 (x / 2 ^ m) + m := by
  have hpow_pos : 0 < 2 ^ m := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hpow_pos hx
  have hdiv_pos : 0 < x / 2 ^ m := Nat.div_pos hx hpow_pos
  set l : ℕ := Nat.log2 (x / 2 ^ m)
  have hle : 2 ^ l ≤ x / 2 ^ m := Nat.log2_self_le hdiv_pos.ne'
  have hlt : x / 2 ^ m < 2 ^ (l + 1) := Nat.lt_log2_self
  have h1 : 2 ^ (l + m) ≤ x := by
    rw [pow_add]
    exact (Nat.le_div_iff_mul_le hpow_pos).mp hle
  have h2 : x < 2 ^ (l + m + 1) := by
    have hdiv_eq : x = (x / 2 ^ m) * 2 ^ m + x % 2 ^ m := by
      rw [mul_comm]
      exact (Nat.div_add_mod x (2 ^ m)).symm
    have hmod_lt : x % 2 ^ m < 2 ^ m := Nat.mod_lt x hpow_pos
    have hstep : x < (x / 2 ^ m + 1) * 2 ^ m := by
      rw [add_mul, one_mul]
      omega
    have hmul : (x / 2 ^ m + 1) * 2 ^ m ≤ 2 ^ (l + 1) * 2 ^ m :=
      Nat.mul_le_mul_right _ hlt
    rw [← pow_add, show l + 1 + m = l + m + 1 from by omega] at hmul
    exact lt_of_lt_of_le hstep hmul
  have hge : l + m ≤ Nat.log2 x := (Nat.le_log2 hx_pos.ne').mpr h1
  have hlt' : Nat.log2 x < l + m + 1 := (Nat.log2_lt hx_pos.ne').mpr h2
  omega

private theorem fastLog2Aux_eq :
    ∀ (fuel acc x : ℕ),
      Nat.log2 x / 16 + Nat.log2 x % 16 + 1 ≤ fuel →
      fastLog2Aux fuel acc x = acc + Nat.log2 x
  | 0, _, _, hfuel => by omega
  | fuel + 1, acc, x, hfuel => by
    rw [fastLog2Aux]
    split_ifs with h16 h2
    · have hlog : Nat.log2 x = Nat.log2 (x / 65536) + 16 :=
        nat_log2_eq_add_of_two_pow_le (m := 16) (by omega)
      rw [fastLog2Aux_eq fuel (acc + 16) (x / 65536) (by omega), hlog]
      omega
    · have hlog : Nat.log2 x = Nat.log2 (x / 2) + 1 :=
        nat_log2_eq_add_of_two_pow_le (m := 1) (by omega)
      have hlog_lt : Nat.log2 x < 16 := (Nat.log2_lt (by omega)).mpr (by omega)
      rw [fastLog2Aux_eq fuel (acc + 1) (x / 2) (by omega), hlog]
      omega
    · have hx01 : x = 0 ∨ x = 1 := by omega
      rcases hx01 with rfl | rfl <;> simp

private theorem nat_log2_lt_mul_of_lt_pow_pow {x a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : x < (2 ^ a) ^ b) :
    Nat.log2 x < a * b := by
  by_cases hx0 : x = 0
  · subst hx0
    simpa using Nat.mul_pos ha hb
  · refine (Nat.log2_lt hx0).mpr ?_
    rw [← pow_mul] at hx
    exact hx

private theorem fastLog2_eq {x : ℕ} (hx : x < (2 ^ 128) ^ 8) :
    fastLog2 x = Nat.log2 x := by
  have hlog_lt : Nat.log2 x < 128 * 8 :=
    nat_log2_lt_mul_of_lt_pow_pow (by omega) (by omega) hx
  simpa [fastLog2] using fastLog2Aux_eq 80 0 x (by omega)

private theorem five_pow_lt_two_pow_mul {n k : ℕ} (hn : n ≤ 3 * k) (hk : 0 < k) :
    5 ^ n < (2 ^ 7) ^ k := by
  have h5_3 : (5 : ℕ) ^ 3 < 2 ^ 7 := by decide
  have hle : 5 ^ n ≤ 5 ^ (3 * k) := Nat.pow_le_pow_right (by omega) hn
  have hmul : 5 ^ (3 * k) = (5 ^ 3) ^ k := pow_mul 5 3 k
  have hlt : (5 ^ 3) ^ k < (2 ^ 7) ^ k := Nat.pow_lt_pow_left h5_3 hk.ne'
  exact lt_of_le_of_lt hle (lt_of_eq_of_lt hmul hlt)

private theorem two_pow_pow_le_two_pow_pow {a₁ b₁ a₂ b₂ : ℕ} (h : a₁ * b₁ ≤ a₂ * b₂) :
    (2 ^ a₁) ^ b₁ ≤ (2 ^ a₂) ^ b₂ := by
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

private theorem five_pow_lt_bound {n : ℕ} (hn : n ≤ 342) :
    5 ^ n < (2 ^ 128) ^ 8 :=
  lt_of_lt_of_le (five_pow_lt_two_pow_mul (k := 114) (by omega) (by omega))
    (two_pow_pow_le_two_pow_pow (by omega))

private theorem natLog2_five_pow_lt {n : ℕ} (hn : n ≤ 342) :
    Nat.log2 (5 ^ n) < 128 * 8 :=
  nat_log2_lt_mul_of_lt_pow_pow (by omega) (by omega) (five_pow_lt_bound hn)

private def fastPowerFiveTop128 (n : ℕ) : ℕ :=
  let p := fastPow 5 n
  let l := fastLog2 p
  if l ≤ 127 then p * fastPow 2 (127 - l) else p / fastPow 2 (l - 127)

private theorem fastPowerFiveTop128_eq {n : ℕ} (hn : n ≤ 342) :
    fastPowerFiveTop128 n = powerFiveTop128 n := by
  have h16 : (1024 : ℕ) < 2 ^ 16 := by decide
  have hn_lt : n < 2 ^ 16 := by omega
  have h5_lt : 5 ^ n < (2 ^ 128) ^ 8 := five_pow_lt_bound hn
  have hlog_lt : Nat.log2 (5 ^ n) < 128 * 8 := natLog2_five_pow_lt hn
  rw [fastPowerFiveTop128, powerFiveTop128_def, fastPow_eq hn_lt, fastLog2_eq h5_lt]
  split_ifs with h
  · rw [fastPow_eq (by omega)]
  · rw [fastPow_eq (by omega)]

private def fastLemireTableNat (q : ℤ) : ℕ :=
  if 0 ≤ q then fastPowerFiveTop128 q.natAbs
  else
    let p := fastPow 5 q.natAbs
    let l := fastLog2 p
    fastPow 2 (128 + l) / p + 1

private theorem fastLemireTableNat_eq {q : ℤ} (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    fastLemireTableNat q = lemireTableNat q := by
  have h16 : (1024 : ℕ) < 2 ^ 16 := by decide
  have hn : q.natAbs ≤ 342 := by omega
  rw [fastLemireTableNat]
  rcases le_or_gt 0 q with hq | hq
  · simp only [lemireTableNat_of_nonneg hq, hq, ↓reduceIte, fastPowerFiveTop128_eq hn]
  · have h5_lt : 5 ^ q.natAbs < (2 ^ 128) ^ 8 := five_pow_lt_bound hn
    have hlog_lt : Nat.log2 (5 ^ q.natAbs) < 128 * 8 := natLog2_five_pow_lt hn
    have hp : fastPow 5 q.natAbs = 5 ^ q.natAbs := fastPow_eq (by omega)
    have hl : fastLog2 (5 ^ q.natAbs) = Nat.log2 (5 ^ q.natAbs) := fastLog2_eq h5_lt
    simp only [lemireTableNat_of_neg hq, not_le.mpr hq, ↓reduceIte]
    rw [hp, hl, fastPow_eq (by omega)]

private def fastTruncatedTableNat (q : ℤ) : ℕ :=
  if 0 ≤ q then fastPowerFiveTop128 q.natAbs
  else
    let p := fastPow 5 q.natAbs
    let l := fastLog2 p
    fastPow 2 (128 + l) / p

private theorem fastTruncatedTableNat_eq {q : ℤ} (hq1 : -342 ≤ q) (hq2 : q < 0) :
    fastTruncatedTableNat q = truncatedPowerFiveTableNat q := by
  have h16 : (1024 : ℕ) < 2 ^ 16 := by decide
  have hn : q.natAbs ≤ 342 := by omega
  have h5_lt : 5 ^ q.natAbs < (2 ^ 128) ^ 8 := five_pow_lt_bound hn
  have hlog_lt : Nat.log2 (5 ^ q.natAbs) < 128 * 8 := natLog2_five_pow_lt hn
  have hp : fastPow 5 q.natAbs = 5 ^ q.natAbs := fastPow_eq (by omega)
  have hl : fastLog2 (5 ^ q.natAbs) = Nat.log2 (5 ^ q.natAbs) := fastLog2_eq h5_lt
  simp only [fastTruncatedTableNat, truncatedPowerFiveTableNat_of_neg hq2, not_le.mpr hq2,
    ↓reduceIte]
  rw [hp, hl, fastPow_eq (by omega)]

/-! ### Chunked Standard Lean axioms Convergent Verification -/

private def checkRangeLemire : ℕ → ℤ → Bool
  | 0, _ => true
  | k + 1, q =>
    decide (fastLemireTableNat q < 2 ^ 128) &&
      noFallbackConvergentCheck (fastLemireTableNat q) &&
      checkRangeLemire k (q + 1)

private theorem checkRangeLemire_sound :
    ∀ (k : ℕ) (q₀ q : ℤ),
      checkRangeLemire k q₀ = true →
      q₀ ≤ q → q < q₀ + k →
      fastLemireTableNat q < 2 ^ 128 ∧
        noFallbackConvergentCheck (fastLemireTableNat q) = true
  | 0, _, _, _, hq1, hq2 => by omega
  | k + 1, q₀, q, hchk, hq1, hq2 => by
    rw [checkRangeLemire, Bool.and_eq_true, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hq1 with rfl | hgt
    · exact ⟨of_decide_eq_true hchk.1.1, hchk.1.2⟩
    · exact checkRangeLemire_sound k (q₀ + 1) q hchk.2 (by omega) (by omega)

private theorem chunk_lemire_0 : checkRangeLemire 55 (-342) = true := by decide
private theorem chunk_lemire_1 : checkRangeLemire 55 (-287) = true := by decide
private theorem chunk_lemire_2 : checkRangeLemire 55 (-232) = true := by decide
private theorem chunk_lemire_3 : checkRangeLemire 55 (-177) = true := by decide
private theorem chunk_lemire_4 : checkRangeLemire 55 (-122) = true := by decide
private theorem chunk_lemire_5 : checkRangeLemire 55 (-67) = true := by decide
private theorem chunk_lemire_6 : checkRangeLemire 55 (-12) = true := by decide
private theorem chunk_lemire_7 : checkRangeLemire 55 43 = true := by decide
private theorem chunk_lemire_8 : checkRangeLemire 55 98 = true := by decide
private theorem chunk_lemire_9 : checkRangeLemire 55 153 = true := by decide
private theorem chunk_lemire_10 : checkRangeLemire 55 208 = true := by decide
private theorem chunk_lemire_11 : checkRangeLemire 46 263 = true := by decide

private theorem checkRangeLemire_all {q : ℤ} (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    lemireTableNat q < 2 ^ 128 ∧
      noFallbackConvergentCheck (lemireTableNat q) = true := by
  rw [← fastLemireTableNat_eq hq1 hq2]
  by_cases h0 : q < -287
  · exact checkRangeLemire_sound 55 (-342) q chunk_lemire_0 (by omega) (by omega)
  · by_cases h1 : q < -232
    · exact checkRangeLemire_sound 55 (-287) q chunk_lemire_1 (by omega) (by omega)
    · by_cases h2 : q < -177
      · exact checkRangeLemire_sound 55 (-232) q chunk_lemire_2 (by omega) (by omega)
      · by_cases h3 : q < -122
        · exact checkRangeLemire_sound 55 (-177) q chunk_lemire_3 (by omega) (by omega)
        · by_cases h4 : q < -67
          · exact checkRangeLemire_sound 55 (-122) q chunk_lemire_4 (by omega) (by omega)
          · by_cases h5 : q < -12
            · exact checkRangeLemire_sound 55 (-67) q chunk_lemire_5 (by omega) (by omega)
            · by_cases h6 : q < 43
              · exact checkRangeLemire_sound 55 (-12) q chunk_lemire_6 (by omega) (by omega)
              · by_cases h7 : q < 98
                · exact checkRangeLemire_sound 55 43 q chunk_lemire_7 (by omega) (by omega)
                · by_cases h8 : q < 153
                  · exact checkRangeLemire_sound 55 98 q chunk_lemire_8 (by omega) (by omega)
                  · by_cases h9 : q < 208
                    · exact checkRangeLemire_sound 55 153 q chunk_lemire_9 (by omega) (by omega)
                    · by_cases h10 : q < 263
                      · exact checkRangeLemire_sound 55 208 q chunk_lemire_10 (by omega) (by omega)
                      · exact checkRangeLemire_sound 46 263 q chunk_lemire_11 (by omega) (by omega)

private def checkRangeTruncated : ℕ → ℤ → Bool
  | 0, _ => true
  | k + 1, q =>
    noFallbackConvergentCheck (fastTruncatedTableNat q) &&
      checkRangeTruncated k (q + 1)

private theorem checkRangeTruncated_sound :
    ∀ (k : ℕ) (q₀ q : ℤ),
      checkRangeTruncated k q₀ = true →
      q₀ ≤ q → q < q₀ + k →
      noFallbackConvergentCheck (fastTruncatedTableNat q) = true
  | 0, _, _, _, hq1, hq2 => by omega
  | k + 1, q₀, q, hchk, hq1, hq2 => by
    rw [checkRangeTruncated, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hq1 with rfl | hgt
    · exact hchk.1
    · exact checkRangeTruncated_sound k (q₀ + 1) q hchk.2 (by omega) (by omega)

private theorem chunk_trunc_0 : checkRangeTruncated 53 (-342) = true := by decide
private theorem chunk_trunc_1 : checkRangeTruncated 53 (-289) = true := by decide
private theorem chunk_trunc_2 : checkRangeTruncated 53 (-236) = true := by decide
private theorem chunk_trunc_3 : checkRangeTruncated 53 (-183) = true := by decide
private theorem chunk_trunc_4 : checkRangeTruncated 53 (-130) = true := by decide
private theorem chunk_trunc_5 : checkRangeTruncated 50 (-77) = true := by decide

private theorem truncatedPowerFiveTableNat_check {q : ℤ}
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) (hq_ex : ¬ (-27 ≤ q ∧ q ≤ -1)) :
    noFallbackConvergentCheck (truncatedPowerFiveTableNat q) = true := by
  rcases le_or_gt 0 q with hq | hq
  · rw [truncatedPowerFiveTableNat_of_nonneg hq, ← lemireTableNat_of_nonneg hq]
    exact (checkRangeLemire_all hq1 hq2).2
  · have hq_le : q ≤ -28 := by omega
    rw [← fastTruncatedTableNat_eq hq1 hq]
    by_cases h0 : q < -289
    · exact checkRangeTruncated_sound 53 (-342) q chunk_trunc_0 (by omega) (by omega)
    · by_cases h1 : q < -236
      · exact checkRangeTruncated_sound 53 (-289) q chunk_trunc_1 (by omega) (by omega)
      · by_cases h2 : q < -183
        · exact checkRangeTruncated_sound 53 (-236) q chunk_trunc_2 (by omega) (by omega)
        · by_cases h3 : q < -130
          · exact checkRangeTruncated_sound 53 (-183) q chunk_trunc_3 (by omega) (by omega)
          · by_cases h4 : q < -77
            · exact checkRangeTruncated_sound 53 (-130) q chunk_trunc_4 (by omega) (by omega)
            · exact checkRangeTruncated_sound 50 (-77) q chunk_trunc_5 (by omega) (by omega)

/-! ### 128-Bit Upper Bounds and Convergent-Level No-Fallback Theorems -/

/-- For every decimal exponent `q ∈ [-342, 308]`, `lemireTableNat q` fits strictly inside
128 unsigned bits (`lemireTableNat q < 2 ^ 128`). -/
theorem lemireTableNat_lt_two_pow_128 {q : ℤ} (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    lemireTableNat q < 2 ^ 128 :=
  (checkRangeLemire_all hq1 hq2).1

/-- For every decimal exponent `q ∈ [-342, 308]`, `lemireTable q < 2 ^ 128` in `ℤ`. -/
theorem lemireTable_lt_two_pow_128 {q : ℤ} (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    lemireTable q < 2 ^ 128 :=
  (lemireTable_lt_two_pow_128_iff q).mpr (lemireTableNat_lt_two_pow_128 hq1 hq2)

/-- For every `q ∈ [-342, 308]` and every continued-fraction convergent `k` of
`(lemireTable q : ℚ) / 2 ^ 137` with denominator `< 2 ^ 64`, the residue
`(lemireTable q * den) % 2 ^ 137` is strictly less than `2 ^ 137 - 2 ^ 64`. -/
theorem lemireTable_convs_den_emod_lt {q : ℤ} (hq1 : -342 ≤ q) (hq2 : q ≤ 308) (k : ℕ)
    (hden : ((GenContFract.of ((lemireTable q : ℚ) / 2 ^ 137)).convs k).den < 2 ^ 64) :
    (lemireTable q * ((GenContFract.of ((lemireTable q : ℚ) / 2 ^ 137)).convs k).den) %
        2 ^ 137 <
      2 ^ 137 - 2 ^ 64 := by
  rw [lemireTable_eq_natCast]
  exact (noFallbackConvergentCheck_eq_true_iff_convs (lemireTableNat q)).mp
    (checkRangeLemire_all hq1 hq2).2 k (by simpa [lemireTable_eq_natCast] using hden)

private theorem no_bad_convergent_of_check {t : ℕ}
    (hchk : noFallbackConvergentCheck t = true) :
    ¬ ∃ p' q' : ℤ,
      (∃ k : ℕ, (GenContFract.of ((t : ℚ) / 2 ^ 137)).convs k = (p' : ℚ) / q') ∧
        Int.gcd p' q' = 1 ∧ 0 < q' ∧ q' < 2 ^ 64 ∧ ((t : ℤ) * q') % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 :=
  (GenContFract.exists_pos_lt_two_pow_emod_ge_iff (t : ℤ)).not.mp
    ((noFallbackConvergentCheck_eq_true_iff t).mp hchk)

/-- No simplified continued-fraction convergent `p' / q'` of `(lemireTable q : ℚ) / 2 ^ 137`
with `0 < q' < 2 ^ 64` hits the fallback residue interval `[2 ^ 137 - 2 ^ 64, 2 ^ 137)` for any
`q ∈ [-342, 308]`. -/
theorem lemireTable_no_bad_convergent {q : ℤ} (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    ¬ ∃ p' q' : ℤ,
      (∃ k : ℕ, (GenContFract.of ((lemireTable q : ℚ) / 2 ^ 137)).convs k = (p' : ℚ) / q') ∧
        Int.gcd p' q' = 1 ∧ 0 < q' ∧ q' < 2 ^ 64 ∧
        (lemireTable q * q') % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 := by
  rw [lemireTable_eq_natCast]
  exact no_bad_convergent_of_check (checkRangeLemire_all hq1 hq2).2

/-- No simplified continued-fraction convergent `p' / q'` of
`(truncatedPowerFiveTable q : ℚ) / 2 ^ 137` with `0 < q' < 2 ^ 64` hits the fallback residue
interval `[2 ^ 137 - 2 ^ 64, 2 ^ 137)` for any `q ∈ [-342, 308] \ [-27, -1]`. -/
theorem truncatedPowerFiveTable_no_bad_convergent {q : ℤ} (hq1 : -342 ≤ q) (hq2 : q ≤ 308)
    (hq_ex : ¬ (-27 ≤ q ∧ q ≤ -1)) :
    ¬ ∃ p' q' : ℤ,
      (∃ k : ℕ,
          (GenContFract.of ((truncatedPowerFiveTable q : ℚ) / 2 ^ 137)).convs k =
            (p' : ℚ) / q') ∧
        Int.gcd p' q' = 1 ∧ 0 < q' ∧ q' < 2 ^ 64 ∧
        (truncatedPowerFiveTable q * q') % 2 ^ 137 ≥ 2 ^ 137 - 2 ^ 64 := by
  rw [truncatedPowerFiveTable_eq_natCast]
  exact no_bad_convergent_of_check (truncatedPowerFiveTableNat_check hq1 hq2 hq_ex)

/-! ### Uniform 137-Bit Modular Remainder and Bitwise Bounds -/

/-- For every `q ∈ [-342, 308]` and every `1 ≤ v < 2 ^ 64`, the 137-bit modular product satisfies
`(lemireTable q * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64`. -/
theorem lemireTable_mul_emod_lt {q v : ℤ} (hq1 : -342 ≤ q) (hq2 : q ≤ 308)
    (hv1 : 1 ≤ v) (hv2 : v < 2 ^ 64) :
    (lemireTable q * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64 := by
  rw [lemireTable_eq_natCast]
  exact emod_lt_of_noFallbackConvergentCheck (checkRangeLemire_all hq1 hq2).2 (by omega) hv2

/-- For every `q ∈ [-342, 308] \ [-27, -1]` and every `1 ≤ v < 2 ^ 64`, the 137-bit modular
product satisfies `(truncatedPowerFiveTable q * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64`. -/
theorem truncatedPowerFiveTable_mul_emod_lt {q v : ℤ} (hq1 : -342 ≤ q) (hq2 : q ≤ 308)
    (hq_ex : ¬ (-27 ≤ q ∧ q ≤ -1)) (hv1 : 1 ≤ v) (hv2 : v < 2 ^ 64) :
    (truncatedPowerFiveTable q * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64 := by
  rw [truncatedPowerFiveTable_eq_natCast]
  exact emod_lt_of_noFallbackConvergentCheck
    (truncatedPowerFiveTableNat_check hq1 hq2 hq_ex) (by omega) hv2

/-- Unconditionally on `q ∈ [-342, 308]` (including `q ∈ [-27, 55]`), the bottom 73 bits of
`truncatedProduct128 (lemireTable q) (normalizeSignificand64 w)` are never all `1` bits for any
`1 ≤ w < 2 ^ 64`. -/
theorem truncatedProduct128_lemireTable_emod_73_ne {w q : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64)
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    truncatedProduct128 (lemireTable q) (normalizeSignificand64 w) % 2 ^ 73 ≠ 2 ^ 73 - 1 :=
  truncatedProduct128_emod_two_pow_73_ne_of_emod_lt
    (lemireTable_mul_emod_lt hq1 hq2 (normalizeSignificand64_pos hw1)
      (normalizeSignificand64_lt_two_pow_64 hw1 hw2))

/-- Unconditionally on `q ∈ [-342, 308]` (including `q ∈ [-27, 55]`), the bottom 102 bits of
`truncatedProduct128 (lemireTable q) (normalizeSignificand64 w)` are never all `1` bits for any
`1 ≤ w < 2 ^ 64`. -/
theorem truncatedProduct128_lemireTable_emod_102_ne {w q : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64)
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    truncatedProduct128 (lemireTable q) (normalizeSignificand64 w) % 2 ^ 102 ≠ 2 ^ 102 - 1 :=
  truncatedProduct128_emod_two_pow_102_ne_of_emod_lt
    (lemireTable_mul_emod_lt hq1 hq2 (normalizeSignificand64_pos hw1)
      (normalizeSignificand64_lt_two_pow_64 hw1 hw2))

/-! ### Main No-Fallback Theorems -/

/-- For every 64-bit decimal significand `1 ≤ w < 2 ^ 64` and decimal exponent `q ∈ [-342, 308]`,
the 64-bit fallback condition `needsFallback64 lemireTable w q` never holds. -/
theorem not_needsFallback64_lemireTable {w q : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64)
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    ¬ needsFallback64 lemireTable w q :=
  not_needsFallback64_of_emod_lt fun _ ↦
    lemireTable_mul_emod_lt hq1 hq2 (normalizeSignificand64_pos hw1)
      (normalizeSignificand64_lt_two_pow_64 hw1 hw2)

/-- For every 64-bit decimal significand `1 ≤ w < 2 ^ 64` and decimal exponent `q ∈ [-342, 308]`,
the 32-bit fallback condition `needsFallback32 lemireTable w q` never holds. -/
theorem not_needsFallback32_lemireTable {w q : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64)
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    ¬ needsFallback32 lemireTable w q :=
  fun hfb ↦
    not_needsFallback64_lemireTable hw1 hw2 hq1 hq2 (needsFallback32_imp_needsFallback64 hfb)

/-- For all `1 ≤ w < 2 ^ 64` and `q ∈ [-342, 308]`, the fallback-checked 64-bit significand
computation with `lemireTable` agrees with the fallback-free version. -/
theorem computeSignificandWithFallback64_lemireTable {w q : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64)
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    computeSignificandWithFallback64 lemireTable w q =
      some (computeSignificandNoFallback64 lemireTable w q) :=
  computeSignificandWithFallback64_eq_some_of_not_needsFallback64
    (not_needsFallback64_lemireTable hw1 hw2 hq1 hq2)

/-- For all `1 ≤ w < 2 ^ 64` and `q ∈ [-342, 308]`, the fallback-checked 32-bit significand
computation with `lemireTable` agrees with the fallback-free version. -/
theorem computeSignificandWithFallback32_lemireTable {w q : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64)
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    computeSignificandWithFallback32 lemireTable w q =
      some (computeSignificandNoFallback32 lemireTable w q) :=
  computeSignificandWithFallback32_eq_some_of_not_needsFallback32
    (not_needsFallback32_lemireTable hw1 hw2 hq1 hq2)

/-- For every 64-bit decimal significand `1 ≤ w < 2 ^ 64` and decimal exponent `q ∈ [-342, 308]`,
the 64-bit fallback condition `needsFallback64 truncatedPowerFiveTable w q` never holds. -/
theorem not_needsFallback64_truncatedPowerFiveTable {w q : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64)
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    ¬ needsFallback64 truncatedPowerFiveTable w q :=
  not_needsFallback64_of_emod_lt fun hq_out ↦
    truncatedPowerFiveTable_mul_emod_lt hq1 hq2
      (fun hq_neg ↦ hq_out ⟨hq_neg.1, by omega⟩)
      (normalizeSignificand64_pos hw1) (normalizeSignificand64_lt_two_pow_64 hw1 hw2)

/-- For every 64-bit decimal significand `1 ≤ w < 2 ^ 64` and decimal exponent `q ∈ [-342, 308]`,
the 32-bit fallback condition `needsFallback32 truncatedPowerFiveTable w q` never holds. -/
theorem not_needsFallback32_truncatedPowerFiveTable {w q : ℤ} (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64)
    (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    ¬ needsFallback32 truncatedPowerFiveTable w q :=
  fun hfb ↦
    not_needsFallback64_truncatedPowerFiveTable hw1 hw2 hq1 hq2
      (needsFallback32_imp_needsFallback64 hfb)

/-- For all `1 ≤ w < 2 ^ 64` and `q ∈ [-342, 308]`, the fallback-checked 64-bit significand
computation with `truncatedPowerFiveTable` agrees with the fallback-free version. -/
theorem computeSignificandWithFallback64_truncatedPowerFiveTable {w q : ℤ}
    (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    computeSignificandWithFallback64 truncatedPowerFiveTable w q =
      some (computeSignificandNoFallback64 truncatedPowerFiveTable w q) :=
  computeSignificandWithFallback64_eq_some_of_not_needsFallback64
    (not_needsFallback64_truncatedPowerFiveTable hw1 hw2 hq1 hq2)

/-- For all `1 ≤ w < 2 ^ 64` and `q ∈ [-342, 308]`, the fallback-checked 32-bit significand
computation with `truncatedPowerFiveTable` agrees with the fallback-free version. -/
theorem computeSignificandWithFallback32_truncatedPowerFiveTable {w q : ℤ}
    (hw1 : 1 ≤ w) (hw2 : w < 2 ^ 64) (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    computeSignificandWithFallback32 truncatedPowerFiveTable w q =
      some (computeSignificandNoFallback32 truncatedPowerFiveTable w q) :=
  computeSignificandWithFallback32_eq_some_of_not_needsFallback32
    (not_needsFallback32_truncatedPowerFiveTable hw1 hw2 hq1 hq2)

/-! ### 19-Digit Corollaries (`1 ≤ w < 10 ^ 19`) -/

/-- For every decimal integer with at most 19 digits (`1 ≤ w < 10 ^ 19`) and exponent
`q ∈ [-342, 308]`, the 64-bit fallback condition `needsFallback64 lemireTable w q` never holds. -/
theorem not_needsFallback64_lemireTable_of_lt_ten_pow_19 {w q : ℤ}
    (hw1 : 1 ≤ w) (hw2 : w < 10 ^ 19) (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    ¬ needsFallback64 lemireTable w q :=
  not_needsFallback64_lemireTable hw1 (lt_two_pow_64_of_lt_ten_pow_19 hw2) hq1 hq2

/-- For every decimal integer with at most 19 digits (`1 ≤ w < 10 ^ 19`) and exponent
`q ∈ [-342, 308]`, the 32-bit fallback condition `needsFallback32 lemireTable w q` never holds. -/
theorem not_needsFallback32_lemireTable_of_lt_ten_pow_19 {w q : ℤ}
    (hw1 : 1 ≤ w) (hw2 : w < 10 ^ 19) (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    ¬ needsFallback32 lemireTable w q :=
  not_needsFallback32_lemireTable hw1 (lt_two_pow_64_of_lt_ten_pow_19 hw2) hq1 hq2

/-- For every decimal integer with at most 19 digits (`1 ≤ w < 10 ^ 19`) and exponent
`q ∈ [-342, 308]`, the fallback-checked 64-bit significand computation with `lemireTable` agrees
with the fallback-free version. -/
theorem computeSignificandWithFallback64_lemireTable_of_lt_ten_pow_19 {w q : ℤ}
    (hw1 : 1 ≤ w) (hw2 : w < 10 ^ 19) (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    computeSignificandWithFallback64 lemireTable w q =
      some (computeSignificandNoFallback64 lemireTable w q) :=
  computeSignificandWithFallback64_lemireTable hw1 (lt_two_pow_64_of_lt_ten_pow_19 hw2) hq1 hq2

/-- For every decimal integer with at most 19 digits (`1 ≤ w < 10 ^ 19`) and exponent
`q ∈ [-342, 308]`, the fallback-checked 32-bit significand computation with `lemireTable` agrees
with the fallback-free version. -/
theorem computeSignificandWithFallback32_lemireTable_of_lt_ten_pow_19 {w q : ℤ}
    (hw1 : 1 ≤ w) (hw2 : w < 10 ^ 19) (hq1 : -342 ≤ q) (hq2 : q ≤ 308) :
    computeSignificandWithFallback32 lemireTable w q =
      some (computeSignificandNoFallback32 lemireTable w q) :=
  computeSignificandWithFallback32_lemireTable hw1 (lt_two_pow_64_of_lt_ten_pow_19 hw2) hq1 hq2

/-! ### Intended-Domain Benchmark and Boundary Sharpness Witness -/

/-- Joint intended-domain benchmark and sharpness witness on the concrete decimal input
`(w = 314, q = 10)` and the boundary input `(w = 5, q = -1)`:
* at `(314, 10)`, `normalizeSignificand64 314 = 314 * 2 ^ 55` and neither 64-bit nor 32-bit
  parsing needs fallback;
* at `(5, -1)`, the unrounded table `truncatedPowerFiveTable (-1)` produces all-ones in the
  bottom 73 bits of the 128-bit truncated product, whereas `lemireTable (-1)` avoids all-ones,
  and `needsFallback64 truncatedPowerFiveTable 5 (-1)` still fails because `-1 ∈ [-27, 55]`. -/
theorem fastFloat_domain_benchmark :
    normalizeSignificand64 314 = 314 * 2 ^ 55 ∧
      ¬ needsFallback64 lemireTable 314 10 ∧
      ¬ needsFallback32 lemireTable 314 10 ∧
      truncatedProduct128 (truncatedPowerFiveTable (-1)) (normalizeSignificand64 5) % 2 ^ 73 =
        2 ^ 73 - 1 ∧
      truncatedProduct128 (lemireTable (-1)) (normalizeSignificand64 5) % 2 ^ 73 ≠ 2 ^ 73 - 1 ∧
      ¬ needsFallback64 truncatedPowerFiveTable 5 (-1) := by
  have hnorm314 : normalizeSignificand64 314 = 314 * 2 ^ 55 := by
    have hlog314 : Nat.log2 (314 : ℤ).natAbs = 8 := by decide
    rw [normalizeSignificand64_def, leadingZeros64_of_pos (by omega), hlog314]
    norm_num
  have hnorm5 : normalizeSignificand64 5 = 5 * 2 ^ 61 := by
    have hlog5 : Nat.log2 (5 : ℤ).natAbs = 2 := by decide
    rw [normalizeSignificand64_def, leadingZeros64_of_pos (by omega), hlog5]
    norm_num
  have htrunc5 :
      truncatedProduct128 (truncatedPowerFiveTable (-1)) (normalizeSignificand64 5) % 2 ^ 73 =
        2 ^ 73 - 1 := by
    have hlog5_1 : Nat.log2 (5 ^ (-1 : ℤ).natAbs) = 2 := by decide
    rw [hnorm5, truncatedProduct128_def, truncatedPowerFiveTable_eq_natCast,
      truncatedPowerFiveTableNat_of_neg (by omega), hlog5_1]
    norm_num
  refine ⟨hnorm314, ?_, ?_, htrunc5, ?_, ?_⟩
  · exact not_needsFallback64_lemireTable (by omega) (by omega) (by omega) (by omega)
  · exact not_needsFallback32_lemireTable (by omega) (by omega) (by omega) (by omega)
  · exact truncatedProduct128_lemireTable_emod_73_ne (by omega) (by omega) (by omega) (by omega)
  · exact not_needsFallback64_truncatedPowerFiveTable (by omega) (by omega) (by omega) (by omega)

end Papers.arxiv_2212_06644
