module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On monochromatic
   arithmetic progressions in binary words associated with pattern sequences", arXiv:2204.05287,
   https://arxiv.org/abs/2204.05287, DOI: https://doi.org/10.1016/j.tcs.2024.114815. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05287.RudinShapiroSubwords
public import Papers.arxiv_2204_05287.AdmissiblePairs

/-!
# Special Differences $2^k + 1$ and $2^k - 1$ for Rudin–Shapiro (`arxiv-2204.05287`)

Exact formulas for the maximal length $A_{\mathbf{r}}(d)$ of monochromatic arithmetic progressions
in the Rudin–Shapiro sequence `TauCeti.rudinShapiro` (equivalently `patternProgLen [true, true]`)
for the special differences $d = 2^k + 1$ and $d = 2^k - 1$ ($k \ge 1$), following Bartosz
Sobolewski, *On monochromatic arithmetic progressions in binary words associated with pattern
sequences* (`arXiv:2204.05287v2`).

We prove under standard Lean axioms:
1. **Difference $2^k + 1$** (`monoProgLen_rudinShapiro_two_pow_add_one`):
   $A_{\mathbf{r}}(2^k + 1)$ equals $5, 6, 9$ for $k = 1, 2, 3$ and $2^{k-1} + 2$ for $k \ge 4$.
2. **Difference $2^k - 1$** (`monoProgLen_rudinShapiro_two_pow_sub_one`):
   $A_{\mathbf{r}}(2^k - 1)$ equals $4, 5, 9, 10$ for $k = 1, 2, 3, 4$, $2^{k-1} + 3$ for odd
   $k \ge 5$, and $2^{k-1} + 1$ for even $k \ge 6$.

## Main declarations
- `Papers.arxiv_2204_05287.monoProgLen_rudinShapiro_two_pow_add_one`,
  `Papers.arxiv_2204_05287.patternProgLen_pair_true_two_pow_add_one`.
- `Papers.arxiv_2204_05287.monoProgLen_rudinShapiro_two_pow_sub_one`,
  `Papers.arxiv_2204_05287.patternProgLen_pair_true_two_pow_sub_one`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
- , :
  `monoProgLen_rudinShapiro_two_pow_add_one`, `patternProgLen_pair_true_two_pow_add_one`.
- , :
  `monoProgLen_rudinShapiro_two_pow_sub_one`, `patternProgLen_pair_true_two_pow_sub_one`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Fast Bitmask Prefix Verification for Small $k$ -/

private lemma rudinShapiro_three : TauCeti.rudinShapiro 3 = true := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, rudinShapiro_two_mul_add_one]
  simp

private lemma rudinShapiro_five : TauCeti.rudinShapiro 5 = false := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, rudinShapiro_two_mul_add_one]
  simp only [Nat.mod_self, zero_ne_one, ↓reduceIte]
  rw [show (2 : ℕ) = 2 * 1 by rfl, rudinShapiro_two_mul, rudinShapiro_one]

private def rsMask : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    let prev := rsMask (k + 1)
    let flip := ((1 <<< (2 ^ k)) - 1) <<< (2 ^ k)
    prev ||| ((prev ^^^ flip) <<< (2 ^ (k + 1)))

private lemma rsMask_testBit_eq_false :
    ∀ (k i : ℕ), 2 ^ k ≤ i → (rsMask k).testBit i = false
  | 0, _, _ => by simp [rsMask]
  | 1, _, _ => by simp [rsMask]
  | k + 2, i, hi => by
    have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    simp only [rsMask, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor,
      Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, ge_iff_le, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨rsMask_testBit_eq_false (k + 1) i (by omega), Or.inr ?_⟩
    have hprev := rsMask_testBit_eq_false (k + 1) (i - 2 ^ (k + 1)) (by omega)
    have hlt : ¬ (i - 2 ^ (k + 1) - 2 ^ k < 2 ^ k) := by omega
    simp [hprev, hlt]

private lemma rsMask_testBit :
    ∀ (k i : ℕ), i < 2 ^ k → (rsMask k).testBit i = TauCeti.rudinShapiro i
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this; simp [rsMask]
  | 1, i, hi => by
    interval_cases i <;> simp [rsMask]
  | k + 2, i, hi => by
    have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    rw [rsMask, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlow : i < 2 ^ (k + 1)
    · have hge : ¬ (2 ^ (k + 1) ≤ i) := by omega
      simp [hge, rsMask_testBit (k + 1) i hlow]
    · have hge : 2 ^ (k + 1) ≤ i := by omega
      have hprev_hi := rsMask_testBit_eq_false (k + 1) i hge
      set r := i - 2 ^ (k + 1)
      have hr_lt : r < 2 ^ (k + 1) := by omega
      simp only [hprev_hi, hge, decide_true, Bool.true_and, Bool.false_or, Nat.testBit_xor,
        Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, ge_iff_le]
      rw [rsMask_testBit (k + 1) r hr_lt]
      have hi_eq : i = 2 ^ (k + 1) * 1 + r := by omega
      rw [hi_eq, rudinShapiro_two_pow_mul_add (by omega) hr_lt]
      simp only [Nat.add_sub_cancel, rudinShapiro_one, rudinShapiroOdd_def, mul_one,
        show (2 : ℕ) + 1 = 3 by rfl, rudinShapiro_three]
      by_cases hhalf : r < 2 ^ k
      · have hnot : ¬ (2 ^ k ≤ r) := by omega
        simp [hhalf, hnot]
      · have hle : 2 ^ k ≤ r := by omega
        have hlt : r - 2 ^ k < 2 ^ k := by omega
        simp [hhalf, hle, hlt]

private def rsMask14 : ℕ := rsMask 14

private lemma rsMask14_testBit {i : ℕ} (hi : i < 16384) :
    rsMask14.testBit i = TauCeti.rudinShapiro i :=
  rsMask_testBit 14 i (by simpa using hi)

private def orShifts (m d : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => m ||| orShifts (m >>> d) d len

private lemma testBit_orShifts (d : ℕ) :
    ∀ (len m i : ℕ),
      (orShifts m d len).testBit i = true ↔ ∃ j < len, m.testBit (i + j * d) = true
  | 0, m, i => by simp [orShifts]
  | len + 1, m, i => by
    rw [orShifts, Nat.testBit_or, Bool.or_eq_true, testBit_orShifts d len (m >>> d) i]
    constructor
    · rintro (h0 | ⟨j, hj, hbit⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using h0⟩
      · rw [Nat.testBit_shiftRight] at hbit
        exact ⟨j + 1, Nat.succ_lt_succ hj, by
          simpa [show i + (j + 1) * d = d + (i + j * d) by ring] using hbit⟩
    · rintro ⟨j, hj, hbit⟩
      cases j with
      | zero => exact Or.inl (by simpa using hbit)
      | succ j' =>
        refine Or.inr ⟨j', Nat.lt_of_succ_lt_succ hj, ?_⟩
        rw [Nat.testBit_shiftRight]
        simpa [show d + (i + j' * d) = i + (j' + 1) * d by ring] using hbit

private def noAllFalseAPMask (d len limit : ℕ) : Bool :=
  let mask := (1 <<< limit) - 1
  (orShifts rsMask14 d len &&& mask) == mask

private lemma monoProgLen_rudinShapiro_le_of_prefix_mask {d L t : ℕ}
    (ht : 1 ≤ t) (hlen : L * d + 1 ≤ 2 ^ t + 1) (hpref : 7 * 2 ^ (t + 1) ≤ 16384)
    (hchk : noAllFalseAPMask d (L + 1) (7 * 2 ^ (t + 1) - L * d) = true) :
    monoProgLen TauCeti.rudinShapiro d ≤ (L : ℕ∞) := by
  rw [monoProgLen_rudinShapiro_le_natCast_iff]
  intro n hn0
  by_contra! hgt
  have hle : ((L + 1 : ℕ) : ℕ∞) ≤ monoProgLenFrom TauCeti.rudinShapiro n d := by
    cases hx : monoProgLenFrom TauCeti.rudinShapiro n d with
    | top => simp
    | coe M => rw [hx] at hgt; exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hgt)
  have hall := natCast_le_monoProgLenFrom_iff.mp hle
  let w : List Bool := InfiniteWord.infSlice TauCeti.rudinShapiro n (L * d + 1)
  have hw_len : w.length = L * d + 1 := InfiniteWord.length_infSlice _ _ _
  obtain ⟨j, hj_le, -, hj_eq⟩ := exists_prefix_occurrence_rudinShapiro ht
    (by rw [hw_len]; exact hlen) (by rw [hw_len])
  rw [hw_len] at hj_le hj_eq
  let limit : ℕ := 7 * 2 ^ (t + 1) - L * d
  have hj_lt : j < limit := by dsimp [limit]; omega
  have heq_mask : orShifts rsMask14 d (L + 1) &&& ((1 <<< limit) - 1) = (1 <<< limit) - 1 :=
    beq_iff_eq.mp hchk
  have hbit := congrArg (fun x ↦ x.testBit j) heq_mask
  simp only [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, hj_lt,
    decide_true, Bool.and_true] at hbit
  obtain ⟨i, hi_lt, htrue⟩ := (testBit_orShifts d (L + 1) rsMask14 j).mp hbit
  have hid_le : i * d ≤ L * d := Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp hi_lt)
  have hbound : j + i * d < 16384 := by omega
  rw [rsMask14_testBit hbound] at htrue
  have hid_lt : i * d < L * d + 1 := by omega
  have hget := congrArg (fun u ↦ u[i * d]?) hj_eq
  rw [List.getElem?_eq_getElem (by rw [InfiniteWord.length_infSlice]; exact hid_lt),
    List.getElem?_eq_getElem (by rw [InfiniteWord.length_infSlice]; exact hid_lt),
    InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, Option.some.injEq] at hget
  have hfalse : TauCeti.rudinShapiro (n + i * d) = false := (hall i hi_lt).trans hn0
  rw [hget, hfalse] at htrue
  exact Bool.false_ne_true htrue

private def isMonoAPMask (c : Bool) (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, cur =>
    if rsMask14.testBit cur == c then isMonoAPMask c d len (cur + d) else false

private lemma isMonoAPMask_sound {c : Bool} {d : ℕ} :
    ∀ {len cur : ℕ}, isMonoAPMask c d len cur = true → cur + (len - 1) * d < 16384 →
      ∀ j < len, TauCeti.rudinShapiro (cur + j * d) = c
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | len + 1, cur, h, hlt, j, hj => by
    rw [isMonoAPMask] at h
    cases hcur : (rsMask14.testBit cur == c) with
    | false => simp [hcur] at h
    | true =>
      simp only [hcur, ↓reduceIte] at h
      have hcur_eq : TauCeti.rudinShapiro cur = c := by
        rw [← rsMask14_testBit (by omega)]
        exact beq_iff_eq.mp hcur
      cases j with
      | zero => simpa using hcur_eq
      | succ j' =>
        have hlt' : cur + d + (len - 1) * d < 16384 := by
          cases len with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel] at hlt ⊢
            have : cur + d + m * d = cur + (m + 1) * d := by ring
            omega
        simpa [show cur + (j' + 1) * d = cur + d + j' * d by ring] using
          isMonoAPMask_sound h hlt' j' (Nat.lt_of_succ_lt_succ hj)

private lemma natCast_le_monoProgLen_of_isMonoAP {d len n : ℕ} (hlen : 1 ≤ len)
    (h : isMonoAPMask (rsMask14.testBit n) d len n = true)
    (hbound : n + (len - 1) * d < 16384) :
    (len : ℕ∞) ≤ monoProgLen TauCeti.rudinShapiro d := by
  have hall := isMonoAPMask_sound h hbound
  have h0 : TauCeti.rudinShapiro n = rsMask14.testBit n := by simpa using hall 0 (by omega)
  refine (natCast_le_monoProgLenFrom_iff.mpr fun i hi ↦ ?_).trans
    (monoProgLenFrom_le_monoProgLen _ n d)
  rw [hall i hi, h0]

/-! ### 2. Dyadic Rudin–Shapiro Identities and Endpoint Contrasts -/

private lemma rudinShapiro_two_pow_mul (a m : ℕ) :
    TauCeti.rudinShapiro (2 ^ a * m) = TauCeti.rudinShapiro m := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, rudinShapiro_two_mul, ih]

private lemma rudinShapiro_two_pow (a : ℕ) : TauCeti.rudinShapiro (2 ^ a) = false := by
  have h := rudinShapiro_two_pow_mul a 1
  simpa only [mul_one, rudinShapiro_one] using h

private lemma rudinShapiro_two_pow_sub_one {a : ℕ} (ha : 1 ≤ a) :
    TauCeti.rudinShapiro (2 ^ a - 1) = decide ((a - 1) % 2 = 1) := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have hpow : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2 : 2 ^ (a + 1) - 1 = 2 * (2 ^ a - 1) + 1 := by rw [pow_succ']; omega
    have hodd : (2 ^ a - 1) % 2 = 1 := by
      have hdiv2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      omega
    rw [h2, rudinShapiro_two_mul_add_one]
    simp only [hodd, ↓reduceIte, ih, Nat.add_sub_cancel]
    have hpar : (a - 1) % 2 = 0 ∨ (a - 1) % 2 = 1 := by omega
    rcases hpar with h | h
    · have ha1 : a % 2 = 1 := by omega
      simp [h, ha1]
    · have ha0 : a % 2 = 0 := by omega
      simp [h, ha0]

private lemma rudinShapiro_two_pow_mul_add_of_lt {a m b : ℕ} (ha : 1 ≤ a) (hb : b < 2 ^ (a - 1)) :
    TauCeti.rudinShapiro (2 ^ a * m + b) =
      bne (TauCeti.rudinShapiro m) (TauCeti.rudinShapiro b) := by
  have hb' : b < 2 ^ a := hb.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.sub_le a 1))
  rw [rudinShapiro_two_pow_mul_add ha hb']
  simp only [hb, ↓reduceIte]

private lemma rudinShapiro_two_pow_mul_add_of_ge {a m b : ℕ} (ha : 1 ≤ a)
    (hb1 : 2 ^ (a - 1) ≤ b) (hb2 : b < 2 ^ a) :
    TauCeti.rudinShapiro (2 ^ a * m + b) = bne (rudinShapiroOdd m) (TauCeti.rudinShapiro b) := by
  rw [rudinShapiro_two_pow_mul_add ha hb2]
  simp only [not_lt.mpr hb1, ↓reduceIte]

private lemma eq_of_bne_eq_false {a b : Bool} (h : bne a b = false) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma pow_two_split {k : ℕ} (hk : 2 ≤ k) :
    2 ^ k = 4 * 2 ^ (k - 2) ∧ 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
  have h1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  omega

/-- Forward endpoint contrast for step $2^k + 1$ in the first quarter. -/
private lemma rudinShapiro_add_one_caseI_ne {k : ℕ} (hk : 4 ≤ k) (j : ℕ) :
    TauCeti.rudinShapiro (2 ^ (2 * k) * j + 2 ^ (2 * k - 1) + 2 ^ (k - 1)) ≠
      TauCeti.rudinShapiro (2 ^ (2 * k) * j + 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) + 1) := by
  have h2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have h2k1 : 2 ^ (2 * k - 1) = 2 ^ k * 2 ^ (k - 1) := by
    rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
  have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hkm1_ge : 8 ≤ 2 ^ (k - 1) := by
    have : 2 ^ 3 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    simpa using this
  have hA_lt : 2 ^ (2 * k - 1) + 2 ^ (k - 1) < 2 ^ (2 * k) := by nlinarith
  have hB_lt : 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) + 1 < 2 ^ (2 * k) := by nlinarith
  have hA : TauCeti.rudinShapiro (2 ^ (2 * k) * j + 2 ^ (2 * k - 1) + 2 ^ (k - 1)) =
      rudinShapiroOdd j := by
    rw [add_assoc, rudinShapiro_two_pow_mul_add_of_ge (by omega) (by omega) hA_lt]
    have hbA : 2 ^ (2 * k - 1) + 2 ^ (k - 1) = 2 ^ (k + 1) * 2 ^ (k - 2) + 2 ^ (k - 1) := by
      rw [← pow_add, show k + 1 + (k - 2) = 2 * k - 1 by omega]
    rw [hbA, rudinShapiro_two_pow_mul_add_of_lt (by omega)
        (by simp only [Nat.add_sub_cancel]; omega),
      rudinShapiro_two_pow, rudinShapiro_two_pow]
    simp
  have hB : TauCeti.rudinShapiro
      (2 ^ (2 * k) * j + 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) + 1) = !rudinShapiroOdd j := by
    rw [show 2 ^ (2 * k) * j + 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) + 1 =
        2 ^ (2 * k) * j + (2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) + 1) by ring,
      rudinShapiro_two_pow_mul_add_of_ge (by omega) (by omega) hB_lt]
    have hbB : 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) + 1 =
        2 ^ (k - 1) * (2 ^ k + 3) + 1 := by nlinarith
    have h1_lt : 1 < 2 ^ (k - 1 - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (k - 1 - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      omega
    have h3_lt : 3 < 2 ^ (k - 1) := by omega
    rw [hbB, rudinShapiro_two_pow_mul_add_of_lt (by omega) h1_lt, rudinShapiro_one,
      show 2 ^ k + 3 = 2 ^ k * 1 + 3 by ring,
      rudinShapiro_two_pow_mul_add_of_lt (by omega) h3_lt, rudinShapiro_one, rudinShapiro_three]
    cases rudinShapiroOdd j <;> rfl
  rw [hA, hB]
  cases rudinShapiroOdd j <;> decide

/-- Backward endpoint contrast for step $2^k + 1$ in the fourth quarter. -/
private lemma rudinShapiro_add_one_caseIV_ne {k : ℕ} (hk : 4 ≤ k) (j' : ℕ) :
    TauCeti.rudinShapiro (2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ k - 1)) ≠
      TauCeti.rudinShapiro (2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ (k + 1) - 2)) := by
  have h2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have h2k1 : 2 ^ (2 * k - 1) = 2 ^ k * 2 ^ (k - 1) := by
    rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
  have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hkm1_pow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hkm2_ge : 4 ≤ 2 ^ (k - 2) := by
    have : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    simpa using this
  have hbound : 2 ^ (k + 1) + 2 < 2 ^ (2 * k - 1) := by nlinarith
  have hA_lo : 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) - 2 ^ k - 1 := by omega
  have hA_hi : 2 ^ (2 * k) - 2 ^ k - 1 < 2 ^ (2 * k) := by omega
  have hB_lo : 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) - 2 ^ (k + 1) - 2 := by omega
  have hB_hi : 2 ^ (2 * k) - 2 ^ (k + 1) - 2 < 2 ^ (2 * k) := by omega
  have hA : TauCeti.rudinShapiro (2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ k - 1)) =
      !rudinShapiroOdd j' := by
    rw [rudinShapiro_two_pow_mul_add_of_ge (by omega) hA_lo hA_hi]
    have hmul : 2 ^ (k + 1) * (2 ^ (k - 1) - 1) + 2 ^ (k + 1) = 2 ^ (2 * k) := by
      have : 2 ^ (k + 1) * 2 ^ (k - 1) = 2 ^ (2 * k) := by
        rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega]
      rw [← this, ← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hbA : 2 ^ (2 * k) - 2 ^ k - 1 = 2 ^ (k + 1) * (2 ^ (k - 1) - 1) + (2 ^ k - 1) := by omega
    rw [hbA, rudinShapiro_two_pow_mul_add_of_lt (by omega)
        (by simp only [Nat.add_sub_cancel]; omega),
      rudinShapiro_two_pow_sub_one (by omega), rudinShapiro_two_pow_sub_one (by omega)]
    cases h1 : decide ((k - 1 - 1) % 2 = 1) <;> cases h2 : decide ((k - 1) % 2 = 1)
    · exfalso; simp only [decide_eq_false_iff_not] at h1 h2; omega
    · cases rudinShapiroOdd j' <;> rfl
    · cases rudinShapiroOdd j' <;> rfl
    · exfalso; simp only [decide_eq_true_eq] at h1 h2; omega
  have hB : TauCeti.rudinShapiro (2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ (k + 1) - 2)) =
      rudinShapiroOdd j' := by
    rw [rudinShapiro_two_pow_mul_add_of_ge (by omega) hB_lo hB_hi]
    have hbB1 : 2 ^ (2 * k) - 2 ^ (k + 1) - 2 = 2 * (2 ^ (2 * k - 1) - 2 ^ k - 1) := by omega
    have hmul : 2 ^ (k + 1) * (2 ^ (k - 2) - 1) + 2 ^ (k + 1) = 2 ^ (2 * k - 1) := by
      have : 2 ^ (k + 1) * 2 ^ (k - 2) = 2 ^ (2 * k - 1) := by
        rw [← pow_add, show k + 1 + (k - 2) = 2 * k - 1 by omega]
      rw [← this, ← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hbB2 : 2 ^ (2 * k - 1) - 2 ^ k - 1 =
        2 ^ (k + 1) * (2 ^ (k - 2) - 1) + (2 ^ k - 1) := by omega
    rw [hbB1, rudinShapiro_two_mul, hbB2,
      rudinShapiro_two_pow_mul_add_of_lt (by omega)
        (by simp only [Nat.add_sub_cancel]; omega),
      rudinShapiro_two_pow_sub_one (by omega), rudinShapiro_two_pow_sub_one (by omega)]
    have hpar : (k - 2 - 1) % 2 = (k - 1) % 2 := by omega
    rw [hpar]
    simp
  rw [hA, hB]
  cases rudinShapiroOdd j' <;> decide

/-- Value of `TauCeti.rudinShapiro` at the upper endpoint for step $2^k - 1$. -/
private lemma rudinShapiro_sub_one_upper_A {k : ℕ} (hk : 4 ≤ k) (q : ℕ) :
    TauCeti.rudinShapiro (2 ^ (2 * k) * q + (2 ^ (2 * k - 1) + 2 ^ (k - 1) - 1)) =
      bne (rudinShapiroOdd q) (decide ((k - 2) % 2 = 1)) := by
  have h2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have h2k1 : 2 ^ (2 * k - 1) = 2 ^ k * 2 ^ (k - 1) := by
    rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
  have hkm1_ge : 8 ≤ 2 ^ (k - 1) := by
    have : 2 ^ 3 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    simpa using this
  have hlo : 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k - 1) + 2 ^ (k - 1) - 1 := by omega
  have hhi : 2 ^ (2 * k - 1) + 2 ^ (k - 1) - 1 < 2 ^ (2 * k) := by
    have : 2 ^ (k - 1) < 2 ^ (2 * k - 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    omega
  rw [rudinShapiro_two_pow_mul_add_of_ge (by omega) hlo hhi]
  have hbA : 2 ^ (2 * k - 1) + 2 ^ (k - 1) - 1 = 2 ^ k * 2 ^ (k - 1) + (2 ^ (k - 1) - 1) := by
    omega
  rw [hbA, rudinShapiro_two_pow_mul_add_of_lt (by omega) (by omega),
    rudinShapiro_two_pow, rudinShapiro_two_pow_sub_one (by omega),
    show k - 1 - 1 = k - 2 by omega]
  simp

/-- Forward endpoint contrast for step $2^k - 1$ in the outer quarters. -/
private lemma rudinShapiro_sub_one_upper_ne {k : ℕ} (hk : 4 ≤ k) (q : ℕ) :
    TauCeti.rudinShapiro (2 ^ (2 * k) * q + (2 ^ (2 * k - 1) + 2 ^ (k - 1) - 1)) ≠
      TauCeti.rudinShapiro (2 ^ (2 * k) * q + (2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) - 2)) := by
  have h2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have h2k1 : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * k - 2) := by
    conv_lhs => rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ']
  have h2k2 : 2 ^ (2 * k - 2) = 2 ^ (k - 1) * 2 ^ (k - 1) := by
    rw [← pow_add, show k - 1 + (k - 1) = 2 * k - 2 by omega]
  have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hkm1_pow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hkm2_ge : 4 ≤ 2 ^ (k - 2) := by
    have : 2 ^ 2 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    simpa using this
  have hbound : 2 ^ k + 2 ^ (k - 1) < 2 ^ (2 * k - 1) := by nlinarith
  have hB_lo : 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) - 2 := by omega
  have hB_hi : 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) - 2 < 2 ^ (2 * k) := by omega
  have hB : TauCeti.rudinShapiro
      (2 ^ (2 * k) * q + (2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) - 2)) =
      bne (rudinShapiroOdd q) (decide ((k - 3) % 2 = 1)) := by
    rw [rudinShapiro_two_pow_mul_add_of_ge (by omega) hB_lo hB_hi]
    have hbB1 : 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) - 2 =
        2 * (2 ^ (2 * k - 2) + 2 ^ (k - 1) + 2 ^ (k - 2) - 1) := by omega
    have hmul : 2 ^ (k - 1) * (2 ^ (k - 1) + 1) = 2 ^ (2 * k - 2) + 2 ^ (k - 1) := by
      rw [mul_add_one, h2k2]
    have hbB2 : 2 ^ (2 * k - 2) + 2 ^ (k - 1) + 2 ^ (k - 2) - 1 =
        2 ^ (k - 1) * (2 ^ (k - 1) + 1) + (2 ^ (k - 2) - 1) := by omega
    rw [hbB1, rudinShapiro_two_mul, hbB2,
      rudinShapiro_two_pow_mul_add_of_lt (by omega)
        (by rw [show k - 1 - 1 = k - 2 by omega]; omega),
      show 2 ^ (k - 1) + 1 = 2 ^ (k - 1) * 1 + 1 by ring,
      rudinShapiro_two_pow_mul_add_of_lt (by omega)
        (by rw [show k - 1 - 1 = k - 2 by omega]; omega),
      rudinShapiro_one, rudinShapiro_two_pow_sub_one (by omega),
      show k - 2 - 1 = k - 3 by omega]
    simp
  rw [rudinShapiro_sub_one_upper_A hk q, hB]
  intro heq
  have hdec : decide ((k - 2) % 2 = 1) = decide ((k - 3) % 2 = 1) := by
    cases rudinShapiroOdd q <;> simp_all
  have hiff := decide_eq_decide.mp hdec
  omega

/-- Backward endpoint contrast for step $2^k - 1$ in the first quarter. -/
private lemma rudinShapiro_sub_one_back_ne {k : ℕ} (hk : 4 ≤ k) (j' : ℕ) :
    TauCeti.rudinShapiro (2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ k + 1)) ≠
      TauCeti.rudinShapiro (2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ (k + 1) + 2)) := by
  have h2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have h2k1 : 2 ^ (2 * k - 1) = 2 ^ k * 2 ^ (k - 1) := by
    rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
  have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hkm1_ge : 8 ≤ 2 ^ (k - 1) := by
    have : 2 ^ 3 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    simpa using this
  have hbound : 2 ^ (k + 1) < 2 ^ (2 * k - 1) := by nlinarith
  have hA_lo : 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) - 2 ^ k + 1 := by omega
  have hA_hi : 2 ^ (2 * k) - 2 ^ k + 1 < 2 ^ (2 * k) := by omega
  have hB_lo : 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) - 2 ^ (k + 1) + 2 := by omega
  have hB_hi : 2 ^ (2 * k) - 2 ^ (k + 1) + 2 < 2 ^ (2 * k) := by omega
  have hA : TauCeti.rudinShapiro (2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ k + 1)) =
      bne (rudinShapiroOdd j') (decide ((k - 1) % 2 = 1)) := by
    rw [rudinShapiro_two_pow_mul_add_of_ge (by omega) hA_lo hA_hi]
    have hmul : 2 ^ k * (2 ^ k - 1) + 2 ^ k = 2 ^ (2 * k) := by
      have : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
      rw [← this, ← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hbA : 2 ^ (2 * k) - 2 ^ k + 1 = 2 ^ k * (2 ^ k - 1) + 1 := by omega
    rw [hbA, rudinShapiro_two_pow_mul_add_of_lt (by omega) (by omega),
      rudinShapiro_one, rudinShapiro_two_pow_sub_one (by omega)]
    simp
  have hB : TauCeti.rudinShapiro (2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ (k + 1) + 2)) =
      bne (rudinShapiroOdd j') (decide ((k - 2) % 2 = 1)) := by
    rw [rudinShapiro_two_pow_mul_add_of_ge (by omega) hB_lo hB_hi]
    have hbB1 : 2 ^ (2 * k) - 2 ^ (k + 1) + 2 = 2 * (2 ^ (2 * k - 1) - 2 ^ k + 1) := by omega
    have hmul : 2 ^ k * (2 ^ (k - 1) - 1) + 2 ^ k = 2 ^ (2 * k - 1) := by
      rw [h2k1, ← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hbB2 : 2 ^ (2 * k - 1) - 2 ^ k + 1 = 2 ^ k * (2 ^ (k - 1) - 1) + 1 := by omega
    rw [hbB1, rudinShapiro_two_mul, hbB2,
      rudinShapiro_two_pow_mul_add_of_lt (by omega) (by omega),
      rudinShapiro_one, rudinShapiro_two_pow_sub_one (by omega),
      show k - 1 - 1 = k - 2 by omega]
    simp
  rw [hA, hB]
  intro heq
  have hdec : decide ((k - 1) % 2 = 1) = decide ((k - 2) % 2 = 1) := by
    cases rudinShapiroOdd j' <;> simp_all
  have hiff := decide_eq_decide.mp hdec
  omega

/-! ### 3. Difference $2^k + 1$: $A_{\mathbf{r}}(2^k + 1)$ -/

private lemma monoProgLen_rudinShapiro_3 : monoProgLen TauCeti.rudinShapiro 3 = 5 :=
  le_antisymm
    (monoProgLen_rudinShapiro_le_of_prefix_mask (t := 4)
      (by decide) (by decide) (by decide) (by decide))
    (natCast_le_monoProgLen_of_isMonoAP (n := 28) (by decide) (by decide) (by decide))

private lemma monoProgLen_rudinShapiro_5 : monoProgLen TauCeti.rudinShapiro 5 = 6 :=
  le_antisymm
    (monoProgLen_rudinShapiro_le_of_prefix_mask (t := 5)
      (by decide) (by decide) (by decide) (by decide))
    (natCast_le_monoProgLen_of_isMonoAP (n := 31) (by decide) (by decide) (by decide))

private lemma monoProgLen_rudinShapiro_9 : monoProgLen TauCeti.rudinShapiro 9 = 9 :=
  le_antisymm
    (monoProgLen_rudinShapiro_le_of_prefix_mask (t := 7)
      (by decide) (by decide) (by decide) (by decide))
    (natCast_le_monoProgLen_of_isMonoAP (n := 43) (by decide) (by decide) (by decide))

private lemma monoProgLen_rudinShapiro_17 : monoProgLen TauCeti.rudinShapiro 17 = 10 :=
  le_antisymm
    (monoProgLen_rudinShapiro_le_of_prefix_mask (t := 8)
      (by decide) (by decide) (by decide) (by decide))
    (natCast_le_monoProgLen_of_isMonoAP (n := 495) (by decide) (by decide) (by decide))

private lemma monoProgLen_rudinShapiro_33 : monoProgLen TauCeti.rudinShapiro 33 = 18 :=
  le_antisymm
    (monoProgLen_rudinShapiro_le_of_prefix_mask (t := 10)
      (by decide) (by decide) (by decide) (by decide))
    (natCast_le_monoProgLen_of_isMonoAP (n := 980) (by decide) (by decide) (by decide))

private lemma le_monoProgLen_rudinShapiro_two_pow_add_one {k : ℕ} (hk : 6 ≤ k) :
    ((2 ^ (k - 1) + 2 : ℕ) : ℕ∞) ≤ monoProgLen TauCeti.rudinShapiro (2 ^ k + 1) := by
  let d : ℕ := 2 ^ k + 1
  let n : ℕ := 2 ^ (2 * k + 1) - 2 ^ k - 1
  have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h2k1 : 2 ^ (2 * k + 1) = 2 ^ (k + 1) * 2 ^ k := by
    rw [← pow_add, show k + 1 + k = 2 * k + 1 by omega]
  have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hk_ge : 64 ≤ 2 ^ k := by
    have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hk
    simpa using this
  have hmul : 2 ^ (k + 1) * (2 ^ k - 1) + 2 ^ (k + 1) = 2 ^ (2 * k + 1) := by
    rw [h2k1, ← mul_add_one, Nat.sub_add_cancel (by omega)]
  have hn0 : TauCeti.rudinShapiro n = false := by
    have hn_eq : n = 2 ^ (k + 1) * (2 ^ k - 1) + (2 ^ k - 1) := by dsimp [n]; omega
    rw [hn_eq, rudinShapiro_two_pow_mul_add_of_lt (by omega)
      (by simp only [Nat.add_sub_cancel]; omega)]
    simp
  refine (natCast_le_monoProgLenFrom_iff.mpr fun i hi ↦ ?_).trans
    (monoProgLenFrom_le_monoProgLen _ n d)
  rw [hn0]
  cases i with
  | zero => simpa using hn0
  | succ j =>
    have hnd : n + (j + 1) * d = 2 ^ k * (2 ^ (k + 1) + j) + j := by
      dsimp [n, d]
      have hsub : 2 ^ (2 * k + 1) - 2 ^ k - 1 + (2 ^ k + 1) = 2 ^ (2 * k + 1) := by omega
      calc 2 ^ (2 * k + 1) - 2 ^ k - 1 + (j + 1) * (2 ^ k + 1)
          = (2 ^ (2 * k + 1) - 2 ^ k - 1 + (2 ^ k + 1)) + j * (2 ^ k + 1) := by ring
        _ = 2 ^ (2 * k + 1) + j * (2 ^ k + 1) := by rw [hsub]
        _ = 2 ^ k * (2 ^ (k + 1) + j) + j := by rw [h2k1]; ring
    rw [hnd]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Nat.lt_of_succ_lt_succ hi)) with hj | rfl
    · rw [rudinShapiro_two_pow_mul_add_of_lt (by omega) hj,
        show 2 ^ (k + 1) + j = 2 ^ (k + 1) * 1 + j by ring,
        rudinShapiro_two_pow_mul_add_of_lt (by omega)
          (by simp only [Nat.add_sub_cancel]; omega),
        rudinShapiro_one]
      simp
    · rw [rudinShapiro_two_pow_mul_add_of_ge (by omega) le_rfl (by omega),
        rudinShapiro_two_pow, rudinShapiroOdd_def]
      have h5 : 2 * (2 ^ (k + 1) + 2 ^ (k - 1)) + 1 = 2 ^ k * 5 + 1 := by omega
      rw [h5, rudinShapiro_two_pow_mul_add_of_lt (by omega) (by omega), rudinShapiro_one,
        rudinShapiro_five]
      rfl

private lemma rudinShapiro_add_one_caseI_mod {k n : ℕ} (hk : 6 ≤ k)
    (hn0 : TauCeti.rudinShapiro n = false) (hl : n % 2 ^ k < 2 ^ (k - 2))
    (hlong : ((2 ^ (k - 2) + 1 : ℕ) : ℕ∞) ≤ monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1)) :
    (n / 2 ^ k) % 2 ^ k = n % 2 ^ k := by
  let m : ℕ := n / 2 ^ k
  let l : ℕ := n % 2 ^ k
  have hsplit := pow_two_split (k := k) (by omega)
  have hall := natCast_le_monoProgLenFrom_iff.mp hlong
  have heq : ∀ i < 2 ^ (k - 2) + 1, TauCeti.rudinShapiro (m + i) = TauCeti.rudinShapiro (l + i) :=
    fun i hi ↦ by
      have hni : n + i * (2 ^ k + 1) = 2 ^ k * (m + i) + (l + i) := by
        have hdm : 2 ^ k * m + l = n := Nat.div_add_mod n (2 ^ k)
        linarith
      have hr := (hall i hi).trans hn0
      rw [hni, rudinShapiro_two_pow_mul_add_of_lt (by omega) (by omega)] at hr
      exact eq_of_bne_eq_false hr
  let L : ℕ := 2 ^ (k - 2) + 1
  let w : List Bool := InfiniteWord.infSlice TauCeti.rudinShapiro l L
  have hw_len : w.length = L := InfiniteWord.length_infSlice _ _ _
  have hm_slice : InfiniteWord.infSlice TauCeti.rudinShapiro m w.length = w := by
    rw [hw_len]
    refine List.ext_getElem (by simp [w]) fun i hi _ ↦ ?_
    simp only [InfiniteWord.length_infSlice] at hi
    simp only [w, InfiniteWord.getElem_infSlice]
    exact heq i hi
  have hmod := rudinShapiro_pos_mod_eq_of_aligned_subword (t := k - 2) (by omega)
    (by rw [hw_len])
    ⟨0, l, by rw [hw_len, show k - 2 + 1 = k - 1 by omega]; omega, by
      rw [hw_len, mul_zero, zero_add]⟩
    hm_slice (by rw [hw_len])
  rw [show k - 2 + 2 = k by omega] at hmod
  rw [hmod, Nat.mod_eq_of_lt (by omega)]

private lemma monoProgLenFrom_add_one_caseI {k n : ℕ} (hk : 6 ≤ k)
    (hn0 : TauCeti.rudinShapiro n = false) (hl : n % 2 ^ k < 2 ^ (k - 2)) :
    monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1) ≤ ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞) := by
  have hsplit := pow_two_split (k := k) (by omega)
  by_cases hshort : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1) ≤ ((2 ^ (k - 2) : ℕ) : ℕ∞)
  · exact hshort.trans (by exact_mod_cast (by omega : 2 ^ (k - 2) ≤ 2 ^ (k - 1) + 1))
  · have hlong : ((2 ^ (k - 2) + 1 : ℕ) : ℕ∞) ≤
        monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1) := by
      cases hx : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1) with
      | top => simp
      | coe M =>
        rw [hx] at hshort
        exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp (not_le.mp hshort))
    have hmod := rudinShapiro_add_one_caseI_mod hk hn0 hl hlong
    let m : ℕ := n / 2 ^ k
    let l : ℕ := n % 2 ^ k
    let j : ℕ := m / 2 ^ k
    have hm_eq : m = 2 ^ k * j + l := by
      have hdiv := (Nat.div_add_mod m (2 ^ k)).symm
      change m = 2 ^ k * j + m % 2 ^ k at hdiv
      rw [hdiv, show m % 2 ^ k = l from hmod]
    have hn_eq : n = 2 ^ (2 * k) * j + l * (2 ^ k + 1) := by
      have hdm : 2 ^ k * m + l = n := Nat.div_add_mod n (2 ^ k)
      have h2k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
      calc n = 2 ^ k * m + l := hdm.symm
        _ = 2 ^ k * (2 ^ k * j + l) + l := by rw [hm_eq]
        _ = (2 ^ k * 2 ^ k) * j + l * (2 ^ k + 1) := by ring
        _ = 2 ^ (2 * k) * j + l * (2 ^ k + 1) := by rw [h2k]
    have h2k1 : 2 ^ (2 * k - 1) = 2 ^ k * 2 ^ (k - 1) := by
      rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
    let i₁ : ℕ := 2 ^ (k - 1) - l
    let i₂ : ℕ := 2 ^ (k - 1) - l + 1
    have hA : n + i₁ * (2 ^ k + 1) = 2 ^ (2 * k) * j + 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
      rw [hn_eq]
      have hli : l + i₁ = 2 ^ (k - 1) := by omega
      calc 2 ^ (2 * k) * j + l * (2 ^ k + 1) + i₁ * (2 ^ k + 1)
          = 2 ^ (2 * k) * j + (l + i₁) * (2 ^ k + 1) := by ring
        _ = 2 ^ (2 * k) * j + 2 ^ (k - 1) * (2 ^ k + 1) := by rw [hli]
        _ = 2 ^ (2 * k) * j + 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by rw [h2k1]; ring
    have hB : n + i₂ * (2 ^ k + 1) =
        2 ^ (2 * k) * j + 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) + 1 := by
      have : n + i₂ * (2 ^ k + 1) = n + i₁ * (2 ^ k + 1) + (2 ^ k + 1) := by dsimp [i₂]; ring
      rw [this, hA]; ring
    have hne : TauCeti.rudinShapiro (n + i₁ * (2 ^ k + 1)) ≠
        TauCeti.rudinShapiro (n + i₂ * (2 ^ k + 1)) := by
      rw [hA, hB]; exact rudinShapiro_add_one_caseI_ne (by omega) j
    by_cases h1 : TauCeti.rudinShapiro (n + i₁ * (2 ^ k + 1)) = TauCeti.rudinShapiro n
    · rw [monoProgLenFrom_le_natCast_iff]
      exact ⟨i₂, by omega, by omega, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · rw [monoProgLenFrom_le_natCast_iff]
      exact ⟨i₁, by omega, by omega, h1⟩

private lemma monoProgLenFrom_add_one_caseIII {k n : ℕ} (hk : 6 ≤ k)
    (hn0 : TauCeti.rudinShapiro n = false)
    (hl1 : 2 ^ (k - 1) ≤ n % 2 ^ k) (hl2 : n % 2 ^ k < 3 * 2 ^ (k - 2)) :
    monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1) ≤ (14 : ℕ∞) := by
  have hsplit := pow_two_split (k := k) (by omega)
  have hkm2 : 16 ≤ 2 ^ (k - 2) := by
    have : 2 ^ 4 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    simpa using this
  by_contra! hgt
  have h15 : (15 : ℕ∞) ≤ monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1) := by
    cases hx : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1) with
    | top => simp
    | coe M => rw [hx] at hgt; exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hgt)
  have hall := natCast_le_monoProgLenFrom_iff.mp h15
  let m : ℕ := n / 2 ^ k
  let l : ℕ := n % 2 ^ k
  have heq : ∀ i < 15, rudinShapiroOdd (m + i) = TauCeti.rudinShapiro (l + i) := fun i hi ↦ by
    have hni : n + i * (2 ^ k + 1) = 2 ^ k * (m + i) + (l + i) := by
      have hdm : 2 ^ k * m + l = n := Nat.div_add_mod n (2 ^ k)
      linarith
    have hr := (hall i hi).trans hn0
    rw [hni, rudinShapiro_two_pow_mul_add_of_ge (by omega) (by omega) (by omega)] at hr
    exact eq_of_bne_eq_false hr
  let w : List Bool := InfiniteWord.infSlice TauCeti.rudinShapiro l 15
  have hw_len : w.length = 15 := InfiniteWord.length_infSlice _ _ _
  have hw_r : w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro := ⟨l, by rw [hw_len]⟩
  have hw_s : w ∈ InfiniteWord.oneSidedWordFactors rudinShapiroOdd := by
    refine ⟨m, ?_⟩
    rw [hw_len]
    refine List.ext_getElem (by simp [w]) fun i hi _ ↦ ?_
    simp only [InfiniteWord.length_infSlice] at hi
    simp only [w, InfiniteWord.getElem_infSlice]
    exact heq i hi
  have hle14 := length_le_fourteen_of_mem_common_factors hw_r hw_s
  omega

private lemma monoProgLen_rudinShapiro_two_pow_add_one_le {k : ℕ} (hk : 6 ≤ k) :
    monoProgLen TauCeti.rudinShapiro (2 ^ k + 1) ≤ ((2 ^ (k - 1) + 2 : ℕ) : ℕ∞) := by
  have hsplit := pow_two_split (k := k) (by omega)
  have hkm2 : 16 ≤ 2 ^ (k - 2) := by
    have : 2 ^ 4 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    simpa using this
  rw [monoProgLen_rudinShapiro_le_natCast_iff]
  intro n hn0
  let m : ℕ := n / 2 ^ k
  let l : ℕ := n % 2 ^ k
  have hl_lt : l < 2 ^ k := Nat.mod_lt n (by positivity)
  have hdm : 2 ^ k * m + l = n := Nat.div_add_mod n (2 ^ k)
  by_cases h1 : l < 2 ^ (k - 2)
  · exact (monoProgLenFrom_add_one_caseI hk hn0 h1).trans (by exact_mod_cast Nat.le_succ _)
  · by_cases h2 : l < 2 ^ (k - 1)
    · let s : ℕ := 2 ^ (k - 1) - l
      let n' : ℕ := n + s * (2 ^ k + 1)
      have hsl : l + s = 2 ^ (k - 1) := by dsimp [s]; omega
      have hn'_eq : n' = 2 ^ k * (m + s) + 2 ^ (k - 1) := by
        calc n' = (2 ^ k * m + l) + s * (2 ^ k + 1) := by dsimp [n']; rw [hdm]
          _ = 2 ^ k * (m + s) + (l + s) := by ring
          _ = 2 ^ k * (m + s) + 2 ^ (k - 1) := by rw [hsl]
      have hn'_mod : n' % 2 ^ k = 2 ^ (k - 1) := by
        rw [hn'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      by_cases hr' : TauCeti.rudinShapiro n' = false
      · have hle' := monoProgLenFrom_add_one_caseIII hk hr' (by omega) (by omega)
        have hsh := monoProgLenFrom_shift_le TauCeti.rudinShapiro n (2 ^ k + 1) s
        refine hsh.trans ((add_le_add le_rfl hle').trans ?_)
        exact_mod_cast (by omega : s + 14 ≤ 2 ^ (k - 1) + 2)
      · exact monoProgLenFrom_le_natCast_iff.mpr ⟨s, by omega, by omega, by rwa [hn0]⟩
    · by_cases h3 : l < 3 * 2 ^ (k - 2)
      · exact (monoProgLenFrom_add_one_caseIII hk hn0 (by omega) h3).trans
          (by exact_mod_cast (by omega : 14 ≤ 2 ^ (k - 1) + 2))
      · let s : ℕ := 2 ^ k - l
        let n' : ℕ := n + s * (2 ^ k + 1)
        have hsl : l + s = 2 ^ k := by dsimp [s]; omega
        have hn'_eq : n' = 2 ^ k * (m + s + 1) := by
          calc n' = (2 ^ k * m + l) + s * (2 ^ k + 1) := by dsimp [n']; rw [hdm]
            _ = 2 ^ k * (m + s) + (l + s) := by ring
            _ = 2 ^ k * (m + s) + 2 ^ k := by rw [hsl]
            _ = 2 ^ k * (m + s + 1) := by ring
        have hn'_mod : n' % 2 ^ k = 0 := by rw [hn'_eq, Nat.mul_mod_right]
        have hn'_div : n' / 2 ^ k = m + s + 1 := by
          rw [hn'_eq, Nat.mul_div_right _ (by positivity)]
        by_cases hr' : TauCeti.rudinShapiro n' = false
        · have hle' := monoProgLenFrom_add_one_caseI hk hr' (by rw [hn'_mod]; positivity)
          by_cases hs1 : s = 1
          · refine (monoProgLenFrom_shift_le TauCeti.rudinShapiro n (2 ^ k + 1) 1).trans ?_
            have hn'1 : n + 1 * (2 ^ k + 1) = n' := by dsimp [n']; rw [hs1]
            rw [hn'1]
            exact (add_le_add le_rfl hle').trans
              (by exact_mod_cast (by omega : 1 + (2 ^ (k - 1) + 1) ≤ 2 ^ (k - 1) + 2))
          · by_contra! hgt
            have hbig : ((2 ^ (k - 1) + 3 : ℕ) : ℕ∞) ≤
                monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1) := by
              cases hx : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k + 1) with
              | top => simp
              | coe M =>
                rw [hx] at hgt
                exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hgt)
            have hall := natCast_le_monoProgLenFrom_iff.mp hbig
            have hlong' : ((2 ^ (k - 2) + 1 : ℕ) : ℕ∞) ≤
                monoProgLenFrom TauCeti.rudinShapiro n' (2 ^ k + 1) := by
              rw [natCast_le_monoProgLenFrom_iff]
              intro i hi
              rw [hr', show n' + i * (2 ^ k + 1) = n + (s + i) * (2 ^ k + 1) by dsimp [n']; ring]
              exact (hall (s + i) (by omega)).trans hn0
            have hmod' :=
              rudinShapiro_add_one_caseI_mod hk hr' (by rw [hn'_mod]; positivity) hlong'
            rw [hn'_div, hn'_mod] at hmod'
            let j : ℕ := (m + s + 1) / 2 ^ k
            have hj_eq : m + s + 1 = 2 ^ k * j := by
              have hdiv := (Nat.div_add_mod (m + s + 1) (2 ^ k)).symm
              change m + s + 1 = 2 ^ k * j + (m + s + 1) % 2 ^ k at hdiv
              omega
            have hj_pos : 1 ≤ j := by
              by_contra! hj0
              have hjz : j = 0 := Nat.lt_one_iff.mp hj0
              rw [hjz, mul_zero] at hj_eq
              exact Nat.succ_ne_zero _ hj_eq
            let j' : ℕ := j - 1
            have h2k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
            have hn'_2k : n' = 2 ^ (2 * k) * j' + 2 ^ (2 * k) := by
              calc n' = 2 ^ k * (2 ^ k * j) := by rw [hn'_eq, hj_eq]
                _ = (2 ^ k * 2 ^ k) * (j' + 1) := by rw [show j = j' + 1 by omega]; ring
                _ = 2 ^ (2 * k) * j' + 2 ^ (2 * k) := by rw [h2k]; ring
            have h2k_ge : 2 ^ (k + 1) + 2 ≤ 2 ^ (2 * k) := by
              have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
              have hle : 2 ^ k * 64 ≤ 2 ^ (2 * k) := by
                rw [← h2k]
                exact Nat.mul_le_mul_left _ (by omega)
              omega
            have hsub1 : n + (s - 1) * (2 ^ k + 1) =
                2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ k - 1) := by
              have hplus : n + (s - 1) * (2 ^ k + 1) + (2 ^ k + 1) = n' := by
                dsimp [n']
                have : s = (s - 1) + 1 := by omega
                conv_rhs => rw [this]
                ring
              have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
              omega
            have hsub2 : n + (s - 2) * (2 ^ k + 1) =
                2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ (k + 1) - 2) := by
              have hplus : n + (s - 2) * (2 ^ k + 1) + 2 * (2 ^ k + 1) = n' := by
                dsimp [n']
                have : s = (s - 2) + 2 := by omega
                conv_rhs => rw [this]
                ring
              have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
              omega
            have hr1 : TauCeti.rudinShapiro (n + (s - 1) * (2 ^ k + 1)) = false :=
              (hall (s - 1) (by omega)).trans hn0
            have hr2 : TauCeti.rudinShapiro (n + (s - 2) * (2 ^ k + 1)) = false :=
              (hall (s - 2) (by omega)).trans hn0
            rw [hsub1] at hr1
            rw [hsub2] at hr2
            exact rudinShapiro_add_one_caseIV_ne (by omega) j' (hr1.trans hr2.symm)
        · exact monoProgLenFrom_le_natCast_iff.mpr ⟨s, by omega, by omega, by rwa [hn0]⟩

/-- Exact formula for $A_{\mathbf{r}}(2^k + 1)$ in the Rudin–Shapiro sequence for every
$k \ge 1$. -/
theorem monoProgLen_rudinShapiro_two_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    monoProgLen TauCeti.rudinShapiro (2 ^ k + 1) =
      match k with
      | 1 => 5
      | 2 => 6
      | 3 => 9
      | _ => (2 ^ (k - 1) + 2 : ℕ) := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  · omega
  · exact monoProgLen_rudinShapiro_3
  · exact monoProgLen_rudinShapiro_5
  · exact monoProgLen_rudinShapiro_9
  · simpa using monoProgLen_rudinShapiro_17
  · simpa using monoProgLen_rudinShapiro_33
  · exact le_antisymm (monoProgLen_rudinShapiro_two_pow_add_one_le (by omega))
      (le_monoProgLen_rudinShapiro_two_pow_add_one (by omega))

/-- Exact formula for $A_{11}(2^k + 1)$ for the pattern `[true, true]` and every $k \ge 1$. -/
theorem patternProgLen_pair_true_two_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    patternProgLen [true, true] (2 ^ k + 1) =
      match k with
      | 1 => 5
      | 2 => 6
      | 3 => 9
      | _ => (2 ^ (k - 1) + 2 : ℕ) := by
  simpa using monoProgLen_rudinShapiro_two_pow_add_one hk

/-! ### 4. Difference $2^k - 1$: $A_{\mathbf{r}}(2^k - 1)$ -/

private lemma monoProgLen_rudinShapiro_1 : monoProgLen TauCeti.rudinShapiro 1 = 4 :=
  le_antisymm
    (monoProgLen_rudinShapiro_le_of_prefix_mask (t := 2)
      (by decide) (by decide) (by decide) (by decide))
    (natCast_le_monoProgLen_of_isMonoAP (n := 7) (by decide) (by decide) (by decide))

private lemma monoProgLen_rudinShapiro_7 : monoProgLen TauCeti.rudinShapiro 7 = 9 :=
  le_antisymm
    (monoProgLen_rudinShapiro_le_of_prefix_mask (t := 6)
      (by decide) (by decide) (by decide) (by decide))
    (natCast_le_monoProgLen_of_isMonoAP (n := 95) (by decide) (by decide) (by decide))

private lemma monoProgLen_rudinShapiro_15 : monoProgLen TauCeti.rudinShapiro 15 = 10 :=
  le_antisymm
    (monoProgLen_rudinShapiro_le_of_prefix_mask (t := 8)
      (by decide) (by decide) (by decide) (by decide))
    (natCast_le_monoProgLen_of_isMonoAP (n := 39) (by decide) (by decide) (by decide))

private lemma monoProgLen_rudinShapiro_31 : monoProgLen TauCeti.rudinShapiro 31 = 19 :=
  le_antisymm
    (monoProgLen_rudinShapiro_le_of_prefix_mask (t := 10)
      (by decide) (by decide) (by decide) (by decide))
    (natCast_le_monoProgLen_of_isMonoAP (n := 993) (by decide) (by decide) (by decide))

private lemma rudinShapiro_two_pow_sub_one_base_prog {k : ℕ} (hk : 4 ≤ k) :
    ∀ i < 2 ^ (k - 1) + 1,
      TauCeti.rudinShapiro (2 ^ (2 * k) + (2 ^ k - 1) + i * (2 ^ k - 1)) =
        decide ((k - 1) % 2 = 1) := by
  intro i hi
  have h2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have h2k1 : 2 ^ (2 * k - 1) = 2 ^ k * 2 ^ (k - 1) := by
    rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
  have hk_ge : 16 ≤ 2 ^ k := by
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hk
    simpa using this
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
  · have hlt : (i + 1) * (2 ^ k - 1) < 2 ^ (2 * k - 1) := by
      have h1 : i + 1 ≤ 2 ^ (k - 1) := hilt
      have h2 : 2 ^ k - 1 < 2 ^ k := by omega
      calc (i + 1) * (2 ^ k - 1)
          ≤ 2 ^ (k - 1) * (2 ^ k - 1) := Nat.mul_le_mul_right _ h1
        _ < 2 ^ (k - 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
        _ = 2 ^ (2 * k - 1) := by rw [h2k1, mul_comm]
    rw [show 2 ^ (2 * k) + (2 ^ k - 1) + i * (2 ^ k - 1) =
        2 ^ (2 * k) * 1 + (i + 1) * (2 ^ k - 1) by ring,
      rudinShapiro_two_pow_mul_add_of_lt (by omega) hlt, rudinShapiro_one,
      rudinShapiro_mul_two_pow_sub_one (by omega) (by omega) hilt]
    simp
  · have hkm1_ge : 8 ≤ 2 ^ (k - 1) := by
      have : 2 ^ 3 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      simpa using this
    have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have hmul : 2 ^ (k - 1) * (2 ^ k - 1) + 2 ^ (k - 1) = 2 ^ (2 * k - 1) := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega), mul_comm, ← h2k1]
    have hrewrite : 2 ^ (2 * k) + (2 ^ k - 1) + 2 ^ (k - 1) * (2 ^ k - 1) =
        2 ^ (2 * k) * 1 + (2 ^ (2 * k - 1) + 2 ^ (k - 1) - 1) := by omega
    rw [hrewrite, rudinShapiro_sub_one_upper_A hk 1]
    have hs1 : rudinShapiroOdd 1 = true := by
      rw [rudinShapiroOdd_def, show 2 * 1 + 1 = 3 by rfl, rudinShapiro_three]
    rw [hs1]
    cases h1 : decide ((k - 2) % 2 = 1) <;> cases h2 : decide ((k - 1) % 2 = 1)
    · exfalso; simp only [decide_eq_false_iff_not] at h1 h2; omega
    · rfl
    · rfl
    · exfalso; simp only [decide_eq_true_eq] at h1 h2; omega

private lemma le_monoProgLen_rudinShapiro_two_pow_sub_one {k : ℕ} (hk : 6 ≤ k) :
    (if Odd k then ((2 ^ (k - 1) + 3 : ℕ) : ℕ∞) else ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞)) ≤
      monoProgLen TauCeti.rudinShapiro (2 ^ k - 1) := by
  let d : ℕ := 2 ^ k - 1
  by_cases hodd : Odd k
  · simp only [hodd, ↓reduceIte]
    let n : ℕ := 2 ^ (2 * k) - 2 ^ k + 1
    have h2k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    have hk_ge : 64 ≤ 2 ^ k := by
      have : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hk
      simpa using this
    have hpar : decide ((k - 1) % 2 = 1) = false := by
      obtain ⟨r, rfl⟩ := hodd
      simp
    have hmul : 2 ^ k * (2 ^ k - 1) + 2 ^ k = 2 ^ (2 * k) := by
      rw [← h2k, ← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hn0 : TauCeti.rudinShapiro n = false := by
      have hn_eq : n = 2 ^ k * (2 ^ k - 1) + 1 := by dsimp [n]; omega
      have hkm1 : 1 < 2 ^ (k - 1) := by
        have : 2 ^ 5 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        omega
      rw [hn_eq, rudinShapiro_two_pow_mul_add_of_lt (by omega) hkm1, rudinShapiro_one,
        rudinShapiro_two_pow_sub_one (by omega), hpar]
      rfl
    refine (natCast_le_monoProgLenFrom_iff.mpr fun i hi ↦ ?_).trans
      (monoProgLenFrom_le_monoProgLen _ n d)
    rw [hn0]
    match i with
    | 0 => simpa using hn0
    | 1 =>
      have h1 : n + 1 * d = 2 ^ (2 * k) := by dsimp [n, d]; omega
      rw [h1, rudinShapiro_two_pow]
    | j + 2 =>
      have h2 : n + (j + 2) * d = 2 ^ (2 * k) + (2 ^ k - 1) + j * (2 ^ k - 1) := by
        have hstep : n + d = 2 ^ (2 * k) := by dsimp [n, d]; omega
        calc n + (j + 2) * d = (n + d) + d + j * d := by ring
          _ = 2 ^ (2 * k) + (2 ^ k - 1) + j * (2 ^ k - 1) := by rw [hstep]
      rw [h2, rudinShapiro_two_pow_sub_one_base_prog (by omega) j (by omega), hpar]
  · simp only [hodd, ↓reduceIte]
    let n : ℕ := 2 ^ (2 * k) + d
    have hn0 : TauCeti.rudinShapiro n = decide ((k - 1) % 2 = 1) := by
      simpa [n, d] using rudinShapiro_two_pow_sub_one_base_prog (by omega) 0 (by positivity)
    refine (natCast_le_monoProgLenFrom_iff.mpr fun i hi ↦ ?_).trans
      (monoProgLenFrom_le_monoProgLen _ n d)
    rw [hn0]
    exact rudinShapiro_two_pow_sub_one_base_prog (by omega) i hi

private lemma monoProgLenFrom_sub_one_caseII {k n : ℕ} (hk : 6 ≤ k)
    (hn0 : TauCeti.rudinShapiro n = false)
    (hl1 : 2 ^ (k - 2) ≤ n % 2 ^ k) (hl2 : n % 2 ^ k < 2 ^ (k - 1)) :
    monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) ≤ (14 : ℕ∞) := by
  have hsplit := pow_two_split (k := k) (by omega)
  have hkm2 : 16 ≤ 2 ^ (k - 2) := by
    have : 2 ^ 4 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    simpa using this
  by_contra! hgt
  have h15 : (15 : ℕ∞) ≤ monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) := by
    cases hx : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) with
    | top => simp
    | coe M => rw [hx] at hgt; exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hgt)
  have hall := natCast_le_monoProgLenFrom_iff.mp h15
  let m : ℕ := n / 2 ^ k
  let l : ℕ := n % 2 ^ k
  have heq : ∀ i < 15, TauCeti.rudinShapiro (m + i) = TauCeti.rudinShapiro (l - i) := fun i hi ↦ by
    have hni : n + i * (2 ^ k - 1) = 2 ^ k * (m + i) + (l - i) := by
      have hdm : 2 ^ k * m + l = n := Nat.div_add_mod n (2 ^ k)
      zify [show 1 ≤ 2 ^ k by omega, show i ≤ l by omega]
      linarith
    have hr := (hall i hi).trans hn0
    rw [hni, rudinShapiro_two_pow_mul_add_of_lt (by omega) (by omega)] at hr
    exact eq_of_bne_eq_false hr
  let w : List Bool := InfiniteWord.infSlice TauCeti.rudinShapiro m 15
  have hw_len : w.length = 15 := InfiniteWord.length_infSlice _ _ _
  have hw_r : w ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro := ⟨m, by rw [hw_len]⟩
  have hw_rev : w.reverse ∈ InfiniteWord.oneSidedWordFactors TauCeti.rudinShapiro := by
    refine ⟨l - 14, ?_⟩
    rw [List.length_reverse, hw_len]
    refine List.ext_getElem (by simp [w]) fun j hj _ ↦ ?_
    simp only [InfiniteWord.length_infSlice] at hj
    rw [InfiniteWord.getElem_infSlice, List.getElem_reverse]
    simp only [w, InfiniteWord.length_infSlice, InfiniteWord.getElem_infSlice]
    rw [heq (14 - j) (by omega), show l - (14 - j) = l - 14 + j by omega]
  have hle14 := length_le_fourteen_of_mem_factors_rudinShapiro_and_reverse hw_r hw_rev
  omega

private lemma rudinShapiro_sub_one_caseIV_mod {k n : ℕ} (hk : 6 ≤ k)
    (hn0 : TauCeti.rudinShapiro n = false) (hl : 3 * 2 ^ (k - 2) ≤ n % 2 ^ k)
    (hlong : ((2 ^ (k - 2) + 1 : ℕ) : ℕ∞) ≤ monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1)) :
    (n / 2 ^ k + n % 2 ^ k + 1) % 2 ^ k = 0 := by
  let m : ℕ := n / 2 ^ k
  let l : ℕ := n % 2 ^ k
  have hl_lt : l < 2 ^ k := Nat.mod_lt n (by positivity)
  have hsplit := pow_two_split (k := k) (by omega)
  have hall := natCast_le_monoProgLenFrom_iff.mp hlong
  have heq : ∀ i < 2 ^ (k - 2) + 1, rudinShapiroOdd (m + i) = TauCeti.rudinShapiro (l - i) :=
    fun i hi ↦ by
      have hni : n + i * (2 ^ k - 1) = 2 ^ k * (m + i) + (l - i) := by
        have hdm : 2 ^ k * m + l = n := Nat.div_add_mod n (2 ^ k)
        zify [show 1 ≤ 2 ^ k by omega, show i ≤ l by omega]
        linarith
      have hr := (hall i hi).trans hn0
      rw [hni, rudinShapiro_two_pow_mul_add_of_ge (by omega) (by omega) (by omega)] at hr
      exact eq_of_bne_eq_false hr
  let L : ℕ := 2 ^ (k - 2) + 1
  let a : ℕ := l - 2 ^ (k - 2)
  let w : List Bool := InfiniteWord.infSlice TauCeti.rudinShapiro a L
  have hw_len : w.length = L := InfiniteWord.length_infSlice _ _ _
  have hm_slice : InfiniteWord.infSlice rudinShapiroOdd m w.length = w.reverse := by
    rw [hw_len]
    refine List.ext_getElem (by simp [w]) fun i hi _ ↦ ?_
    simp only [InfiniteWord.length_infSlice] at hi
    rw [InfiniteWord.getElem_infSlice, List.getElem_reverse]
    simp only [w, InfiniteWord.length_infSlice, InfiniteWord.getElem_infSlice]
    rw [heq i hi, show a + (L - 1 - i) = l - i by dsimp [a, L]; omega]
  have hmod := rudinShapiro_add_pos_reverse_mod_eq_zero (t := k - 2) (by omega)
    (by rw [hw_len])
    ⟨1, a - 2 ^ (k - 1), by rw [hw_len, show k - 2 + 1 = k - 1 by omega]; dsimp [a, L]; omega, by
      rw [hw_len, show k - 2 + 1 = k - 1 by omega, mul_one,
        show 2 ^ (k - 1) + (a - 2 ^ (k - 1)) = a by dsimp [a]; omega]⟩
    (by rw [hw_len]) hm_slice
  rw [hw_len, show k - 2 + 2 = k by omega,
    show a + m + L = m + l + 1 by dsimp [a, L]; omega] at hmod
  exact hmod

private lemma monoProgLenFrom_sub_one_caseIV {k n : ℕ} (hk : 6 ≤ k)
    (hn0 : TauCeti.rudinShapiro n = false) (hl : 3 * 2 ^ (k - 2) ≤ n % 2 ^ k) :
    monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) ≤ ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞) := by
  have hsplit := pow_two_split (k := k) (by omega)
  by_cases hshort : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) ≤ ((2 ^ (k - 2) : ℕ) : ℕ∞)
  · exact hshort.trans (by exact_mod_cast (by omega : 2 ^ (k - 2) ≤ 2 ^ (k - 1) + 1))
  · have hlong : ((2 ^ (k - 2) + 1 : ℕ) : ℕ∞) ≤
        monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) := by
      cases hx : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) with
      | top => simp
      | coe M =>
        rw [hx] at hshort
        exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp (not_le.mp hshort))
    have hmod := rudinShapiro_sub_one_caseIV_mod hk hn0 hl hlong
    let m : ℕ := n / 2 ^ k
    let l : ℕ := n % 2 ^ k
    have hl_lt : l < 2 ^ k := Nat.mod_lt n (by positivity)
    have hdm : 2 ^ k * m + l = n := Nat.div_add_mod n (2 ^ k)
    let j : ℕ := (m + l + 1) / 2 ^ k
    have hj_eq : m + l + 1 = 2 ^ k * j := by
      have hdiv := (Nat.div_add_mod (m + l + 1) (2 ^ k)).symm
      change m + l + 1 = 2 ^ k * j + (m + l + 1) % 2 ^ k at hdiv
      have hm0 : (m + l + 1) % 2 ^ k = 0 := hmod
      omega
    have hj_pos : 1 ≤ j := by
      by_contra! hj0
      have hjz : j = 0 := Nat.lt_one_iff.mp hj0
      rw [hjz, mul_zero] at hj_eq
      exact Nat.succ_ne_zero _ hj_eq
    let q : ℕ := j - 1
    have hq_eq : m + l + 1 = 2 ^ k * (q + 1) := by rw [hj_eq, show q + 1 = j by omega]
    have h2k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    have h2k1 : 2 ^ (2 * k - 1) = 2 ^ k * 2 ^ (k - 1) := by
      rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
    have h2k_double : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
      conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
    let i₁ : ℕ := l + 1 - 2 ^ (k - 1)
    let i₂ : ℕ := l + 2 - 2 ^ (k - 1)
    have hA : n + i₁ * (2 ^ k - 1) =
        2 ^ (2 * k) * q + (2 ^ (2 * k - 1) + 2 ^ (k - 1) - 1) := by
      dsimp [i₁]
      zify [show 1 ≤ 2 ^ k by omega, show 2 ^ (k - 1) ≤ l + 1 by omega,
        show 1 ≤ 2 ^ (2 * k - 1) + 2 ^ (k - 1) by omega]
      nlinarith
    have hB : n + i₂ * (2 ^ k - 1) =
        2 ^ (2 * k) * q + (2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) - 2) := by
      have hstep : n + i₂ * (2 ^ k - 1) = n + i₁ * (2 ^ k - 1) + (2 ^ k - 1) := by
        have : i₂ = i₁ + 1 := by dsimp [i₁, i₂]; omega
        rw [this]; ring
      rw [hstep, hA]
      have : 1 ≤ 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by omega
      have : 2 ≤ 2 ^ (2 * k - 1) + 2 ^ k + 2 ^ (k - 1) := by omega
      omega
    have hne : TauCeti.rudinShapiro (n + i₁ * (2 ^ k - 1)) ≠
        TauCeti.rudinShapiro (n + i₂ * (2 ^ k - 1)) := by
      rw [hA, hB]; exact rudinShapiro_sub_one_upper_ne (by omega) q
    by_cases h1 : TauCeti.rudinShapiro (n + i₁ * (2 ^ k - 1)) = TauCeti.rudinShapiro n
    · rw [monoProgLenFrom_le_natCast_iff]
      exact ⟨i₂, by omega, by omega, fun h2 ↦ hne (h1.trans h2.symm)⟩
    · rw [monoProgLenFrom_le_natCast_iff]
      exact ⟨i₁, by omega, by omega, h1⟩

private lemma monoProgLen_rudinShapiro_two_pow_sub_one_le {k : ℕ} (hk : 6 ≤ k) :
    monoProgLen TauCeti.rudinShapiro (2 ^ k - 1) ≤
      if Odd k then ((2 ^ (k - 1) + 3 : ℕ) : ℕ∞) else ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞) := by
  have hsplit := pow_two_split (k := k) (by omega)
  have hkm2 : 16 ≤ 2 ^ (k - 2) := by
    have : 2 ^ 4 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    simpa using this
  have hle_target : ∀ (x : ℕ∞), x ≤ ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞) →
      x ≤ if Odd k then ((2 ^ (k - 1) + 3 : ℕ) : ℕ∞) else ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞) := by
    intro x hx
    split_ifs
    · exact hx.trans (by exact_mod_cast (by omega : 2 ^ (k - 1) + 1 ≤ 2 ^ (k - 1) + 3))
    · exact hx
  have hcast :
      (if Odd k then ((2 ^ (k - 1) + 3 : ℕ) : ℕ∞) else ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞)) =
        (((if Odd k then 2 ^ (k - 1) + 3 else 2 ^ (k - 1) + 1 : ℕ) : ℕ∞)) := by
    split_ifs <;> rfl
  rw [hcast, monoProgLen_rudinShapiro_le_natCast_iff]
  intro n hn0
  rw [← hcast]
  let m : ℕ := n / 2 ^ k
  let l : ℕ := n % 2 ^ k
  have hl_lt : l < 2 ^ k := Nat.mod_lt n (by positivity)
  have hdm : 2 ^ k * m + l = n := Nat.div_add_mod n (2 ^ k)
  by_cases h1 : l < 2 ^ (k - 2)
  · by_cases hshort :
        monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) ≤ ((2 ^ (k - 1) + 1 : ℕ) : ℕ∞)
    · exact hle_target _ hshort
    · have hbig : ((2 ^ (k - 1) + 2 : ℕ) : ℕ∞) ≤
          monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) := by
        cases hx : monoProgLenFrom TauCeti.rudinShapiro n (2 ^ k - 1) with
        | top => simp
        | coe M =>
          rw [hx] at hshort
          exact_mod_cast Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp (not_le.mp hshort))
      have hall := natCast_le_monoProgLenFrom_iff.mp hbig
      let s : ℕ := l + 1
      let n' : ℕ := n + s * (2 ^ k - 1)
      have hn'_eq : n' = 2 ^ k * (m + l) + (2 ^ k - 1) := by
        dsimp [n', s]
        zify [show 1 ≤ 2 ^ k by omega]
        linarith
      have hn'_mod : n' % 2 ^ k = 2 ^ k - 1 := by
        rw [hn'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hn'_div : n' / 2 ^ k = m + l := by
        rw [hn'_eq, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), add_zero]
      have hr' : TauCeti.rudinShapiro n' = false := (hall s (by omega)).trans hn0
      have hlong' : ((2 ^ (k - 2) + 1 : ℕ) : ℕ∞) ≤
          monoProgLenFrom TauCeti.rudinShapiro n' (2 ^ k - 1) := by
        rw [natCast_le_monoProgLenFrom_iff]
        intro i hi
        rw [hr', show n' + i * (2 ^ k - 1) = n + (s + i) * (2 ^ k - 1) by dsimp [n']; ring]
        exact (hall (s + i) (by omega)).trans hn0
      have hmod' := rudinShapiro_sub_one_caseIV_mod hk hr' (by rw [hn'_mod]; omega) hlong'
      rw [hn'_div, hn'_mod, show m + l + (2 ^ k - 1) + 1 = m + l + 2 ^ k by omega,
        Nat.add_mod_right] at hmod'
      let j : ℕ := (m + l) / 2 ^ k
      have hj_eq : m + l = 2 ^ k * j := by
        have hdiv := (Nat.div_add_mod (m + l) (2 ^ k)).symm
        change m + l = 2 ^ k * j + (m + l) % 2 ^ k at hdiv
        omega
      have h2k : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
      have hn'_2k : n' = 2 ^ (2 * k) * j + (2 ^ k - 1) := by
        calc n' = 2 ^ k * (2 ^ k * j) + (2 ^ k - 1) := by rw [hn'_eq, hj_eq]
          _ = (2 ^ k * 2 ^ k) * j + (2 ^ k - 1) := by ring
          _ = 2 ^ (2 * k) * j + (2 ^ k - 1) := by rw [h2k]
      have hprev_eq : n + l * (2 ^ k - 1) = 2 ^ (2 * k) * j := by
        have hstep : n + l * (2 ^ k - 1) + (2 ^ k - 1) = n' := by dsimp [n', s]; ring
        omega
      have hr_prev : TauCeti.rudinShapiro (2 ^ (2 * k) * j) = false := by
        rw [← hprev_eq]; exact (hall l (by omega)).trans hn0
      have hlt_2k1 : 2 ^ k - 1 < 2 ^ (2 * k - 1) := by
        have : 2 ^ k < 2 ^ (2 * k - 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
        omega
      have hr'_val : TauCeti.rudinShapiro n' =
          bne (TauCeti.rudinShapiro j) (TauCeti.rudinShapiro (2 ^ k - 1)) := by
        rw [hn'_2k, rudinShapiro_two_pow_mul_add_of_lt (by omega) hlt_2k1]
      rw [rudinShapiro_two_pow_mul] at hr_prev
      rw [hr', hr_prev] at hr'_val
      have hr_sub1 : TauCeti.rudinShapiro (2 ^ k - 1) = false := by
        simpa using hr'_val.symm
      rw [rudinShapiro_two_pow_sub_one (by omega)] at hr_sub1
      have hodd : Odd k := by
        simp only [decide_eq_false_iff_not] at hr_sub1
        exact Nat.odd_iff.mpr (by omega)
      simp only [hodd, ↓reduceIte]
      have hl_le_one : l ≤ 1 := by
        by_contra! hl2
        have hj_pos : 1 ≤ j := by
          by_contra! hj0
          have hjz : j = 0 := Nat.lt_one_iff.mp hj0
          rw [hjz, mul_zero] at hj_eq
          exact absurd hj_eq (Nat.ne_of_gt (Nat.add_pos_right m (by omega)))
        let j' : ℕ := j - 1
        have h2k_j : 2 ^ (2 * k) * j = 2 ^ (2 * k) * j' + 2 ^ (2 * k) := by
          rw [show j = j' + 1 by omega]; ring
        have h2k_ge : 2 ^ (k + 1) ≤ 2 ^ (2 * k) := by
          exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        have hsub2 : n + (l - 1) * (2 ^ k - 1) =
            2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ k + 1) := by
          have hstep : n + (l - 1) * (2 ^ k - 1) + (2 ^ k - 1) = 2 ^ (2 * k) * j := by
            rw [← hprev_eq]
            have : l = (l - 1) + 1 := by omega
            conv_rhs => rw [this]
            ring
          have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
          omega
        have hsub3 : n + (l - 2) * (2 ^ k - 1) =
            2 ^ (2 * k) * j' + (2 ^ (2 * k) - 2 ^ (k + 1) + 2) := by
          have hstep : n + (l - 2) * (2 ^ k - 1) + 2 * (2 ^ k - 1) = 2 ^ (2 * k) * j := by
            rw [← hprev_eq]
            have : l = (l - 2) + 2 := by omega
            conv_rhs => rw [this]
            ring
          have hk1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
          omega
        have hr2 : TauCeti.rudinShapiro (n + (l - 1) * (2 ^ k - 1)) = false :=
          (hall (l - 1) (by omega)).trans hn0
        have hr3 : TauCeti.rudinShapiro (n + (l - 2) * (2 ^ k - 1)) = false :=
          (hall (l - 2) (by omega)).trans hn0
        rw [hsub2] at hr2
        rw [hsub3] at hr3
        exact rudinShapiro_sub_one_back_ne (by omega) j' (hr2.trans hr3.symm)
      have hle' := monoProgLenFrom_sub_one_caseIV hk hr' (by rw [hn'_mod]; omega)
      refine (monoProgLenFrom_shift_le TauCeti.rudinShapiro n (2 ^ k - 1) s).trans ?_
      exact (add_le_add le_rfl hle').trans
        (by exact_mod_cast (by omega : s + (2 ^ (k - 1) + 1) ≤ 2 ^ (k - 1) + 3))
  · by_cases h2 : l < 2 ^ (k - 1)
    · exact hle_target _ ((monoProgLenFrom_sub_one_caseII hk hn0 (by omega) h2).trans
        (by exact_mod_cast (by omega : 14 ≤ 2 ^ (k - 1) + 1)))
    · by_cases h3 : l < 3 * 2 ^ (k - 2)
      · let s : ℕ := l - 2 ^ (k - 1) + 1
        let n' : ℕ := n + s * (2 ^ k - 1)
        have hn'_eq : n' = 2 ^ k * (m + s) + (2 ^ (k - 1) - 1) := by
          dsimp [n', s]
          zify [show 1 ≤ 2 ^ k by omega, show 2 ^ (k - 1) ≤ l by omega,
            show 1 ≤ 2 ^ (k - 1) by omega]
          linarith
        have hn'_mod : n' % 2 ^ k = 2 ^ (k - 1) - 1 := by
          rw [hn'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        by_cases hr' : TauCeti.rudinShapiro n' = false
        · have hle' := monoProgLenFrom_sub_one_caseII hk hr' (by rw [hn'_mod]; omega)
            (by rw [hn'_mod]; omega)
          refine hle_target _ ((monoProgLenFrom_shift_le TauCeti.rudinShapiro n (2 ^ k - 1) s).trans
            ((add_le_add le_rfl hle').trans ?_))
          exact_mod_cast (by omega : s + 14 ≤ 2 ^ (k - 1) + 1)
        · exact hle_target _ (monoProgLenFrom_le_natCast_iff.mpr ⟨s, by omega, by omega, by
            rwa [hn0]⟩)
      · exact hle_target _ (monoProgLenFrom_sub_one_caseIV hk hn0 (by omega))

/-- Exact formula for $A_{\mathbf{r}}(2^k - 1)$ in the Rudin–Shapiro sequence for every
$k \ge 1$. -/
theorem monoProgLen_rudinShapiro_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    monoProgLen TauCeti.rudinShapiro (2 ^ k - 1) =
      match k with
      | 1 => 4
      | 2 => 5
      | 3 => 9
      | 4 => 10
      | _ => if Odd k then (2 ^ (k - 1) + 3 : ℕ) else (2 ^ (k - 1) + 1 : ℕ) := by
  rcases k with _ | _ | _ | _ | _ | _ | k
  · omega
  · exact monoProgLen_rudinShapiro_1
  · exact monoProgLen_rudinShapiro_3
  · exact monoProgLen_rudinShapiro_7
  · exact monoProgLen_rudinShapiro_15
  · have hodd5 : Odd (5 : ℕ) := ⟨2, by norm_num⟩
    simpa [hodd5] using monoProgLen_rudinShapiro_31
  · exact le_antisymm (monoProgLen_rudinShapiro_two_pow_sub_one_le (by omega))
      (le_monoProgLen_rudinShapiro_two_pow_sub_one (by omega))

/-- Exact formula for $A_{11}(2^k - 1)$ for the pattern `[true, true]` and every $k \ge 1$. -/
theorem patternProgLen_pair_true_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    patternProgLen [true, true] (2 ^ k - 1) =
      match k with
      | 1 => 4
      | 2 => 5
      | 3 => 9
      | 4 => 10
      | _ => if Odd k then (2 ^ (k - 1) + 3 : ℕ) else (2 ^ (k - 1) + 1 : ℕ) := by
  simpa using monoProgLen_rudinShapiro_two_pow_sub_one hk

end Papers.arxiv_2204_05287
