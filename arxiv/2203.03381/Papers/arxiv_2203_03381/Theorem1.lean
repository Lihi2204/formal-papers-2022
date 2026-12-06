module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On a variant of the happy
   numbers and their generalizations", arXiv:2203.03381 (v1), https://arxiv.org/abs/2203.03381.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03381.Lemma1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjecture 1 and Theorem 1 on Convergence Bounds for Variant Happy Numbers

Formalization of Sections 3 and 4 of Luca Onnis, *"On a variant of the happy numbers and their
generalizations"*, `arXiv:2203.03381v1` (`math.GM`, 2022), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_03381.Conjecture1`: Conjecture 1, asserting that no perfect square is a
  variant happy number whose trajectory reaches `1` in `3` steps.
- `Papers.arxiv_2203_03381.square_stepsToOne_le_two_of_conjecture1`: conditional `≤ 2`-step
  convergence bound for perfect squares in the variant happy-number sequence.
- `Papers.arxiv_2203_03381.nonzeroDigitProd_eq_ten_pow_of_variantStep`,
  `Papers.arxiv_2203_03381.digits_char_of_variantStep_ten_pow`,
  `Papers.arxiv_2203_03381.square_variantHappy_classification`: digit-set `{0, 1, 2, 4, 5, 8}`
  and exponent-balance characterization `digitCount n₀ 5 = h` and
  `digitCount n₀ 2 + 2 * digitCount n₀ 4 + 3 * digitCount n₀ 8 = h` when
  `variantStep n₀ = 10 ^ (2 * h)`.
- `Papers.arxiv_2203_03381.variantStep_7152_sq`,
  `Papers.arxiv_2203_03381.stepsToOne_7152_sq`,
  `Papers.arxiv_2203_03381.not_exists_nonzeroDigitProd_eq_7152`: verification of the example
  `7152 ^ 2 = 51151104 → 10 ^ 4 → 1` and non-existence of `m` with `nonzeroDigitProd m = 7152`.
- `Papers.arxiv_2203_03381.theorem1_of_conjecture1`,
  `Papers.arxiv_2203_03381.theorem1_iff_fourth_last_not_square`: Theorem 1 (`stepsToOne 2 k ≤ 3`
  under `Conjecture1`) and its equivalence with the fourth-last iterate not being a square.

## Source correspondence

- Section 3 (`Conjecture 1`): `Conjecture1`, `square_stepsToOne_le_two_of_conjecture1`,
  `nonzeroDigitProd_eq_ten_pow_of_variantStep`, `digits_char_of_variantStep_ten_pow`,
  `square_variantHappy_classification`, `variantStep_7152_sq`, `stepsToOne_7152_sq`,
  `not_exists_nonzeroDigitProd_eq_7152`.
- Section 4 (`Theorem 1` and `Proof of Theorem 1`): `theorem1_of_conjecture1`,
  `theorem1_iff_fourth_last_not_square`, `theorem1_and_conjecture1_iff_fourth_last_not_square`,
  `theorem1_iff_fourth_last_not_square_of_four_le`.

## Formalization Notes

Theorem 1 (`main.tex`, Section 4) is formalized conditionally on `Conjecture1`
(`theorem1_of_conjecture1`), matching the source proof (`main.tex` lines 240, 246); the forward
direction of the length-3 equivalence likewise explicitly invokes `Conjecture1`
(`theorem1_iff_fourth_last_not_square`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_03381

/-! ### Trajectory-Tail Helper Lemmas -/

/-- If `k` is a variant happy number taking at least `3` steps to reach `1`, then applying
`variantStep` `3` times to `variantStep^[stepsToOne 2 k - 3] k` yields `1`. -/
theorem iterate_three_tail_of_three_le_stepsToOne {k : ℕ} (hk : IsVariantHappy k)
    (hs : 3 ≤ stepsToOne 2 k) :
    variantStep^[3] (variantStep^[stepsToOne 2 k - 3] k) = 1 := by
  rw [← Function.iterate_add_apply]
  have hadd : 3 + (stepsToOne 2 k - 3) = stepsToOne 2 k := by omega
  rw [hadd]
  exact iterate_stepsToOne_eq_one hk

/-- If `k` is a variant happy number taking at least `3` steps to reach `1`, then the iterate
`variantStep^[stepsToOne 2 k - 3] k` is itself a variant happy number. -/
theorem isVariantHappy_tail_of_three_le_stepsToOne {k : ℕ} (hk : IsVariantHappy k)
    (hs : 3 ≤ stepsToOne 2 k) :
    IsVariantHappy (variantStep^[stepsToOne 2 k - 3] k) := by
  refine ⟨?_, 3, iterate_three_tail_of_three_le_stepsToOne hk hs⟩
  cases hdiff : stepsToOne 2 k - 3 with
  | zero =>
    simpa using hk.1
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact variantStep_pos _

private lemma powVariantStep_two_eq : powVariantStep 2 = variantStep := by
  funext n
  exact powVariantStep_two n

/-- If `k` is a variant happy number taking at least `3` steps to reach `1`, then the iterate
`variantStep^[stepsToOne 2 k - 3] k` reaches `1` in exactly `3` steps. -/
theorem stepsToOne_tail_of_three_le_stepsToOne {k : ℕ} (hk : IsVariantHappy k)
    (hs : 3 ≤ stepsToOne 2 k) :
    stepsToOne 2 (variantStep^[stepsToOne 2 k - 3] k) = 3 := by
  apply stepsToOne_eq_of_forall_ne (iterate_three_tail_of_three_le_stepsToOne hk hs)
  intro t ht
  rw [powVariantStep_two_eq, ← Function.iterate_add_apply]
  exact iterate_ne_one_of_lt_stepsToOne hk (by omega)

/-- Whenever `4 ≤ stepsToOne 2 k`, the fourth-last iterate `variantStep^[stepsToOne 2 k - 3] k`
is the image under `variantStep` of an earlier iterate and is therefore a perfect square. -/
theorem exists_sq_tail_of_four_le_stepsToOne {k : ℕ} (hs : 4 ≤ stepsToOne 2 k) :
    ∃ r : ℕ, variantStep^[stepsToOne 2 k - 3] k = r ^ 2 := by
  have hdiff : stepsToOne 2 k - 3 = (stepsToOne 2 k - 4) + 1 := by omega
  rw [hdiff, Function.iterate_succ_apply', variantStep_def]
  exact ⟨nonzeroDigitProd (variantStep^[stepsToOne 2 k - 4] k), rfl⟩

/-! ### Section 3: Conjecture 1 and Consequences for Perfect Squares -/

/-- Conjecture 1 of Onnis (`arXiv:2203.03381v1`, Section 3): no perfect square is a variant
happy number whose trajectory reaches `1` in `3` steps. -/
@[nolint defsWithUnderscore]
def Conjecture1 : Prop :=
  ∀ n₀ : ℕ, (∃ r : ℕ, n₀ = r ^ 2) → IsVariantHappy n₀ → stepsToOne 2 n₀ ≠ 3

@[simp]
theorem conjecture1_iff :
    Conjecture1 ↔ ∀ n₀ : ℕ, (∃ r : ℕ, n₀ = r ^ 2) → IsVariantHappy n₀ → stepsToOne 2 n₀ ≠ 3 :=
  Iff.rfl

/-- Assuming `Conjecture1`, every perfect square `n₀` in the variant happy-number sequence
converges to `1` in at most `2` steps. -/
theorem square_stepsToOne_le_two_of_conjecture1 (hconj : Conjecture1) {n₀ : ℕ}
    (hsq : ∃ r : ℕ, n₀ = r ^ 2) (hn₀ : IsVariantHappy n₀) : stepsToOne 2 n₀ ≤ 2 := by
  by_contra hgt
  simp only [Nat.not_le] at hgt
  by_cases hs3 : stepsToOne 2 n₀ = 3
  · exact hconj n₀ hsq hn₀ hs3
  · have hs4 : 4 ≤ stepsToOne 2 n₀ := by omega
    exact hconj (variantStep^[stepsToOne 2 n₀ - 3] n₀)
      (exists_sq_tail_of_four_le_stepsToOne hs4)
      (isVariantHappy_tail_of_three_le_stepsToOne hn₀ (by omega))
      (stepsToOne_tail_of_three_le_stepsToOne hn₀ (by omega))

/-- If `variantStep n₀ = 10 ^ (2 * h)`, then the product of the nonzero decimal digits of `n₀`
equals `10 ^ h`. -/
theorem nonzeroDigitProd_eq_ten_pow_of_variantStep {n₀ h : ℕ}
    (hstep : variantStep n₀ = 10 ^ (2 * h)) : nonzeroDigitProd n₀ = 10 ^ h := by
  rw [variantStep_def, mul_comm 2 h, pow_mul] at hstep
  exact Nat.pow_left_injective (by omega : 2 ≠ 0) hstep

private lemma prod_filter_ne_zero_eq_two_pow_mul_five_pow {L : List ℕ}
    (hL : ∀ d ∈ L, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ d = 8) :
    (L.filter (· ≠ 0)).prod =
      2 ^ (L.count 2 + 2 * L.count 4 + 3 * L.count 8) * 5 ^ (L.count 5) := by
  induction L with
  | nil => simp
  | cons d tl ih =>
    have htl : ∀ x ∈ tl, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 8 :=
      fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    have ih' := ih htl
    rcases hL d List.mem_cons_self with rfl | rfl | rfl | rfl | rfl | rfl
    · have hf : ((0 : ℕ) :: tl).filter (· ≠ 0) = tl.filter (· ≠ 0) :=
        List.filter_cons_of_neg (by decide)
      rw [hf, ih']
      simp
    · have hf : ((1 : ℕ) :: tl).filter (· ≠ 0) = 1 :: tl.filter (· ≠ 0) :=
        List.filter_cons_of_pos (by decide)
      rw [hf, List.prod_cons, one_mul, ih']
      simp
    · have hf : ((2 : ℕ) :: tl).filter (· ≠ 0) = 2 :: tl.filter (· ≠ 0) :=
        List.filter_cons_of_pos (by decide)
      rw [hf, List.prod_cons, ih', List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 4),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 8),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 5)]
      have hexp : tl.count 2 + 1 + 2 * tl.count 4 + 3 * tl.count 8 =
          (tl.count 2 + 2 * tl.count 4 + 3 * tl.count 8) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    · have hf : ((4 : ℕ) :: tl).filter (· ≠ 0) = 4 :: tl.filter (· ≠ 0) :=
        List.filter_cons_of_pos (by decide)
      rw [hf, List.prod_cons, ih',
        List.count_cons_of_ne (by decide : (4 : ℕ) ≠ 2),
        List.count_cons_self,
        List.count_cons_of_ne (by decide : (4 : ℕ) ≠ 8),
        List.count_cons_of_ne (by decide : (4 : ℕ) ≠ 5)]
      have hexp : tl.count 2 + 2 * (tl.count 4 + 1) + 3 * tl.count 8 =
          (tl.count 2 + 2 * tl.count 4 + 3 * tl.count 8) + 2 := by omega
      rw [hexp, pow_add]
      ring
    · have hf : ((5 : ℕ) :: tl).filter (· ≠ 0) = 5 :: tl.filter (· ≠ 0) :=
        List.filter_cons_of_pos (by decide)
      rw [hf, List.prod_cons, ih',
        List.count_cons_of_ne (by decide : (5 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (5 : ℕ) ≠ 4),
        List.count_cons_of_ne (by decide : (5 : ℕ) ≠ 8),
        List.count_cons_self, pow_succ']
      ring
    · have hf : ((8 : ℕ) :: tl).filter (· ≠ 0) = 8 :: tl.filter (· ≠ 0) :=
        List.filter_cons_of_pos (by decide)
      rw [hf, List.prod_cons, ih',
        List.count_cons_of_ne (by decide : (8 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (8 : ℕ) ≠ 4),
        List.count_cons_self,
        List.count_cons_of_ne (by decide : (8 : ℕ) ≠ 5)]
      have hexp : tl.count 2 + 2 * tl.count 4 + 3 * (tl.count 8 + 1) =
          (tl.count 2 + 2 * tl.count 4 + 3 * tl.count 8) + 3 := by omega
      rw [hexp, pow_add]
      ring

private lemma eq_of_two_pow_mul_five_pow_eq {a b h : ℕ}
    (heq : 2 ^ a * 5 ^ b = 2 ^ h * 5 ^ h) : b = h ∧ a = h := by
  have hb : b = h := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd5 : 5 ^ (b + 1) ∣ 2 ^ a * 5 ^ b := by
        rw [heq]
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 (Nat.succ_le_of_lt hlt)) (2 ^ h)
      rw [pow_succ'] at hdvd5
      have h5 : 5 ∣ 2 ^ a :=
        (Nat.mul_dvd_mul_iff_right (Nat.pow_pos (by omega : 0 < 5))).mp hdvd5
      have : 5 ∣ 2 := Nat.prime_five.dvd_of_dvd_pow h5
      omega
    · have hdvd5 : 5 ^ (h + 1) ∣ 2 ^ h * 5 ^ h := by
        rw [← heq]
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 (Nat.succ_le_of_lt hgt)) (2 ^ a)
      rw [pow_succ'] at hdvd5
      have h5 : 5 ∣ 2 ^ h :=
        (Nat.mul_dvd_mul_iff_right (Nat.pow_pos (by omega : 0 < 5))).mp hdvd5
      have : 5 ∣ 2 := Nat.prime_five.dvd_of_dvd_pow h5
      omega
  refine ⟨hb, ?_⟩
  subst hb
  have h2 : 2 ^ a = 2 ^ b :=
    Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < 5)) heq
  exact Nat.pow_right_injective (by omega : 1 < 2) h2

/-- If `variantStep n₀ = 10 ^ (2 * h)`, then every base-10 digit of `n₀` belongs to
`{0, 1, 2, 4, 5, 8}`, `digitCount n₀ 5 = h`, and
`digitCount n₀ 2 + 2 * digitCount n₀ 4 + 3 * digitCount n₀ 8 = h`. -/
theorem digits_char_of_variantStep_ten_pow {n₀ h : ℕ}
    (hstep : variantStep n₀ = 10 ^ (2 * h)) :
    (∀ d ∈ Nat.digits 10 n₀, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ d = 8) ∧
      digitCount n₀ 5 = h ∧
      digitCount n₀ 2 + 2 * digitCount n₀ 4 + 3 * digitCount n₀ 8 = h := by
  have hp : nonzeroDigitProd n₀ = 10 ^ h := nonzeroDigitProd_eq_ten_pow_of_variantStep hstep
  have hdigits : ∀ d ∈ Nat.digits 10 n₀, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ d = 8 := by
    intro d hd
    have hdlt : d < 10 := Nat.digits_lt_base (by omega : 1 < 10) hd
    by_cases hd0 : d = 0
    · exact Or.inl hd0
    · have hdvd : d ∣ 10 ^ h := hp ▸ nonzeroDigitProd_dvd_of_mem_digits hd hd0
      interval_cases d
      · exact absurd rfl hd0
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have h3 : 3 ∣ 10 := Nat.prime_three.dvd_of_dvd_pow hdvd
        omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have h3 : 3 ∣ 10 ^ h := dvd_trans (by decide : 3 ∣ 6) hdvd
        have h3' : 3 ∣ 10 := Nat.prime_three.dvd_of_dvd_pow h3
        omega
      · have h7 : 7 ∣ 10 := (by decide : Nat.Prime 7).dvd_of_dvd_pow hdvd
        omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · have h3 : 3 ∣ 10 ^ h := dvd_trans (by decide : 3 ∣ 9) hdvd
        have h3' : 3 ∣ 10 := Nat.prime_three.dvd_of_dvd_pow h3
        omega
  have hprod : 2 ^ (digitCount n₀ 2 + 2 * digitCount n₀ 4 + 3 * digitCount n₀ 8) *
      5 ^ (digitCount n₀ 5) = 2 ^ h * 5 ^ h := by
    have h1 := prod_filter_ne_zero_eq_two_pow_mul_five_pow hdigits
    rw [← nonzeroDigitProd_def, hp] at h1
    have h10 : (10 : ℕ) ^ h = 2 ^ h * 5 ^ h := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
    rw [digitCount_def, digitCount_def, digitCount_def, digitCount_def, ← h1, h10]
  obtain ⟨hc5, hc248⟩ := eq_of_two_pow_mul_five_pow_eq hprod
  exact ⟨hdigits, hc5, hc248⟩

/-- Conditional characterization of perfect squares in the variant happy-number sequence
(Onnis, Section 3): assuming `Conjecture1` and `BinarySquareConjecture`, every variant happy
square `n₀` is either `10 ^ (2 * h)` (reaching `1` in `≤ 1` step) or satisfies
`variantStep n₀ = 10 ^ (2 * h)` with `1 ≤ h`, digits in `{0, 1, 2, 4, 5, 8}`, and balanced
powers of `2` and `5`. -/
theorem square_variantHappy_classification (hconj : Conjecture1)
    (hbin : BinarySquareConjecture)
    {n₀ : ℕ} (hsq : ∃ r : ℕ, n₀ = r ^ 2) (hn₀ : IsVariantHappy n₀) :
    (∃ h : ℕ, n₀ = 10 ^ (2 * h)) ∨
      (∃ h : ℕ, 1 ≤ h ∧ variantStep n₀ = 10 ^ (2 * h) ∧
        (∀ d ∈ Nat.digits 10 n₀, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5 ∨ d = 8) ∧
        digitCount n₀ 5 = h ∧
        digitCount n₀ 2 + 2 * digitCount n₀ 4 + 3 * digitCount n₀ 8 = h) := by
  have hle : stepsToOne 2 n₀ ≤ 2 := square_stepsToOne_le_two_of_conjecture1 hconj hsq hn₀
  interval_cases hs : stepsToOne 2 n₀
  · left
    have hn1 : n₀ = 1 := (stepsToOne_eq_zero_iff hn₀).mp hs
    exact ⟨0, by simp [hn1]⟩
  · left
    have h1 : variantStep^[1] n₀ = 1 := hs ▸ iterate_stepsToOne_eq_one hn₀
    simp only [Function.iterate_one] at h1
    exact (binarySquareConjecture_iff.mp hbin) n₀ hn₀.1 hsq
      (hasBinaryDigits_of_variantStep_eq_one h1)
  · right
    have hn1 : n₀ ≠ 1 := by
      intro h
      rw [h, stepsToOne_one] at hs
      omega
    have hstep_steps : stepsToOne 2 (variantStep n₀) = 1 := by
      have hrec := stepsToOne_powVariantStep (e := 2) hn₀ hn1
      rw [powVariantStep_two, hs] at hrec
      omega
    have hv_vh : IsVariantHappy (variantStep n₀) :=
      (isVariantHappy_variantStep_iff hn₀.1).mpr hn₀
    have hv1 : variantStep (variantStep n₀) = 1 := by
      have h1 := iterate_stepsToOne_eq_one (e := 2) hv_vh
      rw [powVariantStep_two_eq, hstep_steps, Function.iterate_one] at h1
      exact h1
    obtain ⟨h, hstep⟩ := (binarySquareConjecture_iff.mp hbin) (variantStep n₀) (variantStep_pos n₀)
      ⟨nonzeroDigitProd n₀, variantStep_def n₀⟩ (hasBinaryDigits_of_variantStep_eq_one hv1)
    have hh1 : 1 ≤ h := by
      by_contra hh0
      have hz : h = 0 := by omega
      rw [hz, mul_zero, pow_zero] at hstep
      have hle1 : stepsToOne 2 n₀ ≤ 1 :=
        stepsToOne_le_of_iterate_eq_one (e := 2) (s := 1) (by simpa using hstep)
      omega
    obtain ⟨hd, hc5, hc248⟩ := digits_char_of_variantStep_ten_pow hstep
    exact ⟨h, hh1, hstep, hd, hc5, hc248⟩

/-! ### Section 3 Example: `7152` -/

/-- `variantStep (7152 ^ 2) = 10 ^ 4` (since `7152 ^ 2 = 51151104` has nonzero digit product
`5 * 1 * 1 * 5 * 1 * 1 * 4 = 100`). -/
theorem variantStep_7152_sq : variantStep (7152 ^ 2) = 10 ^ 4 := by
  decide

/-- `7152 ^ 2` reaches `1` in `2` variant happy-number steps (`7152 ^ 2 → 10 ^ 4 → 1`). -/
theorem stepsToOne_7152_sq : stepsToOne 2 (7152 ^ 2) = 2 := by
  apply stepsToOne_eq_of_forall_ne (by decide)
  intro t ht
  interval_cases t <;> decide

private lemma not_dvd_prod_of_lt_ten {p : ℕ} (hp : p.Prime) (hp10 : 10 ≤ p) {L : List ℕ}
    (hL : ∀ d ∈ L, 0 < d ∧ d < 10) : ¬ (p ∣ L.prod) := by
  induction L with
  | nil =>
    simp only [List.prod_nil]
    exact hp.not_dvd_one
  | cons d tl ih =>
    rw [List.prod_cons, hp.dvd_mul, not_or]
    refine ⟨?_, ih (fun x hx ↦ hL x (List.mem_cons_of_mem d hx))⟩
    intro hdvd
    obtain ⟨hdpos, hdlt⟩ := hL d List.mem_cons_self
    have hle : p ≤ d := Nat.le_of_dvd hdpos hdvd
    omega

/-- No natural number `m` satisfies `nonzeroDigitProd m = 7152`, because `149 ∣ 7152` while
every prime factor of `nonzeroDigitProd m` divides a nonzero decimal digit `< 10`. -/
theorem not_exists_nonzeroDigitProd_eq_7152 : ¬ ∃ m : ℕ, nonzeroDigitProd m = 7152 := by
  rintro ⟨m, hm⟩
  have h149 : 149 ∣ ((Nat.digits 10 m).filter (· ≠ 0)).prod := by
    rw [← nonzeroDigitProd_def, hm]
    decide
  refine not_dvd_prod_of_lt_ten (by decide : Nat.Prime 149) (by omega) ?_ h149
  intro d hd
  simp only [List.mem_filter, decide_eq_true_eq] at hd
  exact ⟨Nat.pos_of_ne_zero hd.2, Nat.digits_lt_base (by omega : 1 < 10) hd.1⟩

/-! ### Section 4: Theorem 1 and Fourth-Last-Iterate Equivalence -/

/-- Theorem 1 of Onnis (`arXiv:2203.03381v1`, Section 4): assuming `Conjecture1`, every variant
happy number `k` converges to `1` in at most `3` steps. -/
theorem theorem1_of_conjecture1 (hconj : Conjecture1) {k : ℕ} (hk : IsVariantHappy k) :
    stepsToOne 2 k ≤ 3 := by
  by_contra hgt
  simp only [Nat.not_le] at hgt
  exact hconj (variantStep^[stepsToOne 2 k - 3] k)
    (exists_sq_tail_of_four_le_stepsToOne hgt)
    (isVariantHappy_tail_of_three_le_stepsToOne hk (by omega))
    (stepsToOne_tail_of_three_le_stepsToOne hk (by omega))

/-- Equivalence of Theorem 1 with the fourth-last iterate `variantStep^[stepsToOne 2 k - 3] k`
not being a perfect square (Section 4, under `Conjecture1`). Note that `Conjecture1` is used
on the forward implication at `stepsToOne 2 k = 3` (since `stepsToOne 2 k - 3 = 0` gives the
starting term `k`, which `Conjecture1` forbids from being a perfect square). -/
theorem theorem1_iff_fourth_last_not_square (hconj : Conjecture1) :
    (∀ k : ℕ, IsVariantHappy k → stepsToOne 2 k ≤ 3) ↔
      (∀ k : ℕ, IsVariantHappy k → 3 ≤ stepsToOne 2 k →
        ¬ ∃ r : ℕ, variantStep^[stepsToOne 2 k - 3] k = r ^ 2) := by
  constructor
  · intro h1 k hk hs hsq
    have heq3 : stepsToOne 2 k = 3 := Nat.le_antisymm (h1 k hk) hs
    rw [heq3, Nat.sub_self, Function.iterate_zero, id_eq] at hsq
    exact hconj k hsq hk heq3
  · intro hnot k hk
    by_contra hgt
    simp only [Nat.not_le] at hgt
    exact hnot k hk (by omega) (exists_sq_tail_of_four_le_stepsToOne hgt)

/-- Unconditional equivalence of `Conjecture1 ∧ (∀ k, IsVariantHappy k → stepsToOne 2 k ≤ 3)`
with avoiding squares at `variantStep^[stepsToOne 2 k - 3] k` for all `k` with
`3 ≤ stepsToOne 2 k`. -/
theorem theorem1_and_conjecture1_iff_fourth_last_not_square :
    (Conjecture1 ∧ ∀ k : ℕ, IsVariantHappy k → stepsToOne 2 k ≤ 3) ↔
      (∀ k : ℕ, IsVariantHappy k → 3 ≤ stepsToOne 2 k →
        ¬ ∃ r : ℕ, variantStep^[stepsToOne 2 k - 3] k = r ^ 2) := by
  constructor
  · rintro ⟨hconj, h1⟩
    exact (theorem1_iff_fourth_last_not_square hconj).mp h1
  · intro hnot
    refine ⟨?_, ?_⟩
    · intro n₀ hsq hn₀ hs3
      have h3 : 3 ≤ stepsToOne 2 n₀ := by omega
      have hsq' : ∃ r : ℕ, variantStep^[stepsToOne 2 n₀ - 3] n₀ = r ^ 2 := by
        simpa [hs3] using hsq
      exact hnot n₀ hn₀ h3 hsq'
    · intro k hk
      by_contra hgt
      simp only [Nat.not_le] at hgt
      exact hnot k hk (by omega) (exists_sq_tail_of_four_le_stepsToOne hgt)

/-- Unconditional equivalence restricted to trajectories with `4 ≤ stepsToOne 2 k`, where the
fourth-last iterate is strictly preceded by an earlier step `n_{k-4}`. -/
theorem theorem1_iff_fourth_last_not_square_of_four_le :
    (∀ k : ℕ, IsVariantHappy k → stepsToOne 2 k ≤ 3) ↔
      (∀ k : ℕ, IsVariantHappy k → 4 ≤ stepsToOne 2 k →
        ¬ ∃ r : ℕ, variantStep^[stepsToOne 2 k - 3] k = r ^ 2) := by
  constructor
  · intro h1 k hk hs4
    have hle3 := h1 k hk
    omega
  · intro hnot k hk
    by_contra hgt
    simp only [Nat.not_le] at hgt
    exact hnot k hk hgt (exists_sq_tail_of_four_le_stepsToOne hgt)

end Papers.arxiv_2203_03381
