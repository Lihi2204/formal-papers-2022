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

public import Papers.arxiv_2203_03381.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Binary-Digit Structure of the Penultimate Iterate

Formalization of Section 2 (`Lemma 1`) of Luca Onnis, *"On a variant of the happy numbers and
their generalizations"*, `arXiv:2203.03381v1` (`math.GM`, 2022), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_03381.hasBinaryDigits_of_variantStep_eq_one`,
  `Papers.arxiv_2203_03381.variantStep_eq_one_iff_hasBinaryDigits`,
  `Papers.arxiv_2203_03381.hasBinaryDigits_penultimate`: binary-digit characterization of
  `variantStep n = 1` and of the penultimate iterate when `stepsToOne 2 k ≥ 1`.
- `Papers.arxiv_2203_03381.isSevenSmooth_nonzeroDigitProd`,
  `Papers.arxiv_2203_03381.isSevenSmooth_variantStep`: 7-smoothness of `nonzeroDigitProd n`
  and `variantStep n`.
- `Papers.arxiv_2203_03381.IsNonPowTenBinarySquare`,
  `Papers.arxiv_2203_03381.mod_ten_eq_one_of_min_nonPowTen_binary_square`,
  `Papers.arxiv_2203_03381.mod_hundred_eq_one_of_binary_square`,
  `Papers.arxiv_2203_03381.root_mod_hundred_of_sq_mod_hundred`,
  `Papers.arxiv_2203_03381.nine_dvd_digitCount_one`,
  `Papers.arxiv_2203_03381.eq_nine_pow_mul_fortyNine_pow`,
  `Papers.arxiv_2203_03381.parity_and_mod_hundred_nine_fortyNine`,
  `Papers.arxiv_2203_03381.nine_pow_mul_fortyNine_pow_mod_hundred_iff`,
  `Papers.arxiv_2203_03381.mod_thousand_eq_one_of_binary_square`: congruence and factorization
  properties of hypothetical non-power-of-10 squares with binary digits.
- `Papers.arxiv_2203_03381.BinarySquareConjecture`,
  `Papers.arxiv_2203_03381.penultimate_eq_ten_pow_two_mul`,
  `Papers.arxiv_2203_03381.not_unqualified_lemma1`: conditional $10^{2h}$ form of the
  penultimate iterate (`stepsToOne 2 k ≥ 2`) and 1-step counterexamples `11`, `10`.
- `Papers.arxiv_2203_03381.nine_pow_ten_mul_fortyNine_mod_billion`,
  `Papers.arxiv_2203_03381.digits_length_nine_pow_ten_mul_fortyNine`: modular periodicity
  modulo $10^9$ and the $5{,}643{,}470$-digit example at $t = 1$.

## Source correspondence

- Section 2 (`Lemma 1`): `hasBinaryDigits_of_variantStep_eq_one`,
  `variantStep_eq_one_of_hasBinaryDigits`, `variantStep_eq_one_iff_hasBinaryDigits`,
  `hasBinaryDigits_penultimate`, `isSevenSmooth_nonzeroDigitProd`,
  `isSevenSmooth_variantStep`, `IsNonPowTenBinarySquare`,
  `mod_ten_eq_one_of_min_nonPowTen_binary_square`, `mod_hundred_eq_one_of_binary_square`,
  `root_mod_hundred_of_sq_mod_hundred`, `nine_dvd_digitCount_one`,
  `eq_nine_pow_mul_fortyNine_pow`, `parity_of_nine_pow_mul_fortyNine_pow_mod_ten`,
  `nine_pow_ten_mul_add_five_mul_fortyNine_mod_hundred`,
  `nine_pow_ten_mul_fortyNine_even_mod_hundred`, `nine_pow_mul_fortyNine_pow_mod_hundred_iff`,
  `parity_and_mod_hundred_nine_fortyNine`, `mod_thousand_eq_one_of_binary_square`,
  `BinarySquareConjecture`, `penultimate_eq_ten_pow_two_mul`, `stepsToOne_eleven`,
  `eleven_ne_ten_pow_two_mul`, `stepsToOne_ten`, `ten_ne_ten_pow_two_mul`,
  `not_unqualified_lemma1`, `nine_pow_ten_mul_fortyNine_mod_billion`,
  `digits_length_nine_pow_ten_mul_fortyNine`.

## Formalization Notes

Lemma 1 (`main.tex`, Section 2) does not hold unconditionally at
`stepsToOne 2 k = 1` (disproved by `k = 11` and `k = 10` in `stepsToOne_eleven`,
`eleven_ne_ten_pow_two_mul`, `stepsToOne_ten`, `ten_ne_ten_pow_two_mul`, and
`not_unqualified_lemma1`) and depends on the open binary-square problem
(`BinarySquareConjecture`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_03381

/-! ### Binary Digits of the Penultimate Iterate -/

/-- If `variantStep n = 1`, then every base-10 digit of `n` is `0` or `1`. -/
theorem hasBinaryDigits_of_variantStep_eq_one {n : ℕ} (h : variantStep n = 1) :
    HasBinaryDigits n := by
  rw [variantStep_def] at h
  have hp : nonzeroDigitProd n = 1 := by nlinarith
  intro d hd
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  · have hdvd : d ∣ nonzeroDigitProd n := nonzeroDigitProd_dvd_of_mem_digits hd hd0
    rw [hp] at hdvd
    exact Or.inr (Nat.dvd_one.mp hdvd)

/-- Conversely, if every base-10 digit of `n` is `0` or `1`, then `variantStep n = 1`. -/
theorem variantStep_eq_one_of_hasBinaryDigits {n : ℕ} (h : HasBinaryDigits n) :
    variantStep n = 1 := by
  rw [variantStep_def, nonzeroDigitProd_def]
  have hprod : ((Nat.digits 10 n).filter (· ≠ 0)).prod = 1 := by
    apply List.prod_eq_one
    intro d hd
    simp only [List.mem_filter, decide_eq_true_eq] at hd
    rcases h d hd.1 with rfl | rfl
    · exact False.elim (hd.2 rfl)
    · rfl
  rw [hprod, one_pow]

/-- `variantStep n = 1` holds if and only if every base-10 digit of `n` is `0` or `1`. -/
theorem variantStep_eq_one_iff_hasBinaryDigits (n : ℕ) :
    variantStep n = 1 ↔ HasBinaryDigits n :=
  ⟨hasBinaryDigits_of_variantStep_eq_one, variantStep_eq_one_of_hasBinaryDigits⟩

/-- If `k` is a variant happy number taking at least `1` step to reach `1`, then the penultimate
iterate `variantStep^[stepsToOne 2 k - 1] k` has only `0` and `1` as base-10 digits. -/
theorem hasBinaryDigits_penultimate {k : ℕ} (hk : IsVariantHappy k)
    (hs : 1 ≤ stepsToOne 2 k) : HasBinaryDigits (variantStep^[stepsToOne 2 k - 1] k) := by
  have h1 : (powVariantStep 2)^[stepsToOne 2 k] k = 1 := iterate_stepsToOne_eq_one hk
  have hfn : powVariantStep 2 = variantStep := funext powVariantStep_two
  rw [hfn] at h1
  have hstep : stepsToOne 2 k = (stepsToOne 2 k - 1) + 1 := by omega
  rw [hstep, Function.iterate_succ_apply'] at h1
  exact hasBinaryDigits_of_variantStep_eq_one h1

/-! ### 7-Smoothness of `nonzeroDigitProd` and `variantStep` -/

private lemma isSevenSmooth_list_prod {L : List ℕ} (hL : ∀ d ∈ L, d < 10) :
    IsSevenSmooth (L.filter (· ≠ 0)).prod := by
  induction L with
  | nil =>
    intro p hp hdvd
    simp only [List.filter_nil, List.prod_nil] at hdvd
    exact False.elim (hp.not_dvd_one hdvd)
  | cons d tl ih =>
    have htl : ∀ x ∈ tl, x < 10 := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    have hd10 : d < 10 := hL d List.mem_cons_self
    by_cases hd0 : d = 0
    · subst hd0
      simpa using ih htl
    · have hf : (d :: tl).filter (· ≠ 0) = d :: tl.filter (· ≠ 0) :=
        List.filter_cons_of_pos (by simp [hd0])
      rw [hf, List.prod_cons]
      intro p hp hdvd
      rcases hp.dvd_mul.mp hdvd with hpd | hptl
      · have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
        interval_cases d <;> interval_cases p <;> simp_all (config := { decide := true })
      · exact ih htl p hp hptl

/-- Every prime factor of `nonzeroDigitProd n` lies in `{2, 3, 5, 7}`. -/
theorem isSevenSmooth_nonzeroDigitProd (n : ℕ) : IsSevenSmooth (nonzeroDigitProd n) := by
  rw [nonzeroDigitProd_def]
  exact isSevenSmooth_list_prod (fun d hd ↦ Nat.digits_lt_base (by omega) hd)

/-- Every prime factor of `variantStep n` lies in `{2, 3, 5, 7}`. -/
theorem isSevenSmooth_variantStep (n : ℕ) : IsSevenSmooth (variantStep n) := by
  rw [variantStep_def]
  intro p hp hdvd
  exact isSevenSmooth_nonzeroDigitProd n p hp (hp.dvd_of_dvd_pow hdvd)

/-! ### Minimal Non-Power-of-10 Binary Square Congruences -/

/-- A positive integer `n` is a non-power-of-10 binary square if `0 < n`, `n = d ^ 2` for some
`d`, all base-10 digits of `n` lie in `{0, 1}`, and `n` is not of the form `10 ^ f`. -/
@[nolint defsWithUnderscore]
def IsNonPowTenBinarySquare (n : ℕ) : Prop :=
  0 < n ∧ (∃ d : ℕ, n = d ^ 2) ∧ HasBinaryDigits n ∧ ¬ ∃ f : ℕ, n = 10 ^ f

@[simp]
theorem isNonPowTenBinarySquare_iff (n : ℕ) :
    IsNonPowTenBinarySquare n ↔
      0 < n ∧ (∃ d : ℕ, n = d ^ 2) ∧ HasBinaryDigits n ∧ ¬ ∃ f : ℕ, n = 10 ^ f :=
  Iff.rfl

/-- Any minimal positive non-power-of-10 square with base-10 digits in `{0, 1}` must satisfy
`N % 10 = 1` (since `N % 10 = 0` allows dividing `N` by `100` to obtain a smaller example). -/
theorem mod_ten_eq_one_of_min_nonPowTen_binary_square {N : ℕ}
    (hN : IsNonPowTenBinarySquare N) (hmin : ∀ m < N, ¬ IsNonPowTenBinarySquare m) :
    N % 10 = 1 := by
  rcases hN with ⟨hpos, ⟨d, hsq⟩, hbin, hnotpow⟩
  have hdigN : Nat.digits 10 N = (N % 10) :: Nat.digits 10 (N / 10) :=
    Nat.digits_eq_cons_digits_div (by omega) (Nat.ne_of_gt hpos)
  have hlast : N % 10 = 0 ∨ N % 10 = 1 := by
    apply hbin (N % 10)
    rw [hdigN]
    exact List.mem_cons_self
  rcases hlast with h0 | h1
  · exfalso
    have hdvd10 : 10 ∣ d ^ 2 := by rw [← hsq]; exact Nat.dvd_of_mod_eq_zero h0
    have hdvd2 : 2 ∣ d := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 10) hdvd10)
    have hdvd5 : 5 ∣ d := Nat.prime_five.dvd_of_dvd_pow (dvd_trans (by decide : 5 ∣ 10) hdvd10)
    obtain ⟨d₁, rfl⟩ :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) hdvd2 hdvd5
    have hN100 : N = 100 * d₁ ^ 2 := by rw [hsq]; ring
    set m := d₁ ^ 2
    have hmpos : 0 < m := by
      by_contra hm0
      simp only [Nat.not_lt, Nat.le_zero] at hm0
      rw [hm0, mul_zero] at hN100
      omega
    refine hmin m (by omega) ⟨hmpos, ⟨d₁, rfl⟩, ?_, ?_⟩
    · intro x hx
      have hdiv1 : N / 10 = 10 * m := by omega
      have hdig2 : Nat.digits 10 (10 * m) = 0 :: Nat.digits 10 m := by
        rw [Nat.digits_eq_cons_digits_div (by omega) (by omega)]
        simp [show (10 * m) % 10 = 0 by omega, show (10 * m) / 10 = m by omega]
      apply hbin x
      rw [hdigN, hdiv1, hdig2]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    · rintro ⟨f, hf⟩
      apply hnotpow
      exact ⟨f + 2, by rw [hN100, hf, pow_add]; ring⟩
  · exact h1

/-- Any square `N = d ^ 2` with binary base-10 digits and `N % 10 = 1` satisfies `N % 100 = 1`
(ruling out `N % 100 = 11` since `11 ≡ 3 (mod 4)`). -/
theorem mod_hundred_eq_one_of_binary_square {N d : ℕ} (hsq : N = d ^ 2)
    (hbin : HasBinaryDigits N) (hmod10 : N % 10 = 1) : N % 100 = 1 := by
  have hdigN : Nat.digits 10 N = (N % 10) :: Nat.digits 10 (N / 10) :=
    Nat.digits_eq_cons_digits_div (by omega) (by omega)
  have htens : (N / 10) % 10 = 0 ∨ (N / 10) % 10 = 1 := by
    by_cases hdiv0 : N / 10 = 0
    · left; simp [hdiv0]
    · apply hbin ((N / 10) % 10)
      rw [hdigN, Nat.digits_eq_cons_digits_div (by omega) hdiv0]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  have hmod100 : N % 100 = 1 ∨ N % 100 = 11 := by omega
  rcases hmod100 with h1 | h11
  · exact h1
  · exfalso
    have hmod4 : N % 4 = 3 := by omega
    rw [hsq, Nat.pow_mod] at hmod4
    have hr : d % 4 < 4 := Nat.mod_lt d (by omega)
    set r := d % 4
    interval_cases r <;> omega

/-- If `d ^ 2 % 100 = 1`, then `d % 100 ∈ {1, 49, 51, 99}`, and hence neither `2` nor `5`
divides `d`. -/
theorem root_mod_hundred_of_sq_mod_hundred {d : ℕ} (h : d ^ 2 % 100 = 1) :
    (d % 100 = 1 ∨ d % 100 = 49 ∨ d % 100 = 51 ∨ d % 100 = 99) ∧ ¬ 2 ∣ d ∧ ¬ 5 ∣ d := by
  rw [Nat.pow_mod] at h
  have hr : d % 100 < 100 := Nat.mod_lt d (by omega)
  set r := d % 100
  have hcases : r = 1 ∨ r = 49 ∨ r = 51 ∨ r = 99 := by
    interval_cases r <;> simp_all (config := { decide := true })
  refine ⟨hcases, ?_, ?_⟩ <;> omega

private lemma mod_nine_eq_digits_sum_mod_nine (n : ℕ) :
    n % 9 = (Nat.digits 10 n).sum % 9 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.digits_eq_cons_digits_div (by omega) hn, List.sum_cons]
      have hih := ih (n / 10) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega))
      omega

private lemma digits_sum_eq_digitCount_one_of_forall {L : List ℕ} (hL : ∀ d ∈ L, d = 0 ∨ d = 1) :
    L.sum = L.count 1 := by
  induction L with
  | nil => simp
  | cons d tl ih =>
    have htl : ∀ x ∈ tl, x = 0 ∨ x = 1 := fun x hx ↦ hL x (List.mem_cons_of_mem d hx)
    rcases hL d List.mem_cons_self with rfl | rfl
    · simp [ih htl]
    · simp [ih htl, Nat.add_comm]

/-- If `N` has only `0` and `1` as base-10 digits and `9 ∣ N`, then the count of digit `1` in
`N` is divisible by `9`. -/
theorem nine_dvd_digitCount_one {N : ℕ} (hbin : HasBinaryDigits N) (h9 : 9 ∣ N) :
    9 ∣ digitCount N 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, digitCount_def, ← digits_sum_eq_digitCount_one_of_forall hbin,
    ← mod_nine_eq_digits_sum_mod_nine]
  exact Nat.dvd_iff_mod_eq_zero.mp h9

/-- Any 7-smooth square `N = d ^ 2` not divisible by `2` or `5` has the form `9 ^ a * 49 ^ b`
for some `a, b : ℕ`. -/
theorem eq_nine_pow_mul_fortyNine_pow {N d : ℕ} (hsq : N = d ^ 2) (h7 : IsSevenSmooth N)
    (h2 : ¬ 2 ∣ N) (h5 : ¬ 5 ∣ N) : ∃ a b : ℕ, N = 9 ^ a * 49 ^ b := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [hsq] at h2
    exact h2 (dvd_zero 2)
  have hsupp : d.factorization.support ⊆ ({3, 7} : Finset ℕ) := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rcases hp with ⟨hprime, hpd, _⟩
    have hpN : p ∣ N := by rw [hsq]; exact dvd_pow hpd (by omega)
    rcases h7 p hprime hpN with rfl | rfl | rfl | rfl
    · exact False.elim (h2 hpN)
    · simp
    · exact False.elim (h5 hpN)
    · simp
  set a := d.factorization 3
  set b := d.factorization 7
  have hprod : d = 3 ^ a * 7 ^ b := by
    have hfac := Nat.prod_factorization_pow_eq_self hd0
    rw [Finsupp.prod_of_support_subset d.factorization hsupp _ (fun _ _ ↦ pow_zero _),
      Finset.prod_pair (by omega : (3 : ℕ) ≠ 7)] at hfac
    exact hfac.symm
  refine ⟨a, b, ?_⟩
  calc
    N = (3 ^ a * 7 ^ b) ^ 2 := by rw [hsq, hprod]
    _ = (3 ^ 2) ^ a * (7 ^ 2) ^ b := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2, pow_mul, pow_mul]
    _ = 9 ^ a * 49 ^ b := by norm_num

private lemma pow_mod_ten_eq (c : ℕ) (hc : c ^ 2 % 10 = 1) (n : ℕ) :
    c ^ n % 10 = if n % 2 = 0 then 1 else c % 10 := by
  have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  have heven : c ^ (2 * (n / 2)) % 10 = 1 := by rw [pow_mul, Nat.pow_mod, hc]; norm_num
  conv_lhs => rw [hdiv, pow_add, Nat.mul_mod, heven]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]

/-- If `(9 ^ a * 49 ^ b) % 10 = 1`, then `a` and `b` have the same parity. -/
theorem parity_of_nine_pow_mul_fortyNine_pow_mod_ten {a b : ℕ}
    (hmod10 : (9 ^ a * 49 ^ b) % 10 = 1) : a % 2 = b % 2 := by
  rw [Nat.mul_mod, pow_mod_ten_eq 9 (by norm_num) a, pow_mod_ten_eq 49 (by norm_num) b] at hmod10
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all

private lemma nine_pow_ten_mul_mod_hundred (t : ℕ) : 9 ^ (10 * t) % 100 = 1 := by
  rw [pow_mul, Nat.pow_mod]; norm_num

private lemma fortyNine_pow_two_mul_mod_hundred (r : ℕ) : 49 ^ (2 * r) % 100 = 1 := by
  rw [pow_mul, Nat.pow_mod]; norm_num

/-- Every odd-exponent family `9 ^ (10 * t + 5) * 49 ^ (2 * r + 1)` is congruent to `1` modulo
`100`. -/
theorem nine_pow_ten_mul_add_five_mul_fortyNine_mod_hundred (t r : ℕ) :
    (9 ^ (10 * t + 5) * 49 ^ (2 * r + 1)) % 100 = 1 := by
  have hrew : 9 ^ (10 * t + 5) * 49 ^ (2 * r + 1) =
      (9 ^ (10 * t) * 49 ^ (2 * r)) * (9 ^ 5 * 49) := by ring
  rw [hrew, Nat.mul_mod, Nat.mul_mod (9 ^ (10 * t)), nine_pow_ten_mul_mod_hundred,
    fortyNine_pow_two_mul_mod_hundred]
  norm_num

/-- Every even-exponent family `9 ^ (10 * t) * 49 ^ (2 * r)` is congruent to `1` modulo `100`. -/
theorem nine_pow_ten_mul_fortyNine_even_mod_hundred (t r : ℕ) :
    (9 ^ (10 * t) * 49 ^ (2 * r)) % 100 = 1 := by
  rw [Nat.mul_mod, nine_pow_ten_mul_mod_hundred, fortyNine_pow_two_mul_mod_hundred]

/-- `(9 ^ a * 49 ^ b) % 100 = 1` holds if and only if either `(a, b) = (10 * t + 5, 2 * r + 1)`
or `(a, b) = (10 * t, 2 * r)` for some `t, r : ℕ`. -/
theorem nine_pow_mul_fortyNine_pow_mod_hundred_iff (a b : ℕ) :
    (9 ^ a * 49 ^ b) % 100 = 1 ↔
      (∃ t r : ℕ, a = 10 * t + 5 ∧ b = 2 * r + 1) ∨
        (∃ t r : ℕ, a = 10 * t ∧ b = 2 * r) := by
  constructor
  · intro h100
    have ha : a = 10 * (a / 10) + a % 10 := (Nat.div_add_mod a 10).symm
    have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
    have hred : (9 ^ (a % 10) * 49 ^ (b % 2)) % 100 = 1 := by
      have hrew : 9 ^ a * 49 ^ b =
          (9 ^ (10 * (a / 10)) * 49 ^ (2 * (b / 2))) * (9 ^ (a % 10) * 49 ^ (b % 2)) := by
        conv_lhs => rw [ha, hb, pow_add, pow_add]
        ring
      rw [hrew, Nat.mul_mod, Nat.mul_mod (9 ^ (10 * (a / 10))),
        nine_pow_ten_mul_mod_hundred, fortyNine_pow_two_mul_mod_hundred] at h100
      simpa using h100
    have hra : a % 10 < 10 := Nat.mod_lt a (by omega)
    have hrb : b % 2 < 2 := Nat.mod_lt b (by omega)
    set ra := a % 10
    set rb := b % 2
    have hcases : (ra = 0 ∧ rb = 0) ∨ (ra = 5 ∧ rb = 1) := by
      revert hred
      interval_cases ra <;> interval_cases rb <;> decide
    rcases hcases with ⟨hra0, hrb0⟩ | ⟨hra5, hrb1⟩
    · exact Or.inr ⟨a / 10, b / 2, by omega, by omega⟩
    · exact Or.inl ⟨a / 10, b / 2, by omega, by omega⟩
  · rintro (⟨t, r, rfl, rfl⟩ | ⟨t, r, rfl, rfl⟩)
    · exact nine_pow_ten_mul_add_five_mul_fortyNine_mod_hundred t r
    · exact nine_pow_ten_mul_fortyNine_even_mod_hundred t r

/-- If `9 ^ a * 49 ^ b` has binary base-10 digits and ends in `1`, then `a % 2 = b % 2` and
`(9 ^ a * 49 ^ b) % 100 = 1`. -/
theorem parity_and_mod_hundred_nine_fortyNine {a b : ℕ}
    (hbin : HasBinaryDigits (9 ^ a * 49 ^ b)) (hmod10 : (9 ^ a * 49 ^ b) % 10 = 1) :
    a % 2 = b % 2 ∧ (9 ^ a * 49 ^ b) % 100 = 1 := by
  refine ⟨parity_of_nine_pow_mul_fortyNine_pow_mod_ten hmod10, ?_⟩
  have hsq : 9 ^ a * 49 ^ b = (3 ^ a * 7 ^ b) ^ 2 := by
    calc
      9 ^ a * 49 ^ b = (3 ^ 2) ^ a * (7 ^ 2) ^ b := by norm_num
      _ = (3 ^ a * 7 ^ b) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 a, mul_comm 2 b, pow_mul, pow_mul]
  exact mod_hundred_eq_one_of_binary_square hsq hbin hmod10

/-- Any square `N = d ^ 2` with binary base-10 digits and `N % 100 = 1` satisfies
`N % 1000 = 1` (ruling out `N % 1000 = 101` since `101 ≡ 5 (mod 8)`). -/
theorem mod_thousand_eq_one_of_binary_square {N d : ℕ} (hsq : N = d ^ 2)
    (hbin : HasBinaryDigits N) (hmod100 : N % 100 = 1) : N % 1000 = 1 := by
  have hdigN : Nat.digits 10 N = (N % 10) :: Nat.digits 10 (N / 10) :=
    Nat.digits_eq_cons_digits_div (by omega) (by omega)
  have hhund : (N / 100) % 10 = 0 ∨ (N / 100) % 10 = 1 := by
    by_cases hdiv10 : N / 10 = 0
    · left; rw [← Nat.div_div_eq_div_mul N 10 10, hdiv10]
    · have hdig10 : Nat.digits 10 (N / 10) =
          ((N / 10) % 10) :: Nat.digits 10 (N / 10 / 10) :=
        Nat.digits_eq_cons_digits_div (by omega) hdiv10
      by_cases hdiv100 : N / 100 = 0
      · left; simp [hdiv100]
      · apply hbin ((N / 100) % 10)
        rw [hdigN, hdig10, Nat.div_div_eq_div_mul N 10 10,
          Nat.digits_eq_cons_digits_div (by omega) hdiv100]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hmod1000 : N % 1000 = 1 ∨ N % 1000 = 101 := by omega
  rcases hmod1000 with h1 | h101
  · exact h1
  · exfalso
    have hmod8 : N % 8 = 5 := by omega
    rw [hsq, Nat.pow_mod] at hmod8
    have hr : d % 8 < 8 := Nat.mod_lt d (by omega)
    set r := d % 8
    interval_cases r <;> omega

/-! ### Open Binary-Square Problem and Conditional Penultimate Characterization -/

/-- Open conjecture in base-10 arithmetic: every positive perfect square whose decimal digits lie
in `{0, 1}` is an even power of `10`. -/
@[nolint defsWithUnderscore]
def BinarySquareConjecture : Prop :=
  ∀ n : ℕ, 0 < n → (∃ d : ℕ, n = d ^ 2) → HasBinaryDigits n → ∃ h : ℕ, n = 10 ^ (2 * h)

theorem binarySquareConjecture_iff :
    BinarySquareConjecture ↔
      ∀ n : ℕ, 0 < n → (∃ d : ℕ, n = d ^ 2) → HasBinaryDigits n → ∃ h : ℕ, n = 10 ^ (2 * h) :=
  Iff.rfl

/-- Assuming `BinarySquareConjecture`, for every variant happy number `k` requiring at least `2`
iterations to reach `1`, the penultimate iterate equals `10 ^ (2 * h)` for some `h ≥ 1`. -/
theorem penultimate_eq_ten_pow_two_mul (hconj : BinarySquareConjecture) {k : ℕ}
    (hk : IsVariantHappy k) (hs : 2 ≤ stepsToOne 2 k) :
    ∃ h : ℕ, 1 ≤ h ∧ variantStep^[stepsToOne 2 k - 1] k = 10 ^ (2 * h) := by
  set n₀ := variantStep^[stepsToOne 2 k - 1] k
  have hbin : HasBinaryDigits n₀ := hasBinaryDigits_penultimate hk (by omega)
  have hstep : stepsToOne 2 k - 1 = (stepsToOne 2 k - 2) + 1 := by omega
  have hn₀_eq : n₀ = variantStep (variantStep^[stepsToOne 2 k - 2] k) := by
    dsimp [n₀]; rw [hstep, Function.iterate_succ_apply']
  obtain ⟨h, hh⟩ := hconj n₀ (by rw [hn₀_eq]; exact variantStep_pos _)
    ⟨nonzeroDigitProd (variantStep^[stepsToOne 2 k - 2] k), by rw [hn₀_eq, variantStep_def]⟩ hbin
  refine ⟨h, ?_, hh⟩
  by_contra hh0
  simp only [Nat.not_le, Nat.lt_one_iff] at hh0
  rw [hh0, mul_zero, pow_zero] at hh
  have hfn : powVariantStep 2 = variantStep := funext powVariantStep_two
  have hne := iterate_ne_one_of_lt_stepsToOne hk (by omega : stepsToOne 2 k - 1 < stepsToOne 2 k)
  rw [hfn] at hne
  exact hne hh

/-! ### One-Step Boundary Counterexamples (`k = 11` and `k = 10`) -/

/-- `11` is a variant happy number reaching `1` in `1` step (`11 → 1`). -/
theorem stepsToOne_eleven : stepsToOne 2 11 = 1 := by
  apply stepsToOne_eq_of_forall_ne (by decide)
  intro t ht
  interval_cases t
  decide

/-- `11` is not of the form `10 ^ (2 * h)` for any `h : ℕ`. -/
theorem eleven_ne_ten_pow_two_mul (h : ℕ) : 11 ≠ 10 ^ (2 * h) := by
  intro heq
  cases h with
  | zero => norm_num at heq
  | succ h =>
    have hdvd : 100 ∣ 10 ^ (2 * (h + 1)) := ⟨10 ^ (2 * h), by ring⟩
    omega

/-- `10` is a variant happy number reaching `1` in `1` step (`10 → 1`). -/
theorem stepsToOne_ten : stepsToOne 2 10 = 1 := by
  simpa using stepsToOne_ten_pow (k := 1) (by omega)

/-- `10` is not of the form `10 ^ (2 * h)` for any `h : ℕ`. -/
theorem ten_ne_ten_pow_two_mul (h : ℕ) : 10 ≠ 10 ^ (2 * h) := by
  intro heq
  cases h with
  | zero => norm_num at heq
  | succ h =>
    have hdvd : 100 ∣ 10 ^ (2 * (h + 1)) := ⟨10 ^ (2 * h), by ring⟩
    omega

/-- Explicit refutation of the unqualified Lemma 1 statement (`11` is a variant happy number
whose penultimate iterate `variantStep^[0] 11 = 11` is not of the form `10 ^ (2 * h)`). -/
theorem not_unqualified_lemma1 :
    ¬ ∀ k : ℕ, IsVariantHappy k → ∃ h : ℕ, variantStep^[stepsToOne 2 k - 1] k = 10 ^ (2 * h) := by
  intro hforall
  have h11 : IsVariantHappy 11 := ⟨by omega, 1, by decide⟩
  obtain ⟨h, hh⟩ := hforall 11 h11
  rw [stepsToOne_eleven, Nat.sub_self, Function.iterate_zero, id_eq] at hh
  exact eleven_ne_ten_pow_two_mul h hh

/-! ### Modular Periodicity and Digit-Length Examples -/

private lemma fortyNine_pow_hundred_mod_billion : 49 ^ 100 % 10 ^ 9 = 456120001 := by decide

private lemma fortyNine_pow_tenThousand_mod_billion : 49 ^ 10000 % 10 ^ 9 = 612000001 := by
  rw [show (10000 : ℕ) = 100 * 100 by norm_num, pow_mul, Nat.pow_mod,
    fortyNine_pow_hundred_mod_billion]
  decide

private lemma fortyNine_pow_period_mod_billion : 49 ^ 2500000 % 10 ^ 9 = 1 := by
  rw [show (2500000 : ℕ) = 10000 * 250 by norm_num, pow_mul, Nat.pow_mod,
    fortyNine_pow_tenThousand_mod_billion]
  decide

private lemma fortyNine_pow_base_mod_billion : 49 ^ 838938 % 10 ^ 9 = 639685601 := by
  have hsplit : (838938 : ℕ) = 10000 * 83 + 100 * 89 + 38 := by norm_num
  rw [hsplit, pow_add, pow_add, pow_mul, pow_mul, Nat.mul_mod,
    Nat.mul_mod ((49 ^ 10000) ^ 83), Nat.pow_mod (49 ^ 10000),
    fortyNine_pow_tenThousand_mod_billion, Nat.pow_mod (49 ^ 100),
    fortyNine_pow_hundred_mod_billion]
  decide

/-- For every `t : ℕ`, `9 ^ 10 * 49 ^ (838938 + 2500000 * t)` ends with the nine decimal digits
`111110001` modulo `10 ^ 9`. -/
theorem nine_pow_ten_mul_fortyNine_mod_billion (t : ℕ) :
    (9 ^ 10 * 49 ^ (838938 + 2500000 * t)) % 10 ^ 9 = 111110001 := by
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.mul_mod (49 ^ 838938),
    fortyNine_pow_base_mod_billion, Nat.pow_mod (49 ^ 2500000),
    fortyNine_pow_period_mod_billion, one_pow]
  decide

private lemma pow_scale_lo {X A k e S : ℕ} (hX : A * 10 ^ e ≤ X) (hS : e * k = S) :
    A ^ k * 10 ^ S ≤ X ^ k := by
  calc
    A ^ k * 10 ^ S = A ^ k * (10 ^ e) ^ k := by rw [← hS, pow_mul]
    _ = (A * 10 ^ e) ^ k := (Nat.mul_pow _ _ _).symm
    _ ≤ X ^ k := Nat.pow_le_pow_left hX k

private lemma pow_scale_hi {X A k e S : ℕ} (hX : X ≤ A * 10 ^ e) (hS : e * k = S) :
    X ^ k ≤ A ^ k * 10 ^ S := by
  calc
    X ^ k ≤ (A * 10 ^ e) ^ k := Nat.pow_le_pow_left hX k
    _ = A ^ k * (10 ^ e) ^ k := Nat.mul_pow _ _ _
    _ = A ^ k * 10 ^ S := by rw [← hS, pow_mul]

private lemma pow_step_lo {X A B k d e S : ℕ} (hX : A * 10 ^ e ≤ X)
    (hA : B * 10 ^ d ≤ A ^ k) (hS : d + e * k = S) : B * 10 ^ S ≤ X ^ k := by
  calc
    B * 10 ^ S = (B * 10 ^ d) * 10 ^ (e * k) := by rw [← hS, pow_add, mul_assoc]
    _ ≤ A ^ k * 10 ^ (e * k) := Nat.mul_le_mul_right _ hA
    _ ≤ X ^ k := pow_scale_lo hX rfl

private lemma pow_step_hi {X A B k d e S : ℕ} (hX : X ≤ A * 10 ^ e)
    (hA : A ^ k ≤ B * 10 ^ d) (hS : d + e * k = S) : X ^ k ≤ B * 10 ^ S := by
  calc
    X ^ k ≤ A ^ k * 10 ^ (e * k) := pow_scale_hi hX rfl
    _ ≤ (B * 10 ^ d) * 10 ^ (e * k) := Nat.mul_le_mul_right _ hA
    _ = B * 10 ^ S := by rw [← hS, pow_add, mul_assoc]

private lemma prod_ten_regroup (C a b c d e1 e2 e3 e4 : ℕ) :
    C * (a * 10 ^ e1) * (b * 10 ^ e2) * (c * 10 ^ e3) * (d * 10 ^ e4) =
      (C * a * b * c * d) * (10 ^ e1 * 10 ^ e2 * 10 ^ e3 * 10 ^ e4) := by
  ring

/-- At `t = 1`, the integer `9 ^ 10 * 49 ^ 3338938` has exactly `5,643,470` decimal digits. -/
theorem digits_length_nine_pow_ten_mul_fortyNine :
    (Nat.digits 10 (9 ^ 10 * 49 ^ 3338938)).length = 5643470 := by
  have hb1l : 636680576 * 10 ^ 25 ≤ 49 ^ 20 := by decide
  have hb1u : 49 ^ 20 ≤ 636680577 * 10 ^ 25 := by decide
  have hl2 : 119793156 * 10 ^ 168 ≤ 636680576 ^ 20 := by decide
  have hu2 : 636680577 ^ 20 ≤ 119793161 * 10 ^ 168 := by decide
  have hl3 : 370373695 * 10 ^ 153 ≤ 119793156 ^ 20 := by decide
  have hu3 : 119793161 ^ 20 ≤ 370374005 * 10 ^ 153 := by decide
  have hl4 : 235940603 * 10 ^ 163 ≤ 370373695 ^ 20 := by decide
  have hu4 : 370374005 ^ 20 ≤ 235944553 * 10 ^ 163 := by decide
  have hl4q : 285794390 * 10 ^ 159 ≤ 235940603 ^ 20 := by decide
  have hu4q : 235944553 ^ 20 ≤ 285890099 * 10 ^ 159 := by decide
  have hl3q : 464389383 * 10 ^ 137 ≤ 370373695 ^ 17 := by decide
  have hu3q : 370374005 ^ 17 ≤ 464395992 * 10 ^ 137 := by decide
  have hlfin : 10 ^ 166 ≤ 9 ^ 10 * 49 ^ 18 * 636680576 ^ 6 * 119793156 ^ 7 *
      464389383 * 285794390 := by decide
  have hufin : 9 ^ 10 * 49 ^ 18 * 636680577 ^ 6 * 119793161 ^ 7 *
      464395992 * 285890099 < 10 ^ 167 := by decide
  have hb2l : 119793156 * 10 ^ 668 ≤ 49 ^ 400 := by
    rw [show (400 : ℕ) = 20 * 20 by norm_num, pow_mul]; exact pow_step_lo hb1l hl2 (by norm_num)
  have hb2u : 49 ^ 400 ≤ 119793161 * 10 ^ 668 := by
    rw [show (400 : ℕ) = 20 * 20 by norm_num, pow_mul]; exact pow_step_hi hb1u hu2 (by norm_num)
  have hb3l : 370373695 * 10 ^ 13513 ≤ 49 ^ 8000 := by
    rw [show (8000 : ℕ) = 400 * 20 by norm_num, pow_mul]; exact pow_step_lo hb2l hl3 (by norm_num)
  have hb3u : 49 ^ 8000 ≤ 370374005 * 10 ^ 13513 := by
    rw [show (8000 : ℕ) = 400 * 20 by norm_num, pow_mul]; exact pow_step_hi hb2u hu3 (by norm_num)
  have hb4l : 235940603 * 10 ^ 270423 ≤ 49 ^ 160000 := by
    rw [show (160000 : ℕ) = 8000 * 20 by norm_num, pow_mul]
    exact pow_step_lo hb3l hl4 (by norm_num)
  have hb4u : 49 ^ 160000 ≤ 235944553 * 10 ^ 270423 := by
    rw [show (160000 : ℕ) = 8000 * 20 by norm_num, pow_mul]
    exact pow_step_hi hb3u hu4 (by norm_num)
  have hq4l := pow_step_lo hb4l hl4q (by norm_num : 159 + 270423 * 20 = 5408619)
  have hq4u := pow_step_hi hb4u hu4q (by norm_num : 159 + 270423 * 20 = 5408619)
  have hq3l := pow_step_lo hb3l hl3q (by norm_num : 137 + 13513 * 17 = 229858)
  have hq3u := pow_step_hi hb3u hu3q (by norm_num : 137 + 13513 * 17 = 229858)
  have hq2l := pow_scale_lo hb2l (by norm_num : 668 * 7 = 4676)
  have hq2u := pow_scale_hi hb2u (by norm_num : 668 * 7 = 4676)
  have hq1l := pow_scale_lo hb1l (by norm_num : 25 * 6 = 150)
  have hq1u := pow_scale_hi hb1u (by norm_num : 25 * 6 = 150)
  have hdecomp : 9 ^ 10 * 49 ^ 3338938 =
      9 ^ 10 * 49 ^ 18 * (49 ^ 20) ^ 6 * (49 ^ 400) ^ 7 *
        (49 ^ 8000) ^ 17 * (49 ^ 160000) ^ 20 := by
    have hexp : (3338938 : ℕ) = 18 + 20 * 6 + 400 * 7 + 8000 * 17 + 160000 * 20 := by norm_num
    rw [hexp, pow_add, pow_add, pow_add, pow_add, pow_mul, pow_mul, pow_mul, pow_mul]
    simp only [mul_assoc]
  have hexp10 : 10 ^ 150 * 10 ^ 4676 * 10 ^ 229858 * 10 ^ 5408619 = 10 ^ 5643303 := by
    rw [← pow_add, ← pow_add, ← pow_add,
      show 150 + 4676 + 229858 + 5408619 = 5643303 by norm_num]
  have hlower : 10 ^ 5643469 ≤ 9 ^ 10 * 49 ^ 3338938 := by
    calc
      10 ^ 5643469 = 10 ^ 166 * 10 ^ 5643303 := by rw [← pow_add]
      _ ≤ (9 ^ 10 * 49 ^ 18 * 636680576 ^ 6 * 119793156 ^ 7 *
            464389383 * 285794390) * 10 ^ 5643303 := Nat.mul_le_mul_right _ hlfin
      _ = 9 ^ 10 * 49 ^ 18 * (636680576 ^ 6 * 10 ^ 150) * (119793156 ^ 7 * 10 ^ 4676) *
            (464389383 * 10 ^ 229858) * (285794390 * 10 ^ 5408619) := by
        rw [prod_ten_regroup, hexp10]
      _ ≤ 9 ^ 10 * 49 ^ 18 * (49 ^ 20) ^ 6 * (49 ^ 400) ^ 7 * (49 ^ 8000) ^ 17 *
            (49 ^ 160000) ^ 20 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1l) hq2l)
          hq3l) hq4l
      _ = 9 ^ 10 * 49 ^ 3338938 := hdecomp.symm
  have hupper : 9 ^ 10 * 49 ^ 3338938 < 10 ^ 5643470 := by
    calc
      9 ^ 10 * 49 ^ 3338938 =
          9 ^ 10 * 49 ^ 18 * (49 ^ 20) ^ 6 * (49 ^ 400) ^ 7 *
            (49 ^ 8000) ^ 17 * (49 ^ 160000) ^ 20 := hdecomp
      _ ≤ 9 ^ 10 * 49 ^ 18 * (636680577 ^ 6 * 10 ^ 150) * (119793161 ^ 7 * 10 ^ 4676) *
            (464395992 * 10 ^ 229858) * (285890099 * 10 ^ 5408619) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1u) hq2u)
          hq3u) hq4u
      _ = (9 ^ 10 * 49 ^ 18 * 636680577 ^ 6 * 119793161 ^ 7 *
            464395992 * 285890099) * 10 ^ 5643303 := by rw [prod_ten_regroup, hexp10]
      _ < 10 ^ 167 * 10 ^ 5643303 :=
        Nat.mul_lt_mul_of_pos_right hufin (pow_pos (by omega) _)
      _ = 10 ^ 5643470 := by rw [← pow_add]
  apply Nat.le_antisymm
  · exact (Nat.digits_length_le_iff (by omega : 1 < 10) _).mpr hupper
  · exact Nat.succ_le_of_lt ((Nat.lt_digits_length_iff (by omega : 1 < 10) _).mpr hlower)

end Papers.arxiv_2203_03381
