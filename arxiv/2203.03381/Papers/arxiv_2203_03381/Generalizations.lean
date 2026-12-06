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

public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2203_03381.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalizations, Higher Exponents, and Open Conjectures

Formalization of Section 5 (*Other conjectures and generalizations*) and Section 5.1 (*Higher
exponents*) of Luca Onnis, *"On a variant of the happy numbers and their generalizations"*,
`arXiv:2203.03381v1` (`math.GM`, 2022), using only standard Lean axioms.

## Main declarations

- Open conjectures of Section 5 and Section 5.1:
  `Papers.arxiv_2203_03381.NoFourOrEightInThreeStepSecondIterate`,
  `Papers.arxiv_2203_03381.SevenSmoothBalancedSquareConjecture`,
  `Papers.arxiv_2203_03381.NoDigitNineInVariantHappyConjecture`,
  `Papers.arxiv_2203_03381.CardS2LeCardS3Conjecture`,
  `Papers.arxiv_2203_03381.ExponentThreeTenStepConjecture`,
  `Papers.arxiv_2203_03381.LargeExponentTwoStepConjecture`.
- Higher-exponent digit invariance and `10 ^ k` convergence:
  `Papers.arxiv_2203_03381.isPowVariantHappy_insert_one`,
  `Papers.arxiv_2203_03381.isPowVariantHappy_insert_zero`,
  `Papers.arxiv_2203_03381.isPowVariantHappy_perm_digits`,
  `Papers.arxiv_2203_03381.powVariantStep_ten_pow`,
  `Papers.arxiv_2203_03381.isPowVariantHappy_ten_pow`.
- Exact finite classifications and bounded-step checks up to `1000` for `e = 2, 3, 4, 5`:
  `Papers.arxiv_2203_03381.seq2List1000`, `Papers.arxiv_2203_03381.seq3List1000`,
  `Papers.arxiv_2203_03381.seq4List1000`,
  `Papers.arxiv_2203_03381.variantSeqFinset_two_1000`,
  `Papers.arxiv_2203_03381.card_variantSeqFinset_two_1000`,
  `Papers.arxiv_2203_03381.stepsToOne_le_three_of_mem_variantSeqFinset_two_1000`,
  `Papers.arxiv_2203_03381.seq3List1000_subset_variantSeqFinset_three_1000`,
  `Papers.arxiv_2203_03381.card_variantSeqFinset_three_1000_ge`,
  `Papers.arxiv_2203_03381.variantSeqFinset_three_1000`,
  `Papers.arxiv_2203_03381.card_variantSeqFinset_three_1000`,
  `Papers.arxiv_2203_03381.seq4List1000_subset_variantSeqFinset_four_1000`,
  `Papers.arxiv_2203_03381.seq4List1000_subset_variantSeqFinset_five_1000`,
  `Papers.arxiv_2203_03381.filter_reachesOneWithin_four_2_1000`,
  `Papers.arxiv_2203_03381.filter_reachesOneWithin_five_2_1000`,
  `Papers.arxiv_2203_03381.filter_reachesOneWithin_four_eq_five_1000`.
- Exponent-`3` trajectories of `4` and `217`:
  `Papers.arxiv_2203_03381.powVariantStep_three_four_trajectory`,
  `Papers.arxiv_2203_03381.powVariantStep_three_217_trajectory`,
  `Papers.arxiv_2203_03381.isPowVariantHappy_three_217`,
  `Papers.arxiv_2203_03381.stepsToOne_three_217`.

## Source correspondence

- Section 5 (`Other conjectures and generalizations`):
  `NoFourOrEightInThreeStepSecondIterate`, `SevenSmoothBalancedSquareConjecture`,
  `NoDigitNineInVariantHappyConjecture`, `seq2List1000`, `variantSeqFinset_two_1000`,
  `card_variantSeqFinset_two_1000`, `stepsToOne_le_three_of_mem_variantSeqFinset_two_1000`.
- Section 5.1 (`Higher exponents`):
  `CardS2LeCardS3Conjecture`, `ExponentThreeTenStepConjecture`,
  `LargeExponentTwoStepConjecture`, `isPowVariantHappy_insert_one`,
  `isPowVariantHappy_insert_zero`, `isPowVariantHappy_perm_digits`,
  `powVariantStep_ten_pow`, `isPowVariantHappy_ten_pow`, `stepsToOne_pow_ten_pow`,
  `seq3List1000`, `seq3List1000_subset_variantSeqFinset_three_1000`,
  `card_variantSeqFinset_three_1000_ge`, `variantSeqFinset_three_1000`,
  `card_variantSeqFinset_three_1000`, `card_variantSeqFinset_two_le_three_1000`,
  `powVariantStep_three_four_trajectory`, `powVariantStep_three_217_trajectory`,
  `isPowVariantHappy_three_217`, `stepsToOne_three_217`,
  `seq4List1000`, `seq4List1000_subset_variantSeqFinset_four_1000`,
  `seq4List1000_subset_variantSeqFinset_five_1000`,
  `filter_reachesOneWithin_four_2_1000`, `filter_reachesOneWithin_five_2_1000`,
  `filter_reachesOneWithin_four_eq_five_1000`.

## Formalization Notes

Exact equality for `S₃(1000)` (`variantSeqFinset_three_1000`) is conditional on
`ExponentThreeTenStepConjecture` (matching the 10-step cutoff in `main.tex`), while all listed
memberships (`e = 3, 4, 5`) and 2-step bounded-horizon equalities (`e = 4, 5`) are proved
unconditionally. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_03381

/-! ### Open Conjectures of Sections 5 and 5.1 -/

/-- Conjecture (Section 5): if a variant happy number `n₀` reaches `1` in `3` steps via
`n₀ → n₁ → 10 ^ (2 * h) → 1`, then `n₁ = variantStep n₀` contains no digits `4` or `8`, and
contains `h` twos and `h` fives. -/
@[nolint defsWithUnderscore]
def NoFourOrEightInThreeStepSecondIterate : Prop :=
  ∀ n₀ h : ℕ, IsVariantHappy n₀ → stepsToOne 2 n₀ = 3 →
    variantStep (variantStep n₀) = 10 ^ (2 * h) →
    digitCount (variantStep n₀) 4 = 0 ∧ digitCount (variantStep n₀) 8 = 0 ∧
      digitCount (variantStep n₀) 2 = h ∧ digitCount (variantStep n₀) 5 = h

/-- Conjecture (Section 5): every positive `7`-smooth integer `r` whose square has base-10 digits
in `{0, 1, 2, 5}` with equally many `5`s and `2`s has the form `10 ^ m`, `5 * 10 ^ m`, or
`105 * 10 ^ m` for some `m : ℕ`. -/
@[nolint defsWithUnderscore]
def SevenSmoothBalancedSquareConjecture : Prop :=
  ∀ r : ℕ, 0 < r → IsSevenSmooth r →
    (∀ d ∈ Nat.digits 10 (r ^ 2), d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 5) →
    digitCount (r ^ 2) 5 = digitCount (r ^ 2) 2 →
    ∃ m : ℕ, r = 10 ^ m ∨ r = 5 * 10 ^ m ∨ r = 105 * 10 ^ m

/-- Conjecture (Section 5): no term of the variant happy-number sequence contains the digit `9`
in its base-10 representation. -/
@[nolint defsWithUnderscore]
def NoDigitNineInVariantHappyConjecture : Prop :=
  ∀ k : ℕ, IsVariantHappy k → 9 ∉ Nat.digits 10 k

/-- Conjecture (Section 5.1): for every `n : ℕ`, the counting function `|S₂(n)|` is bounded
above by `|S₃(n)|`. -/
@[nolint defsWithUnderscore]
def CardS2LeCardS3Conjecture : Prop :=
  ∀ n : ℕ, (variantSeqFinset 2 n).card ≤ (variantSeqFinset 3 n).card

/-- Conjecture (Section 5.1): every element of the exponent-`3` sequence `S₃` reaches `1` in
at most `10` steps. -/
@[nolint defsWithUnderscore]
def ExponentThreeTenStepConjecture : Prop :=
  ∀ k : ℕ, IsPowVariantHappy 3 k → stepsToOne 3 k ≤ 10

/-- Conjecture (Section 5.1): there exists `k₀ : ℕ` such that for all `e > k₀`, every element
of `S_e` reaches `1` in at most `2` steps. -/
@[nolint defsWithUnderscore]
def LargeExponentTwoStepConjecture : Prop :=
  ∃ k₀ : ℕ, ∀ e > k₀, ∀ m : ℕ, IsPowVariantHappy e m → stepsToOne e m ≤ 2

theorem noFourOrEightInThreeStepSecondIterate_iff :
    NoFourOrEightInThreeStepSecondIterate ↔
      ∀ n₀ h : ℕ, IsVariantHappy n₀ → stepsToOne 2 n₀ = 3 →
        variantStep (variantStep n₀) = 10 ^ (2 * h) →
        digitCount (variantStep n₀) 4 = 0 ∧ digitCount (variantStep n₀) 8 = 0 ∧
          digitCount (variantStep n₀) 2 = h ∧ digitCount (variantStep n₀) 5 = h :=
  Iff.rfl

theorem sevenSmoothBalancedSquareConjecture_iff :
    SevenSmoothBalancedSquareConjecture ↔
      ∀ r : ℕ, 0 < r → IsSevenSmooth r →
        (∀ d ∈ Nat.digits 10 (r ^ 2), d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 5) →
        digitCount (r ^ 2) 5 = digitCount (r ^ 2) 2 →
        ∃ m : ℕ, r = 10 ^ m ∨ r = 5 * 10 ^ m ∨ r = 105 * 10 ^ m :=
  Iff.rfl

theorem noDigitNineInVariantHappyConjecture_iff :
    NoDigitNineInVariantHappyConjecture ↔
      ∀ k : ℕ, IsVariantHappy k → 9 ∉ Nat.digits 10 k :=
  Iff.rfl

theorem cardS2LeCardS3Conjecture_iff :
    CardS2LeCardS3Conjecture ↔
      ∀ n : ℕ, (variantSeqFinset 2 n).card ≤ (variantSeqFinset 3 n).card :=
  Iff.rfl

theorem exponentThreeTenStepConjecture_iff :
    ExponentThreeTenStepConjecture ↔
      ∀ k : ℕ, IsPowVariantHappy 3 k → stepsToOne 3 k ≤ 10 :=
  Iff.rfl

theorem largeExponentTwoStepConjecture_iff :
    LargeExponentTwoStepConjecture ↔
      ∃ k₀ : ℕ, ∀ e > k₀, ∀ m : ℕ, IsPowVariantHappy e m → stepsToOne e m ≤ 2 :=
  Iff.rfl

/-! ### Higher-Exponent Digit Invariance and Powers of `10` -/

private lemma ofDigits_ten_eq_zero_iff_forall_zero (L : List ℕ) :
    Nat.ofDigits 10 L = 0 ↔ ∀ d ∈ L, d = 0 := by
  induction L with
  | nil => simp
  | cons d tl ih =>
    rw [Nat.ofDigits_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero, ih]
    constructor
    · rintro ⟨rfl, htl⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact (htl.resolve_left (by omega)) x hx
    · intro h
      refine ⟨h d List.mem_cons_self, Or.inr fun x hx ↦ h x (List.mem_cons_of_mem d hx)⟩

/-- Inserting the digit `1` anywhere into the decimal digits of a positive integer preserves
membership in `S_e` for every exponent `e : ℕ`. -/
theorem isPowVariantHappy_insert_one {e : ℕ} {L₁ L₂ : List ℕ}
    (h₁ : ∀ d ∈ L₁, d < 10) (h₂ : ∀ d ∈ L₂, d < 10)
    (hpos : 0 < Nat.ofDigits 10 (L₁ ++ L₂)) :
    IsPowVariantHappy e (Nat.ofDigits 10 (L₁ ++ 1 :: L₂)) ↔
      IsPowVariantHappy e (Nat.ofDigits 10 (L₁ ++ L₂)) := by
  have hpos' : 0 < Nat.ofDigits 10 (L₁ ++ 1 :: L₂) := by
    rw [Nat.ofDigits_append, Nat.ofDigits_cons]
    have : 0 < 1 + 10 * Nat.ofDigits 10 L₂ := by omega
    positivity
  have hstep : powVariantStep e (Nat.ofDigits 10 (L₁ ++ 1 :: L₂)) =
      powVariantStep e (Nat.ofDigits 10 (L₁ ++ L₂)) := by
    rw [powVariantStep_def, powVariantStep_def, nonzeroDigitProd_insert_one h₁ h₂]
  rw [← isPowVariantHappy_powVariantStep_iff hpos',
    ← isPowVariantHappy_powVariantStep_iff hpos, hstep]

/-- Inserting the digit `0` anywhere into the decimal digits of a positive integer preserves
membership in `S_e` for every exponent `e : ℕ`. -/
theorem isPowVariantHappy_insert_zero {e : ℕ} {L₁ L₂ : List ℕ}
    (h₁ : ∀ d ∈ L₁, d < 10) (h₂ : ∀ d ∈ L₂, d < 10)
    (hpos : 0 < Nat.ofDigits 10 (L₁ ++ L₂)) :
    IsPowVariantHappy e (Nat.ofDigits 10 (L₁ ++ 0 :: L₂)) ↔
      IsPowVariantHappy e (Nat.ofDigits 10 (L₁ ++ L₂)) := by
  have hpos' : 0 < Nat.ofDigits 10 (L₁ ++ 0 :: L₂) := by
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero, ofDigits_ten_eq_zero_iff_forall_zero] at h0
    have h0' : Nat.ofDigits 10 (L₁ ++ L₂) = 0 := by
      rw [ofDigits_ten_eq_zero_iff_forall_zero]
      intro d hd
      apply h0 d
      rcases List.mem_append.mp hd with hd | hd
      · exact List.mem_append_left _ hd
      · exact List.mem_append_right _ (List.mem_cons_of_mem 0 hd)
    omega
  have hstep : powVariantStep e (Nat.ofDigits 10 (L₁ ++ 0 :: L₂)) =
      powVariantStep e (Nat.ofDigits 10 (L₁ ++ L₂)) := by
    rw [powVariantStep_def, powVariantStep_def, nonzeroDigitProd_insert_zero h₁ h₂]
  rw [← isPowVariantHappy_powVariantStep_iff hpos',
    ← isPowVariantHappy_powVariantStep_iff hpos, hstep]

/-- Permuting the decimal digits of a positive integer preserves membership in `S_e` for every
exponent `e : ℕ`. -/
theorem isPowVariantHappy_perm_digits {e : ℕ} {L₁ L₂ : List ℕ} (hperm : L₁.Perm L₂)
    (h₁ : ∀ d ∈ L₁, d < 10) (hpos : 0 < Nat.ofDigits 10 L₁) :
    IsPowVariantHappy e (Nat.ofDigits 10 L₁) ↔ IsPowVariantHappy e (Nat.ofDigits 10 L₂) := by
  have hpos' : 0 < Nat.ofDigits 10 L₂ := by
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero, ofDigits_ten_eq_zero_iff_forall_zero] at h0
    have h0' : Nat.ofDigits 10 L₁ = 0 := by
      rw [ofDigits_ten_eq_zero_iff_forall_zero]
      intro d hd
      exact h0 d (hperm.mem_iff.mp hd)
    omega
  have hstep : powVariantStep e (Nat.ofDigits 10 L₁) = powVariantStep e (Nat.ofDigits 10 L₂) := by
    rw [powVariantStep_def, powVariantStep_def, nonzeroDigitProd_perm hperm h₁]
  rw [← isPowVariantHappy_powVariantStep_iff hpos,
    ← isPowVariantHappy_powVariantStep_iff hpos', hstep]

/-- Every power `10 ^ k` satisfies `powVariantStep e (10 ^ k) = 1`. -/
theorem powVariantStep_ten_pow (e k : ℕ) : powVariantStep e (10 ^ k) = 1 := by
  have hdig : Nat.digits 10 (10 ^ k) = List.replicate k 0 ++ [1] := by
    have h1 : (10 : ℕ) ^ k = 10 ^ k * 1 := by ring
    rw [h1, Nat.digits_base_pow_mul (by omega) Nat.one_pos]
    simp
  rw [powVariantStep_def, nonzeroDigitProd_def, hdig]
  simp

/-- Every power `10 ^ k` belongs to `S_e` for every exponent `e : ℕ`. -/
theorem isPowVariantHappy_ten_pow (e k : ℕ) : IsPowVariantHappy e (10 ^ k) :=
  ⟨Nat.pow_pos (by omega), 1, powVariantStep_ten_pow e k⟩

/-- Every positive power `10 ^ k` (`0 < k`) converges to `1` in `1` step under
`powVariantStep e`. -/
theorem stepsToOne_pow_ten_pow {e k : ℕ} (hk : 0 < k) : stepsToOne e (10 ^ k) = 1 := by
  have hne : (10 : ℕ) ^ k ≠ 1 := by
    have : 10 ≤ 10 ^ k := Nat.le_self_pow (Nat.ne_of_gt hk) 10
    omega
  have hvh : IsPowVariantHappy e (10 ^ k) := isPowVariantHappy_ten_pow e k
  rw [stepsToOne_powVariantStep hvh hne, powVariantStep_ten_pow, stepsToOne_one]

/-! ### Bounded-Fuel Equivalence & Cycle-or-Termination Machinery -/

private lemma reachesOneWithin_zero (e n : ℕ) :
    reachesOneWithin e 0 n = decide (n = 1) := rfl

private lemma reachesOneWithin_succ (e fuel n : ℕ) :
    reachesOneWithin e (fuel + 1) n =
      (decide (n = 1) || reachesOneWithin e fuel (powVariantStep e n)) := rfl

/-- Completeness of `reachesOneWithin`: reaching `1` in `s ≤ fuel` steps implies
`reachesOneWithin e fuel n = true`. -/
theorem reachesOneWithin_of_iterate_eq_one {e fuel n s : ℕ} (hsle : s ≤ fuel)
    (hs : (powVariantStep e)^[s] n = 1) : reachesOneWithin e fuel n = true := by
  induction fuel generalizing n s with
  | zero =>
    have hs0 : s = 0 := Nat.le_zero.mp hsle
    subst hs0
    simp only [Function.iterate_zero, id_eq] at hs
    rw [reachesOneWithin_zero, decide_eq_true_eq]
    exact hs
  | succ fuel ih =>
    rw [reachesOneWithin_succ, Bool.or_eq_true, decide_eq_true_eq]
    cases s with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hs
      exact Or.inl hs
    | succ s =>
      rw [Function.iterate_succ_apply] at hs
      exact Or.inr (ih (Nat.le_of_succ_le_succ hsle) hs)

/-- If `n ∈ S_e` and `stepsToOne e n ≤ fuel`, then `reachesOneWithin e fuel n = true`. -/
theorem reachesOneWithin_stepsToOne {e fuel n : ℕ} (h : IsPowVariantHappy e n)
    (hle : stepsToOne e n ≤ fuel) : reachesOneWithin e fuel n = true :=
  reachesOneWithin_of_iterate_eq_one hle (iterate_stepsToOne_eq_one h)

/-- If `reachesOneWithin e fuel n = true`, then `stepsToOne e n ≤ fuel`. -/
theorem stepsToOne_le_of_reachesOneWithin {e fuel n : ℕ}
    (h : reachesOneWithin e fuel n = true) : stepsToOne e n ≤ fuel := by
  obtain ⟨s, hsle, hs⟩ := exists_iterate_eq_one_of_reachesOneWithin h
  exact Nat.le_trans (stepsToOne_le_of_iterate_eq_one hs) hsle

private def terminatesOrLoopsAux (e : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, cur, seen =>
    if cur == 1 then true
    else if cur ∈ seen then true
    else terminatesOrLoopsAux e fuel (powVariantStep e cur) (cur :: seen)

private lemma reachesOneWithin_or_not_isPowVariantHappy {e fuel k n : ℕ}
    {seen : List ℕ}
    (hseen : ∀ x ∈ seen, ∃ j < k, (powVariantStep e)^[j] n = x)
    (hno : ∀ j < k, (powVariantStep e)^[j] n ≠ 1)
    (hrun : terminatesOrLoopsAux e fuel ((powVariantStep e)^[k] n) seen = true) :
    reachesOneWithin e (k + fuel) n = true ∨ ¬ IsPowVariantHappy e n := by
  induction fuel generalizing k seen with
  | zero => simp [terminatesOrLoopsAux] at hrun
  | succ fuel ih =>
    simp only [terminatesOrLoopsAux, beq_iff_eq] at hrun
    split_ifs at hrun with h1 hmem
    · exact Or.inl (reachesOneWithin_of_iterate_eq_one (Nat.le_add_right k (fuel + 1)) h1)
    · obtain ⟨j, hjlt, hjeq⟩ := hseen _ hmem
      refine Or.inr (not_isPowVariantHappy_of_periodic (m := j) (p := k - j) (by omega) ?_ ?_)
      · have hjk : j + (k - j) = k := by omega
        rw [hjk, hjeq]
      · intro i hi
        exact hno i (by omega)
    · have hnext : powVariantStep e ((powVariantStep e)^[k] n) = (powVariantStep e)^[k + 1] n :=
        (Function.iterate_succ_apply' (powVariantStep e) k n).symm
      rw [hnext] at hrun
      have hrew : k + (fuel + 1) = k + 1 + fuel := by omega
      rw [hrew]
      refine ih (k := k + 1) (seen := (powVariantStep e)^[k] n :: seen) ?_ ?_ hrun
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨k, by omega, rfl⟩
        · obtain ⟨j, hjlt, hjeq⟩ := hseen x hx
          exact ⟨j, by omega, hjeq⟩
      · intro j hj
        by_cases hjk : j < k
        · exact hno j hjk
        · have : j = k := by omega
          subst this
          exact h1

private lemma reachesOneWithin_or_not_of_terminatesOrLoops {e fuel n : ℕ}
    (hrun : terminatesOrLoopsAux e fuel n [] = true) :
    reachesOneWithin e fuel n = true ∨ ¬ IsPowVariantHappy e n := by
  simpa using reachesOneWithin_or_not_isPowVariantHappy (k := 0) (seen := [])
    (by simp) (by simp) hrun

/-! ### Binary-Split Quantifier Helper and Strictly-Increasing `Nodup` Helper -/

private def allBelowPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, x => f x
  | k + 1, x => allBelowPow2 f k x && allBelowPow2 f k (x + 2 ^ k)

private lemma allBelowPow2_eq_true_iff (f : ℕ → Bool) (k x : ℕ) :
    allBelowPow2 f k x = true ↔ ∀ i, i < 2 ^ k → f (x + i) = true := by
  induction k generalizing x with
  | zero =>
    simp only [allBelowPow2, pow_zero, Nat.lt_one_iff]
    constructor
    · intro h i hi
      subst hi
      simpa using h
    · intro h
      simpa using h 0 rfl
  | succ k ih =>
    simp only [allBelowPow2, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hil : i < 2 ^ k
      · exact h1 i hil
      · have hge : 2 ^ k ≤ i := Nat.not_lt.mp hil
        have hi' : i - 2 ^ k < 2 ^ k := by
          rw [Nat.pow_succ'] at hi
          omega
        have hadd : x + i = (x + 2 ^ k) + (i - 2 ^ k) := by omega
        rw [hadd]
        exact h2 (i - 2 ^ k) hi'
    · intro h
      constructor
      · intro i hi
        exact h i (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)))
      · intro i hi
        have hadd : x + 2 ^ k + i = x + (2 ^ k + i) := by omega
        rw [hadd]
        apply h (2 ^ k + i)
        rw [Nat.pow_succ']
        omega

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictInc (b :: t)

private lemma pairwise_lt_of_isStrictInc {L : List ℕ} (h : isStrictInc L = true) :
    L.Pairwise (· < ·) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw : (b :: t').Pairwise (· < ·) := ih h.2
      rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, hpw⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp hpw).1 x hx')

private lemma toFinset_card_of_isStrictInc {L : List ℕ} (h : isStrictInc L = true) :
    L.toFinset.card = L.length :=
  List.toFinset_card_of_nodup (pairwise_lt_of_isStrictInc h).nodup

/-! ### Finite Classifications up to `1000` for Exponents `2, 3, 4, 5` -/

/-- The `44` variant happy numbers (`S₂(1000)`) in `[1, 1000]`. -/
@[expose, nolint defsWithUnderscore] def seq2List1000 : List ℕ :=
  [1, 5, 10, 11, 15, 25, 50, 51, 52, 100, 101, 105, 110, 111, 115, 125, 150, 151, 152,
   205, 215, 250, 251, 255, 357, 375, 455, 500, 501, 502, 510, 511, 512, 520, 521, 525,
   537, 545, 552, 554, 573, 735, 753, 1000]

/-- The `186` numbers in `[1, 1000]` belonging to `S₃(1000)`. -/
@[expose, nolint defsWithUnderscore] def seq3List1000 : List ℕ :=
  [1, 2, 3, 5, 8, 10, 11, 12, 13, 15, 18, 20, 21, 24, 25, 27, 30, 31, 42, 45, 50, 51, 52,
   54, 55, 56, 57, 65, 72, 75, 80, 81, 100, 101, 102, 103, 105, 108, 110, 111, 112, 113, 115,
   118, 120, 121, 124, 125, 127, 130, 131, 142, 145, 150, 151, 152, 154, 155, 156, 157, 165,
   172, 175, 180, 181, 200, 201, 204, 205, 207, 210, 211, 214, 215, 217, 222, 225, 235, 240,
   241, 250, 251, 252, 253, 255, 258, 270, 271, 285, 300, 301, 310, 311, 325, 352, 355, 377,
   402, 405, 412, 415, 420, 421, 445, 450, 451, 454, 455, 457, 475, 478, 487, 500, 501, 502,
   504, 505, 506, 507, 510, 511, 512, 514, 515, 516, 517, 520, 521, 522, 523, 525, 528, 532,
   535, 540, 541, 544, 545, 547, 550, 551, 552, 553, 554, 558, 560, 561, 570, 571, 574, 582,
   585, 605, 615, 650, 651, 679, 697, 702, 705, 712, 715, 720, 721, 737, 745, 748, 750, 751,
   754, 769, 773, 784, 796, 800, 801, 810, 811, 825, 847, 852, 855, 874, 967, 976, 1000]

/-- The `23` numbers in `[1, 1000]` belonging to `S₄(1000)` and `S₅(1000)`. -/
@[expose, nolint defsWithUnderscore] def seq4List1000 : List ℕ :=
  [1, 10, 11, 25, 52, 100, 101, 110, 111, 125, 152, 205, 215, 250, 251,
   455, 502, 512, 520, 521, 545, 554, 1000]

theorem seq2List1000_def :
    seq2List1000 =
      [1, 5, 10, 11, 15, 25, 50, 51, 52, 100, 101, 105, 110, 111, 115, 125, 150, 151, 152,
       205, 215, 250, 251, 255, 357, 375, 455, 500, 501, 502, 510, 511, 512, 520, 521, 525,
       537, 545, 552, 554, 573, 735, 753, 1000] :=
  rfl

theorem seq3List1000_def :
    seq3List1000 =
      [1, 2, 3, 5, 8, 10, 11, 12, 13, 15, 18, 20, 21, 24, 25, 27, 30, 31, 42, 45, 50, 51, 52,
       54, 55, 56, 57, 65, 72, 75, 80, 81, 100, 101, 102, 103, 105, 108, 110, 111, 112, 113, 115,
       118, 120, 121, 124, 125, 127, 130, 131, 142, 145, 150, 151, 152, 154, 155, 156, 157, 165,
       172, 175, 180, 181, 200, 201, 204, 205, 207, 210, 211, 214, 215, 217, 222, 225, 235, 240,
       241, 250, 251, 252, 253, 255, 258, 270, 271, 285, 300, 301, 310, 311, 325, 352, 355, 377,
       402, 405, 412, 415, 420, 421, 445, 450, 451, 454, 455, 457, 475, 478, 487, 500, 501, 502,
       504, 505, 506, 507, 510, 511, 512, 514, 515, 516, 517, 520, 521, 522, 523, 525, 528, 532,
       535, 540, 541, 544, 545, 547, 550, 551, 552, 553, 554, 558, 560, 561, 570, 571, 574, 582,
       585, 605, 615, 650, 651, 679, 697, 702, 705, 712, 715, 720, 721, 737, 745, 748, 750, 751,
       754, 769, 773, 784, 796, 800, 801, 810, 811, 825, 847, 852, 855, 874, 967, 976, 1000] :=
  rfl

theorem seq4List1000_def :
    seq4List1000 =
      [1, 10, 11, 25, 52, 100, 101, 110, 111, 125, 152, 205, 215, 250, 251,
       455, 502, 512, 520, 521, 545, 554, 1000] :=
  rfl

private def allProds1000 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 35, 36,
   40, 42, 45, 48, 49, 50, 54, 56, 60, 63, 64, 70, 72, 75, 80, 81, 84, 90, 96, 98, 100, 105,
   108, 112, 120, 125, 126, 128, 135, 140, 144, 147, 150, 160, 162, 168, 175, 180, 189, 192,
   196, 200, 210, 216, 224, 225, 240, 243, 245, 252, 256, 270, 280, 288, 294, 315, 320, 324,
   336, 343, 360, 378, 384, 392, 405, 432, 441, 448, 486, 504, 512, 567, 576, 648, 729]

private def happyProds2 : List ℕ := [1, 5, 10, 50, 100, 105]

private def happyProds3 : List ℕ :=
  [1, 2, 3, 5, 8, 10, 14, 20, 25, 30, 35, 50, 75, 80, 100, 140, 147, 200, 224, 378]

private def happyProds4 : List ℕ := [1, 10, 100]

private lemma nonzeroDigitProd_mem_allProds1000 {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 1000) :
    nonzeroDigitProd m ∈ allProds1000 := by
  have hall : allBelowPow2
      (fun i ↦ i == 0 || 1000 < i || decide (nonzeroDigitProd i ∈ allProds1000))
      10 0 = true := by
    decide
  have hm := (allBelowPow2_eq_true_iff _ 10 0).mp hall m (by omega)
  simp only [Nat.zero_add, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  rcases hm with (rfl | hgt) | hmem
  · omega
  · omega
  · exact hmem

private lemma isPowVariantHappy_step_iff_prod {e m : ℕ} (hm : 0 < m) :
    IsPowVariantHappy e m ↔
      IsPowVariantHappy e ((nonzeroDigitProd m) ^ e) := by
  rw [← isPowVariantHappy_powVariantStep_iff hm, powVariantStep_def]

private lemma reachesOneWithin_succ_eq {e fuel m : ℕ} (hm : 1 < m) :
    reachesOneWithin e (fuel + 1) m =
      reachesOneWithin e fuel ((nonzeroDigitProd m) ^ e) := by
  have hne : m ≠ 1 := by omega
  rw [reachesOneWithin_succ]
  simp [hne, powVariantStep_def]

private lemma verifyTwoProds_all :
    allProds1000.all (fun p ↦
      if p ∈ happyProds2 then reachesOneWithin 2 2 (p ^ 2)
      else !reachesOneWithin 2 22 (p ^ 2) && terminatesOrLoopsAux 2 22 (p ^ 2) []) = true := by
  decide

private lemma isVariantHappy_iff_prod_mem_happyProds2 {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 1000) :
    IsVariantHappy m ↔ nonzeroDigitProd m ∈ happyProds2 := by
  have hp : nonzeroDigitProd m ∈ allProds1000 := nonzeroDigitProd_mem_allProds1000 h1 h2
  have hall := List.all_eq_true.mp verifyTwoProds_all _ hp
  rw [← isPowVariantHappy_two_iff, isPowVariantHappy_step_iff_prod (by omega)]
  split_ifs at hall with hmem
  · exact ⟨fun _ ↦ hmem,
      fun _ ↦ isPowVariantHappy_of_reachesOneWithin (Nat.pow_pos (nonzeroDigitProd_pos m)) hall⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
    have hnot : ¬ IsPowVariantHappy 2 ((nonzeroDigitProd m) ^ 2) := by
      rcases reachesOneWithin_or_not_of_terminatesOrLoops hall.2 with h22 | hnot
      · rw [h22] at hall
        exact absurd hall.1 (by decide)
      · exact hnot
    exact ⟨fun h ↦ absurd h hnot, fun hm' ↦ absurd hm' hmem⟩

private lemma prod_mem_happyProds2_iff {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 1000) :
    nonzeroDigitProd m ∈ happyProds2 ↔ m ∈ seq2List1000 := by
  have hall : allBelowPow2 (fun i ↦
      i == 0 || 1000 < i ||
        (decide (nonzeroDigitProd i ∈ happyProds2) == decide (i ∈ seq2List1000)))
      10 0 = true := by
    decide
  have hm := (allBelowPow2_eq_true_iff _ 10 0).mp hall m (by omega)
  simp only [Nat.zero_add, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  rcases hm with (rfl | hgt) | heq
  · omega
  · omega
  · exact decide_eq_decide.mp heq

private lemma mem_seq2List1000_le_1000 :
    seq2List1000.all (fun m ↦ decide (1 ≤ m ∧ m ≤ 1000)) = true := by
  decide

/-- Exact characterization of `S₂(1000)`: the `44` variant happy numbers at most `1000`. -/
theorem variantSeqFinset_two_1000 :
    variantSeqFinset 2 1000 = seq2List1000.toFinset := by
  ext m
  rw [mem_variantSeqFinset_iff, isPowVariantHappy_two_iff, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2, hh⟩
    exact (prod_mem_happyProds2_iff h1 h2).mp
      ((isVariantHappy_iff_prod_mem_happyProds2 h1 h2).mp hh)
  · intro hm
    have hb := List.all_eq_true.mp mem_seq2List1000_le_1000 m hm
    simp only [decide_eq_true_eq] at hb
    refine ⟨hb.1, hb.2, ?_⟩
    exact (isVariantHappy_iff_prod_mem_happyProds2 hb.1 hb.2).mpr
      ((prod_mem_happyProds2_iff hb.1 hb.2).mpr hm)

private lemma seq2List1000_toFinset_card : seq2List1000.toFinset.card = 44 := by
  have hinc : isStrictInc seq2List1000 = true := by decide
  rw [toFinset_card_of_isStrictInc hinc]
  rfl

/-- The cardinality `|S₂(1000)| = 44`. -/
theorem card_variantSeqFinset_two_1000 :
    (variantSeqFinset 2 1000).card = 44 := by
  rw [variantSeqFinset_two_1000, seq2List1000_toFinset_card]

/-- Every variant happy number at most `1000` converges to `1` in at most `3` steps. -/
theorem stepsToOne_le_three_of_mem_variantSeqFinset_two_1000 {k : ℕ}
    (hk : k ∈ variantSeqFinset 2 1000) : stepsToOne 2 k ≤ 3 := by
  rw [variantSeqFinset_two_1000, List.mem_toFinset] at hk
  have hall : seq2List1000.all (fun m ↦ reachesOneWithin 2 3 m) = true := by decide
  exact stepsToOne_le_of_reachesOneWithin (List.all_eq_true.mp hall k hk)

/-! #### Fast base-`10 ^ (2 ^ d)` splitting for `nonzeroDigitProd` (for `e = 3`) -/

private lemma digits_add_pow_ten_mul {k q r : ℕ} (hr : r < 10 ^ k) (hq : 0 < q) :
    (Nat.digits 10 (r + 10 ^ k * q)).filter (· ≠ 0) =
      (Nat.digits 10 r).filter (· ≠ 0) ++ (Nat.digits 10 q).filter (· ≠ 0) := by
  have hlen : (Nat.digits 10 r).length ≤ k := (Nat.digits_length_le_iff (by omega) r).mpr hr
  have hdig : Nat.digits 10 r ++ List.replicate (k - (Nat.digits 10 r).length) 0 ++
      Nat.digits 10 q = Nat.digits 10 (r + 10 ^ k * q) := by
    rw [Nat.digits_append_zeroes_append_digits (by omega) hq, Nat.add_sub_cancel' hlen]
  rw [← hdig, List.filter_append, List.filter_append, List.filter_replicate]
  simp

private lemma nonzeroDigitProd_split (n k : ℕ) :
    nonzeroDigitProd n = nonzeroDigitProd (n / 10 ^ k) * nonzeroDigitProd (n % 10 ^ k) := by
  by_cases hq : n / 10 ^ k = 0
  · have hlt : n < 10 ^ k := Nat.div_eq_zero_iff_lt (by positivity) |>.mp hq
    rw [hq, nonzeroDigitProd_zero, one_mul, Nat.mod_eq_of_lt hlt]
  · have hqpos : 0 < n / 10 ^ k := Nat.pos_of_ne_zero hq
    have hrem : n % 10 ^ k < 10 ^ k := Nat.mod_lt n (by positivity)
    have hdecomp : n = n % 10 ^ k + 10 ^ k * (n / 10 ^ k) := by
      have := Nat.div_add_mod n (10 ^ k)
      omega
    conv_lhs => rw [hdecomp]
    rw [nonzeroDigitProd_def, digits_add_pow_ten_mul hrem hqpos, List.prod_append,
      ← nonzeroDigitProd_def, ← nonzeroDigitProd_def, mul_comm]

private def tenPow2 : ℕ → ℕ
  | 0 => 10
  | d + 1 =>
    let x := tenPow2 d
    x * x

private lemma tenPow2_eq (d : ℕ) : tenPow2 d = 10 ^ 2 ^ d := by
  induction d with
  | zero => simp [tenPow2]
  | succ d ih =>
    simp only [tenPow2]
    rw [ih, Nat.pow_succ, Nat.pow_mul]
    ring

private def fastProd : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 1 else n
  | d + 1, n =>
    let b := tenPow2 d
    if n < b then fastProd d n
    else fastProd d (n / b) * fastProd d (n % b)

private lemma fastProd_eq_nonzeroDigitProd {d n : ℕ} (hn : n < 10 ^ 2 ^ d) :
    fastProd d n = nonzeroDigitProd n := by
  induction d generalizing n with
  | zero =>
    simp only [fastProd]
    simp only [pow_zero, pow_one] at hn
    split_ifs with h0
    · subst h0
      simp
    · rw [nonzeroDigitProd_def, Nat.digits_of_lt 10 n h0 hn]
      simp [h0]
  | succ d ih =>
    simp only [fastProd, tenPow2_eq]
    split_ifs with hlt
    · exact ih hlt
    · have hsq : 10 ^ 2 ^ (d + 1) = 10 ^ 2 ^ d * 10 ^ 2 ^ d := by
        rw [Nat.pow_succ, Nat.pow_mul]
        ring
      have hq : n / 10 ^ 2 ^ d < 10 ^ 2 ^ d := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        omega
      have hr : n % 10 ^ 2 ^ d < 10 ^ 2 ^ d := Nat.mod_lt n (by positivity)
      rw [ih hq, ih hr, ← nonzeroDigitProd_split]

private def fastCheck3 : ℕ → ℕ → Option Bool
  | 0, n => some (decide (n = 1))
  | fuel + 1, n =>
    if n = 1 then some true
    else if n < tenPow2 9 then fastCheck3 fuel ((fastProd 9 n) ^ 3)
    else none

private lemma reachesOneWithin_three_of_fastCheck3 {fuel n : ℕ} {b : Bool}
    (h : fastCheck3 fuel n = some b) : reachesOneWithin 3 fuel n = b := by
  induction fuel generalizing n with
  | zero =>
    simp only [fastCheck3, Option.some.injEq] at h
    rw [reachesOneWithin_zero, h]
  | succ fuel ih =>
    simp only [fastCheck3, tenPow2_eq] at h
    split_ifs at h with hn1 hlt
    · subst hn1
      simp only [Option.some.injEq] at h
      subst h
      rw [reachesOneWithin_succ]
      simp
    · have hp : fastProd 9 n = nonzeroDigitProd n := fastProd_eq_nonzeroDigitProd hlt
      rw [hp] at h
      have hrec := ih h
      rw [reachesOneWithin_succ]
      simp [hn1, powVariantStep_def, hrec]

private lemma reachesOneWithin_three_9_prod_iff {p : ℕ} (hp : p ∈ allProds1000) :
    reachesOneWithin 3 9 (p ^ 3) = true ↔ p ∈ happyProds3 := by
  have hall : allProds1000.all
      (fun q ↦ fastCheck3 9 (q ^ 3) == some (decide (q ∈ happyProds3))) = true := by
    decide
  have h := List.all_eq_true.mp hall p hp
  simp only [beq_iff_eq] at h
  rw [reachesOneWithin_three_of_fastCheck3 h, decide_eq_true_eq]

private lemma prod_mem_happyProds3_iff {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 1000) :
    nonzeroDigitProd m ∈ happyProds3 ↔ m ∈ seq3List1000 := by
  have hall : allBelowPow2 (fun i ↦
      i == 0 || 1000 < i ||
        (decide (nonzeroDigitProd i ∈ happyProds3) == decide (i ∈ seq3List1000)))
      10 0 = true := by
    decide
  have hm := (allBelowPow2_eq_true_iff _ 10 0).mp hall m (by omega)
  simp only [Nat.zero_add, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  rcases hm with (rfl | hgt) | heq
  · omega
  · omega
  · exact decide_eq_decide.mp heq

private lemma reachesOneWithin_three_10_iff {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 1000) :
    reachesOneWithin 3 10 m = true ↔ m ∈ seq3List1000 := by
  by_cases hm1 : m = 1
  · subst hm1
    have hmem : 1 ∈ seq3List1000 := by
      rw [seq3List1000_def]
      exact List.mem_cons_self
    exact ⟨fun _ ↦ hmem, fun _ ↦ by decide⟩
  · have hlt : 1 < m := by omega
    rw [reachesOneWithin_succ_eq hlt,
      reachesOneWithin_three_9_prod_iff (nonzeroDigitProd_mem_allProds1000 h1 h2),
      prod_mem_happyProds3_iff h1 h2]

private lemma mem_seq3List1000_le_1000 :
    seq3List1000.all (fun m ↦ decide (1 ≤ m ∧ m ≤ 1000)) = true := by
  decide

/-- Every number in `seq3List1000` belongs to `S₃(1000)` unconditionally. -/
theorem seq3List1000_subset_variantSeqFinset_three_1000 :
    seq3List1000.toFinset ⊆ variantSeqFinset 3 1000 := by
  intro m hm
  rw [List.mem_toFinset] at hm
  rw [mem_variantSeqFinset_iff]
  have hb := List.all_eq_true.mp mem_seq3List1000_le_1000 m hm
  simp only [decide_eq_true_eq] at hb
  exact ⟨hb.1, hb.2, isPowVariantHappy_of_reachesOneWithin (by omega)
    ((reachesOneWithin_three_10_iff hb.1 hb.2).mpr hm)⟩

private lemma seq3List1000_toFinset_card : seq3List1000.toFinset.card = 186 := by
  have hinc : isStrictInc seq3List1000 = true := by decide
  rw [toFinset_card_of_isStrictInc hinc]
  rfl

/-- Unconditional lower bound `186 ≤ |S₃(1000)|`. -/
theorem card_variantSeqFinset_three_1000_ge :
    186 ≤ (variantSeqFinset 3 1000).card := by
  rw [← seq3List1000_toFinset_card]
  exact Finset.card_le_card seq3List1000_subset_variantSeqFinset_three_1000

/-- Under Conjecture 5 (`ExponentThreeTenStepConjecture`), `S₃(1000)` consists of the exact
`186` integers listed in Section 5.1. -/
theorem variantSeqFinset_three_1000 (hconj : ExponentThreeTenStepConjecture) :
    variantSeqFinset 3 1000 = seq3List1000.toFinset := by
  apply Finset.Subset.antisymm _ seq3List1000_subset_variantSeqFinset_three_1000
  intro m hm
  rw [mem_variantSeqFinset_iff] at hm
  rw [List.mem_toFinset]
  exact (reachesOneWithin_three_10_iff hm.1 hm.2.1).mp
    (reachesOneWithin_stepsToOne hm.2.2 (hconj m hm.2.2))

/-- Under Conjecture 5 (`ExponentThreeTenStepConjecture`), `|S₃(1000)| = 186`. -/
theorem card_variantSeqFinset_three_1000 (hconj : ExponentThreeTenStepConjecture) :
    (variantSeqFinset 3 1000).card = 186 := by
  rw [variantSeqFinset_three_1000 hconj, seq3List1000_toFinset_card]

/-- Verification of Conjecture 4 at `n = 1000`: `|S₂(1000)| ≤ |S₃(1000)|` (unconditional). -/
theorem card_variantSeqFinset_two_le_three_1000 :
    (variantSeqFinset 2 1000).card ≤ (variantSeqFinset 3 1000).card := by
  rw [card_variantSeqFinset_two_1000]
  exact Nat.le_trans (by decide) card_variantSeqFinset_three_1000_ge

private lemma reachesOneWithin_four_1_prod_iff {p : ℕ} (hp : p ∈ allProds1000) :
    reachesOneWithin 4 1 (p ^ 4) = true ↔ p ∈ happyProds4 := by
  have hall : allProds1000.all
      (fun q ↦ reachesOneWithin 4 1 (q ^ 4) == decide (q ∈ happyProds4)) = true := by
    decide
  have h := List.all_eq_true.mp hall p hp
  simp only [beq_iff_eq] at h
  rw [h, decide_eq_true_eq]

private lemma reachesOneWithin_five_1_prod_iff {p : ℕ} (hp : p ∈ allProds1000) :
    reachesOneWithin 5 1 (p ^ 5) = true ↔ p ∈ happyProds4 := by
  have hall : allProds1000.all
      (fun q ↦ reachesOneWithin 5 1 (q ^ 5) == decide (q ∈ happyProds4)) = true := by
    decide
  have h := List.all_eq_true.mp hall p hp
  simp only [beq_iff_eq] at h
  rw [h, decide_eq_true_eq]

private lemma prod_mem_happyProds4_iff {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 1000) :
    nonzeroDigitProd m ∈ happyProds4 ↔ m ∈ seq4List1000 := by
  have hall : allBelowPow2 (fun i ↦
      i == 0 || 1000 < i ||
        (decide (nonzeroDigitProd i ∈ happyProds4) == decide (i ∈ seq4List1000)))
      10 0 = true := by
    decide
  have hm := (allBelowPow2_eq_true_iff _ 10 0).mp hall m (by omega)
  simp only [Nat.zero_add, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
  rcases hm with (rfl | hgt) | heq
  · omega
  · omega
  · exact decide_eq_decide.mp heq

/-- For `1 ≤ m ≤ 1000`, `powVariantStep 4` reaches `1` in at most `2` steps if and only if
`m ∈ seq4List1000`. -/
theorem reachesOneWithin_four_2_iff {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 1000) :
    reachesOneWithin 4 2 m = true ↔ m ∈ seq4List1000 := by
  by_cases hm1 : m = 1
  · subst hm1
    have hmem : 1 ∈ seq4List1000 := by
      rw [seq4List1000_def]
      exact List.mem_cons_self
    exact ⟨fun _ ↦ hmem, fun _ ↦ by decide⟩
  · have hlt : 1 < m := by omega
    rw [reachesOneWithin_succ_eq hlt,
      reachesOneWithin_four_1_prod_iff (nonzeroDigitProd_mem_allProds1000 h1 h2),
      prod_mem_happyProds4_iff h1 h2]

/-- For `1 ≤ m ≤ 1000`, `powVariantStep 5` reaches `1` in at most `2` steps if and only if
`m ∈ seq4List1000`. -/
theorem reachesOneWithin_five_2_iff {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 1000) :
    reachesOneWithin 5 2 m = true ↔ m ∈ seq4List1000 := by
  by_cases hm1 : m = 1
  · subst hm1
    have hmem : 1 ∈ seq4List1000 := by
      rw [seq4List1000_def]
      exact List.mem_cons_self
    exact ⟨fun _ ↦ hmem, fun _ ↦ by decide⟩
  · have hlt : 1 < m := by omega
    rw [reachesOneWithin_succ_eq hlt,
      reachesOneWithin_five_1_prod_iff (nonzeroDigitProd_mem_allProds1000 h1 h2),
      prod_mem_happyProds4_iff h1 h2]

private lemma mem_seq4List1000_le_1000 :
    seq4List1000.all (fun m ↦ decide (1 ≤ m ∧ m ≤ 1000)) = true := by
  decide

/-- Every number in `seq4List1000` belongs to `S₄(1000)` unconditionally. -/
theorem seq4List1000_subset_variantSeqFinset_four_1000 :
    seq4List1000.toFinset ⊆ variantSeqFinset 4 1000 := by
  intro m hm
  rw [List.mem_toFinset] at hm
  rw [mem_variantSeqFinset_iff]
  have hb := List.all_eq_true.mp mem_seq4List1000_le_1000 m hm
  simp only [decide_eq_true_eq] at hb
  exact ⟨hb.1, hb.2, isPowVariantHappy_of_reachesOneWithin (by omega)
    ((reachesOneWithin_four_2_iff hb.1 hb.2).mpr hm)⟩

/-- Every number in `seq4List1000` belongs to `S₅(1000)` unconditionally. -/
theorem seq4List1000_subset_variantSeqFinset_five_1000 :
    seq4List1000.toFinset ⊆ variantSeqFinset 5 1000 := by
  intro m hm
  rw [List.mem_toFinset] at hm
  rw [mem_variantSeqFinset_iff]
  have hb := List.all_eq_true.mp mem_seq4List1000_le_1000 m hm
  simp only [decide_eq_true_eq] at hb
  exact ⟨hb.1, hb.2, isPowVariantHappy_of_reachesOneWithin (by omega)
    ((reachesOneWithin_five_2_iff hb.1 hb.2).mpr hm)⟩

/-- Unconditional bounded-horizon characterization for `e = 4`: the elements of `[1, 1000]`
reaching `1` within `2` steps under `powVariantStep 4` are precisely `seq4List1000`. -/
theorem filter_reachesOneWithin_four_2_1000 :
    (Finset.Icc 1 1000).filter (fun m ↦ reachesOneWithin 4 2 m = true) =
      seq4List1000.toFinset := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
  constructor
  · rintro ⟨⟨h1, h2⟩, hr⟩
    exact (reachesOneWithin_four_2_iff h1 h2).mp hr
  · intro hm
    have hb := List.all_eq_true.mp mem_seq4List1000_le_1000 m hm
    simp only [decide_eq_true_eq] at hb
    exact ⟨hb, (reachesOneWithin_four_2_iff hb.1 hb.2).mpr hm⟩

/-- Unconditional bounded-horizon characterization for `e = 5`: the elements of `[1, 1000]`
reaching `1` within `2` steps under `powVariantStep 5` are precisely `seq4List1000`. -/
theorem filter_reachesOneWithin_five_2_1000 :
    (Finset.Icc 1 1000).filter (fun m ↦ reachesOneWithin 5 2 m = true) =
      seq4List1000.toFinset := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
  constructor
  · rintro ⟨⟨h1, h2⟩, hr⟩
    exact (reachesOneWithin_five_2_iff h1 h2).mp hr
  · intro hm
    have hb := List.all_eq_true.mp mem_seq4List1000_le_1000 m hm
    simp only [decide_eq_true_eq] at hb
    exact ⟨hb, (reachesOneWithin_five_2_iff hb.1 hb.2).mpr hm⟩

/-- The `2`-step converging sets in `[1, 1000]` coincide for exponents `4` and `5`. -/
theorem filter_reachesOneWithin_four_eq_five_1000 :
    (Finset.Icc 1 1000).filter (fun m ↦ reachesOneWithin 4 2 m = true) =
      (Finset.Icc 1 1000).filter (fun m ↦ reachesOneWithin 5 2 m = true) := by
  rw [filter_reachesOneWithin_four_2_1000, filter_reachesOneWithin_five_2_1000]

/-! ### Exponent-`3` Trajectories of `4` and `217` -/

/-- First six steps of `4` under the exponent-`3` map `n ↦ P(n) ^ 3`:
`4 → 64 → 13824 → 7077888 → 5416169448144896 → 188436971148778297205194752000 →`
`1545896640285238037724131582088286996267008000000`. -/
theorem powVariantStep_three_four_trajectory :
    powVariantStep 3 4 = 64 ∧
      powVariantStep 3 64 = 13824 ∧
      powVariantStep 3 13824 = 7077888 ∧
      powVariantStep 3 7077888 = 5416169448144896 ∧
      powVariantStep 3 5416169448144896 = 188436971148778297205194752000 ∧
      powVariantStep 3 188436971148778297205194752000 =
        1545896640285238037724131582088286996267008000000 := by
  decide

/-- Eight-step convergence of `217` under `n ↦ P(n) ^ 3`:
`217 → 2744 → 11239424 → 5159780352 → 54010152000000000 → 8000000 → 512 → 1000 → 1`. -/
theorem powVariantStep_three_217_trajectory :
    powVariantStep 3 217 = 2744 ∧
      powVariantStep 3 2744 = 11239424 ∧
      powVariantStep 3 11239424 = 5159780352 ∧
      powVariantStep 3 5159780352 = 54010152000000000 ∧
      powVariantStep 3 54010152000000000 = 8000000 ∧
      powVariantStep 3 8000000 = 512 ∧
      powVariantStep 3 512 = 1000 ∧
      powVariantStep 3 1000 = 1 := by
  decide

/-- `217` belongs to `S₃`. -/
theorem isPowVariantHappy_three_217 : IsPowVariantHappy 3 217 :=
  ⟨by omega, 8, by decide⟩

/-- `217` reaches `1` under `powVariantStep 3` in exactly `8` steps. -/
theorem stepsToOne_three_217 : stepsToOne 3 217 = 8 := by
  apply stepsToOne_eq_of_forall_ne (by decide)
  intro t ht
  interval_cases t <;> decide

end Papers.arxiv_2203_03381
