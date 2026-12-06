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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Happy Numbers Variant and Digit-Product Iteration Foundations

Basic definitions, `@[simp]` / unfolding APIs, digit-insertion and permutation invariance,
and introductory examples for Luca Onnis, *"On a variant of the happy numbers and their
generalizations"*, `arXiv:2203.03381v1` (`math.GM`, 2022).

## Main declarations

- `Papers.arxiv_2203_03381.happyStep`, `Papers.arxiv_2203_03381.IsHappyNumber`: standard
  base-10 happy number iteration (`A007770`).
- `Papers.arxiv_2203_03381.nonzeroDigitProd`, `Papers.arxiv_2203_03381.variantStep`,
  `Papers.arxiv_2203_03381.IsVariantHappy`: product of nonzero decimal digits $P(n)$, squaring
  iteration $n \mapsto P(n)^2$, and variant happy numbers (`A351327`).
- `Papers.arxiv_2203_03381.powVariantStep`, `Papers.arxiv_2203_03381.IsPowVariantHappy`,
  `Papers.arxiv_2203_03381.stepsToOne`, `Papers.arxiv_2203_03381.variantSeqSet`,
  `Papers.arxiv_2203_03381.variantSeqFinset`: higher-exponent iteration $n \mapsto P(n)^e$,
  convergence step count, and sequence sets $S_e$ and $S_e(n)$.
- `Papers.arxiv_2203_03381.isVariantHappy_insert_one`,
  `Papers.arxiv_2203_03381.isVariantHappy_insert_zero`,
  `Papers.arxiv_2203_03381.isVariantHappy_perm_digits`,
  `Papers.arxiv_2203_03381.isVariantHappy_ten_pow`,
  `Papers.arxiv_2203_03381.infinite_variantSeqSet_two`: invariance under inserting `1`s,
  inserting `0`s, or permuting decimal digits, 1-step convergence of powers of $10$, and
  infinitude of `variantSeqSet 2`.

## Source correspondence

- Section 1.1 (`Happy numbers`): `happyStep`, `IsHappyNumber`, `isHappyNumber_seven`.
- Section 1.2 (`Variant of happy numbers`): `nonzeroDigitProd`, `variantStep`, `IsVariantHappy`,
  `isVariantHappy_375`, `not_isVariantHappy_four`.
- Section 1.2.1 (`First observations regarding this variant`): `isVariantHappy_insert_one`,
  `isVariantHappy_insert_zero`, `isVariantHappy_perm_digits`, `isVariantHappy_ten_pow`,
  `infinite_variantSeqSet_two`, `variantStep_eq_replace_zero_one`.
- Section 5.1 (`Higher exponents`): `powVariantStep`, `IsPowVariantHappy`, `variantSeqSet`,
  `variantSeqFinset`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_03381

/-- Sum of squares of base-10 digits of `k`, defining the classical happy-number map (`A007770`). -/
@[expose, nolint defsWithUnderscore] def happyStep (k : ℕ) : ℕ :=
  ((Nat.digits 10 k).map (fun d ↦ d ^ 2)).sum

/-- A natural number `k` is a classical happy number (`A007770`) if iterating `happyStep`
reaches `1`. -/
@[expose, nolint defsWithUnderscore] def IsHappyNumber (k : ℕ) : Prop :=
  ∃ s : ℕ, happyStep^[s] k = 1

/-- Product $P(n)$ of the nonzero base-10 digits of `n` (with empty product `1` at `n = 0`). -/
@[expose, nolint defsWithUnderscore] def nonzeroDigitProd (n : ℕ) : ℕ :=
  ((Nat.digits 10 n).filter (· ≠ 0)).prod

/-- One iteration step $n \mapsto P(n)^2$ of the variant happy-number sequence (`A351327`). -/
@[expose, nolint defsWithUnderscore] def variantStep (n : ℕ) : ℕ :=
  (nonzeroDigitProd n) ^ 2

/-- Generalized iteration step $n \mapsto P(n)^e$ raising the product of nonzero base-10 digits
to the `e`-th power. -/
@[expose, nolint defsWithUnderscore] def powVariantStep (e n : ℕ) : ℕ :=
  (nonzeroDigitProd n) ^ e

/-- A positive integer `n` is a term of the variant happy-number sequence (`A351327`) if iterating
`variantStep` reaches `1`. -/
@[expose, nolint defsWithUnderscore] def IsVariantHappy (n : ℕ) : Prop :=
  0 < n ∧ ∃ s : ℕ, variantStep^[s] n = 1

/-- A positive integer `n` belongs to the generalized sequence $S_e$ if iterating
`powVariantStep e` reaches `1`. -/
@[expose, nolint defsWithUnderscore] def IsPowVariantHappy (e n : ℕ) : Prop :=
  0 < n ∧ ∃ s : ℕ, (powVariantStep e)^[s] n = 1

/-- Minimum number of iterations of `powVariantStep e` needed to reach `1` from `n` (defaulting to
`0` if `1` is never reached). -/
@[expose, nolint defsWithUnderscore] noncomputable def stepsToOne (e n : ℕ) : ℕ := by
  classical
  exact if h : ∃ s : ℕ, (powVariantStep e)^[s] n = 1 then Nat.find h else 0

/-- The set $S_e$ of positive integers whose trajectory under `powVariantStep e` reaches `1`. -/
@[expose, nolint defsWithUnderscore] def variantSeqSet (e : ℕ) : Set ℕ :=
  {m : ℕ | IsPowVariantHappy e m}

/-- The finite set $S_e(n)$ of elements of $S_e$ bounded above by `n`. -/
@[nolint defsWithUnderscore] noncomputable def variantSeqFinset (e n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter (fun m ↦ IsPowVariantHappy e m)

/-- Predicate stating that every base-10 digit of `n` is either `0` or `1`. -/
@[expose, nolint defsWithUnderscore] def HasBinaryDigits (n : ℕ) : Prop :=
  ∀ d ∈ Nat.digits 10 n, d = 0 ∨ d = 1

/-- Predicate stating that every prime factor of `n` lies in `{2, 3, 5, 7}`. -/
@[expose, nolint defsWithUnderscore] def IsSevenSmooth (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7

/-- Number of occurrences of digit `d` in the base-10 expansion of `n`. -/
@[expose, nolint defsWithUnderscore] def digitCount (n d : ℕ) : ℕ :=
  (Nat.digits 10 n).count d

/-- Bounded-fuel decidable check testing whether `powVariantStep e` reaches `1` within `fuel`
steps. -/
@[expose, nolint defsWithUnderscore] def reachesOneWithin (e : ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | fuel + 1, n => decide (n = 1) || reachesOneWithin e fuel (powVariantStep e n)

/-! ### Unfolding and `@[simp]` APIs -/

theorem happyStep_def (k : ℕ) :
    happyStep k = ((Nat.digits 10 k).map (fun d ↦ d ^ 2)).sum := rfl

theorem isHappyNumber_def (k : ℕ) :
    IsHappyNumber k ↔ ∃ s : ℕ, happyStep^[s] k = 1 := Iff.rfl

theorem nonzeroDigitProd_def (n : ℕ) :
    nonzeroDigitProd n = ((Nat.digits 10 n).filter (· ≠ 0)).prod := rfl

theorem variantStep_def (n : ℕ) :
    variantStep n = (nonzeroDigitProd n) ^ 2 := rfl

theorem powVariantStep_def (e n : ℕ) :
    powVariantStep e n = (nonzeroDigitProd n) ^ e := rfl

@[simp]
theorem powVariantStep_two (n : ℕ) : powVariantStep 2 n = variantStep n := rfl

theorem isVariantHappy_def (n : ℕ) :
    IsVariantHappy n ↔ 0 < n ∧ ∃ s : ℕ, variantStep^[s] n = 1 := Iff.rfl

theorem isPowVariantHappy_def (e n : ℕ) :
    IsPowVariantHappy e n ↔ 0 < n ∧ ∃ s : ℕ, (powVariantStep e)^[s] n = 1 := Iff.rfl

@[simp]
theorem isPowVariantHappy_two_iff (n : ℕ) :
    IsPowVariantHappy 2 n ↔ IsVariantHappy n := Iff.rfl

theorem stepsToOne_def (e n : ℕ) :
    stepsToOne e n = by
      classical
      exact if h : ∃ s : ℕ, (powVariantStep e)^[s] n = 1 then Nat.find h else 0 := rfl

@[simp]
theorem mem_variantSeqSet_iff {e m : ℕ} :
    m ∈ variantSeqSet e ↔ IsPowVariantHappy e m := Iff.rfl

@[simp]
theorem mem_variantSeqFinset_iff {e n m : ℕ} :
    m ∈ variantSeqFinset e n ↔ 1 ≤ m ∧ m ≤ n ∧ IsPowVariantHappy e m := by
  classical
  simp [variantSeqFinset, Finset.mem_Icc, and_assoc]

theorem hasBinaryDigits_iff (n : ℕ) :
    HasBinaryDigits n ↔ ∀ d ∈ Nat.digits 10 n, d = 0 ∨ d = 1 := Iff.rfl

theorem isSevenSmooth_iff (n : ℕ) :
    IsSevenSmooth n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := Iff.rfl

theorem digitCount_def (n d : ℕ) :
    digitCount n d = (Nat.digits 10 n).count d := rfl

@[simp]
theorem nonzeroDigitProd_zero : nonzeroDigitProd 0 = 1 := by
  simp [nonzeroDigitProd]

@[simp]
theorem nonzeroDigitProd_one : nonzeroDigitProd 1 = 1 := by
  decide

@[simp]
theorem variantStep_one : variantStep 1 = 1 := by
  decide

@[simp]
theorem powVariantStep_one (e : ℕ) : powVariantStep e 1 = 1 := by
  simp [powVariantStep]

private lemma list_prod_pos {L : List ℕ} (h : ∀ x ∈ L, 0 < x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- The product of nonzero base-10 digits of any natural number is positive. -/
theorem nonzeroDigitProd_pos (n : ℕ) : 0 < nonzeroDigitProd n := by
  rw [nonzeroDigitProd_def]
  apply list_prod_pos
  intro x hx
  simp only [List.mem_filter, decide_eq_true_eq] at hx
  exact Nat.pos_of_ne_zero hx.2

/-- Every output of `variantStep` is strictly positive. -/
theorem variantStep_pos (n : ℕ) : 0 < variantStep n := by
  rw [variantStep_def]
  exact Nat.pow_pos (nonzeroDigitProd_pos n)

/-- Every output of `powVariantStep` is strictly positive. -/
theorem powVariantStep_pos (e n : ℕ) : 0 < powVariantStep e n := by
  rw [powVariantStep_def]
  exact Nat.pow_pos (nonzeroDigitProd_pos n)

/-- Every nonzero base-10 digit of `n` divides `nonzeroDigitProd n`. -/
theorem nonzeroDigitProd_dvd_of_mem_digits {n d : ℕ} (hd : d ∈ Nat.digits 10 n) (hd0 : d ≠ 0) :
    d ∣ nonzeroDigitProd n := by
  rw [nonzeroDigitProd_def]
  apply List.dvd_prod
  simp [hd, hd0]

/-- Equivalent form of `variantStep n` replacing each zero base-10 digit by `1` before squaring
and multiplying. -/
theorem variantStep_eq_replace_zero_one (n : ℕ) :
    variantStep n = ((Nat.digits 10 n).map (fun d ↦ (if d = 0 then 1 else d) ^ 2)).prod := by
  rw [variantStep_def, nonzeroDigitProd_def]
  induction (Nat.digits 10 n) with
  | nil => simp
  | cons d tl ih =>
    by_cases hd : d = 0
    · subst hd
      simpa using ih
    · have hf : (d :: tl).filter (· ≠ 0) = d :: tl.filter (· ≠ 0) :=
        List.filter_cons_of_pos (by simp [hd])
      rw [hf, List.prod_cons, mul_pow, ih, List.map_cons, List.prod_cons]
      simp [hd]

/-! ### Digit-List Operations and Invariance Properties -/

private def stripTrailingZeros : List ℕ → List ℕ
  | [] => []
  | d :: tl =>
    let tl' := stripTrailingZeros tl
    if d = 0 ∧ tl' = [] then [] else d :: tl'

private lemma ofDigits_stripTrailingZeros (b : ℕ) (L : List ℕ) :
    Nat.ofDigits b (stripTrailingZeros L) = Nat.ofDigits b L := by
  induction L with
  | nil => rfl
  | cons d tl ih =>
    simp only [stripTrailingZeros]
    split_ifs with h
    · rcases h with ⟨rfl, htl⟩
      rw [Nat.ofDigits_cons, Nat.ofDigits_nil, ← ih, htl, Nat.ofDigits_nil]
      ring
    · rw [Nat.ofDigits_cons, Nat.ofDigits_cons, ih]

private lemma getLast_stripTrailingZeros_ne_zero {L : List ℕ} (hne : stripTrailingZeros L ≠ []) :
    (stripTrailingZeros L).getLast hne ≠ 0 := by
  induction L with
  | nil => contradiction
  | cons d tl ih =>
    have heq : stripTrailingZeros (d :: tl) =
        if d = 0 ∧ stripTrailingZeros tl = [] then [] else d :: stripTrailingZeros tl := rfl
    split_ifs at heq with h
    · exact False.elim (hne heq)
    · simp only [heq]
      by_cases htl : stripTrailingZeros tl = []
      · have hd : d ≠ 0 := fun hd0 ↦ h ⟨hd0, htl⟩
        simp [htl, hd]
      · rw [List.getLast_cons htl]
        exact ih htl

private lemma mem_stripTrailingZeros {d : ℕ} {L : List ℕ} (h : d ∈ stripTrailingZeros L) :
    d ∈ L := by
  induction L with
  | nil => simp [stripTrailingZeros] at h
  | cons a tl ih =>
    simp only [stripTrailingZeros] at h
    split_ifs at h with ha
    · simp at h
    · simp only [List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (ih h)

private lemma filter_ne_zero_stripTrailingZeros (L : List ℕ) :
    (stripTrailingZeros L).filter (· ≠ 0) = L.filter (· ≠ 0) := by
  induction L with
  | nil => rfl
  | cons d tl ih =>
    simp only [stripTrailingZeros]
    split_ifs with h
    · rcases h with ⟨rfl, htl⟩
      rw [htl] at ih
      simpa using ih
    · by_cases hd : d = 0
      · subst hd
        simpa using ih
      · have hf1 : (d :: stripTrailingZeros tl).filter (· ≠ 0) =
            d :: (stripTrailingZeros tl).filter (· ≠ 0) :=
          List.filter_cons_of_pos (by simp [hd])
        have hf2 : (d :: tl).filter (· ≠ 0) = d :: tl.filter (· ≠ 0) :=
          List.filter_cons_of_pos (by simp [hd])
        rw [hf1, hf2, ih]

private lemma digits_ofDigits_eq_stripTrailingZeros {L : List ℕ} (hL : ∀ d ∈ L, d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 L) = stripTrailingZeros L := by
  have h1 : Nat.ofDigits 10 (stripTrailingZeros L) = Nat.ofDigits 10 L :=
    ofDigits_stripTrailingZeros 10 L
  rw [← h1]
  by_cases hne : stripTrailingZeros L = []
  · rw [hne]
    simp
  · exact Nat.digits_ofDigits 10 (by omega) (stripTrailingZeros L)
      (fun d hd ↦ hL d (mem_stripTrailingZeros hd))
      (fun h' ↦ getLast_stripTrailingZeros_ne_zero h')

private lemma ofDigits_eq_zero_iff_forall_zero {b : ℕ} (hb : 0 < b) (L : List ℕ) :
    Nat.ofDigits b L = 0 ↔ ∀ d ∈ L, d = 0 := by
  induction L with
  | nil => simp
  | cons d tl ih =>
    rw [Nat.ofDigits_cons, Nat.add_eq_zero_iff, Nat.mul_eq_zero, ih]
    constructor
    · rintro ⟨rfl, htl⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact (htl.resolve_left (Nat.ne_of_gt hb)) x hx
    · intro h
      refine ⟨h d List.mem_cons_self, Or.inr fun x hx ↦ h x (List.mem_cons_of_mem d hx)⟩

/-- For any base-10 digit list `L` (with entries `< 10`), `nonzeroDigitProd (Nat.ofDigits 10 L)`
equals the product of the nonzero elements of `L`. -/
theorem nonzeroDigitProd_ofDigits {L : List ℕ} (hL : ∀ d ∈ L, d < 10) :
    nonzeroDigitProd (Nat.ofDigits 10 L) = (L.filter (· ≠ 0)).prod := by
  rw [nonzeroDigitProd_def, digits_ofDigits_eq_stripTrailingZeros hL,
    filter_ne_zero_stripTrailingZeros]

/-- Inserting the digit `1` anywhere into a base-10 digit list preserves `nonzeroDigitProd`. -/
theorem nonzeroDigitProd_insert_one {L₁ L₂ : List ℕ}
    (h₁ : ∀ d ∈ L₁, d < 10) (h₂ : ∀ d ∈ L₂, d < 10) :
    nonzeroDigitProd (Nat.ofDigits 10 (L₁ ++ 1 :: L₂)) =
      nonzeroDigitProd (Nat.ofDigits 10 (L₁ ++ L₂)) := by
  have h12 : ∀ d ∈ L₁ ++ L₂, d < 10 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact h₁ d hd
    · exact h₂ d hd
  have h112 : ∀ d ∈ L₁ ++ 1 :: L₂, d < 10 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact h₁ d hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · omega
      · exact h₂ d hd
  rw [nonzeroDigitProd_ofDigits h112, nonzeroDigitProd_ofDigits h12]
  simp [List.filter_append]

/-- Inserting the digit `0` anywhere into a base-10 digit list preserves `nonzeroDigitProd`. -/
theorem nonzeroDigitProd_insert_zero {L₁ L₂ : List ℕ}
    (h₁ : ∀ d ∈ L₁, d < 10) (h₂ : ∀ d ∈ L₂, d < 10) :
    nonzeroDigitProd (Nat.ofDigits 10 (L₁ ++ 0 :: L₂)) =
      nonzeroDigitProd (Nat.ofDigits 10 (L₁ ++ L₂)) := by
  have h12 : ∀ d ∈ L₁ ++ L₂, d < 10 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact h₁ d hd
    · exact h₂ d hd
  have h102 : ∀ d ∈ L₁ ++ 0 :: L₂, d < 10 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact h₁ d hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · omega
      · exact h₂ d hd
  rw [nonzeroDigitProd_ofDigits h102, nonzeroDigitProd_ofDigits h12]
  simp [List.filter_append]

/-- Permuting a base-10 digit list preserves `nonzeroDigitProd`. -/
theorem nonzeroDigitProd_perm {L₁ L₂ : List ℕ} (hperm : L₁.Perm L₂)
    (h₁ : ∀ d ∈ L₁, d < 10) :
    nonzeroDigitProd (Nat.ofDigits 10 L₁) = nonzeroDigitProd (Nat.ofDigits 10 L₂) := by
  have h₂ : ∀ d ∈ L₂, d < 10 := fun d hd ↦ h₁ d (hperm.mem_iff.mpr hd)
  rw [nonzeroDigitProd_ofDigits h₁, nonzeroDigitProd_ofDigits h₂]
  exact (hperm.filter (· ≠ 0)).prod_eq

/-! ### Trajectory and Step-Count Properties -/

@[simp]
theorem isPowVariantHappy_one (e : ℕ) : IsPowVariantHappy e 1 :=
  ⟨Nat.one_pos, 0, rfl⟩

@[simp]
theorem isVariantHappy_one : IsVariantHappy 1 :=
  isPowVariantHappy_one 2

/-- A positive integer `n` belongs to `S_e` whenever `powVariantStep e n` belongs to `S_e`. -/
theorem isPowVariantHappy_of_powVariantStep {e n : ℕ} (hn : 0 < n)
    (h : IsPowVariantHappy e (powVariantStep e n)) : IsPowVariantHappy e n := by
  rcases h with ⟨_, s, hs⟩
  refine ⟨hn, s + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  exact hs

/-- For `0 < n`, `powVariantStep e n` belongs to `S_e` if and only if `n` belongs to `S_e`. -/
theorem isPowVariantHappy_powVariantStep_iff {e n : ℕ} (hn : 0 < n) :
    IsPowVariantHappy e (powVariantStep e n) ↔ IsPowVariantHappy e n := by
  constructor
  · exact isPowVariantHappy_of_powVariantStep hn
  · rintro ⟨_, s, hs⟩
    refine ⟨powVariantStep_pos e n, ?_⟩
    cases s with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hs
      subst hs
      exact ⟨0, powVariantStep_one e⟩
    | succ s =>
      rw [Function.iterate_succ_apply] at hs
      exact ⟨s, hs⟩

/-- For `0 < n`, `variantStep n` is a variant happy number if and only if `n` is. -/
theorem isVariantHappy_variantStep_iff {n : ℕ} (hn : 0 < n) :
    IsVariantHappy (variantStep n) ↔ IsVariantHappy n :=
  isPowVariantHappy_powVariantStep_iff hn

/-- Iterating `powVariantStep e` exactly `stepsToOne e n` times from `n ∈ S_e` reaches `1`. -/
theorem iterate_stepsToOne_eq_one {e n : ℕ} (h : IsPowVariantHappy e n) :
    (powVariantStep e)^[stepsToOne e n] n = 1 := by
  classical
  rcases h with ⟨_, hex⟩
  simp only [stepsToOne_def, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- If `s` iterations of `powVariantStep e` send `n` to `1`, then `stepsToOne e n ≤ s`. -/
theorem stepsToOne_le_of_iterate_eq_one {e n s : ℕ} (hs : (powVariantStep e)^[s] n = 1) :
    stepsToOne e n ≤ s := by
  classical
  have hex : ∃ t : ℕ, (powVariantStep e)^[t] n = 1 := ⟨s, hs⟩
  simp only [stepsToOne_def, hex, ↓reduceDIte]
  exact Nat.find_min' hex hs

/-- No iterate strictly before `stepsToOne e n` equals `1` when `n ∈ S_e`. -/
theorem iterate_ne_one_of_lt_stepsToOne {e n t : ℕ} (h : IsPowVariantHappy e n)
    (ht : t < stepsToOne e n) : (powVariantStep e)^[t] n ≠ 1 := by
  classical
  rcases h with ⟨_, hex⟩
  simp only [stepsToOne_def, hex, ↓reduceDIte] at ht
  exact Nat.find_min hex ht

@[simp]
theorem stepsToOne_one (e : ℕ) : stepsToOne e 1 = 0 :=
  Nat.le_zero.mp (stepsToOne_le_of_iterate_eq_one (s := 0) rfl)

/-- For `n ∈ S_e`, `stepsToOne e n = 0` holds if and only if `n = 1`. -/
theorem stepsToOne_eq_zero_iff {e n : ℕ} (h : IsPowVariantHappy e n) :
    stepsToOne e n = 0 ↔ n = 1 := by
  constructor
  · intro hz
    have h1 := iterate_stepsToOne_eq_one h
    rw [hz] at h1
    exact h1
  · rintro rfl
    exact stepsToOne_one e

/-- Recurrence relation for `stepsToOne` on `n ∈ S_e` with `n ≠ 1`. -/
theorem stepsToOne_powVariantStep {e n : ℕ} (h : IsPowVariantHappy e n) (hn : n ≠ 1) :
    stepsToOne e n = stepsToOne e (powVariantStep e n) + 1 := by
  have hstep : IsPowVariantHappy e (powVariantStep e n) :=
    (isPowVariantHappy_powVariantStep_iff h.1).mpr h
  apply Nat.le_antisymm
  · apply stepsToOne_le_of_iterate_eq_one
    rw [Function.iterate_succ_apply]
    exact iterate_stepsToOne_eq_one hstep
  · have hpos : 0 < stepsToOne e n := by
      rw [Nat.pos_iff_ne_zero]
      intro hz
      exact hn ((stepsToOne_eq_zero_iff h).mp hz)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm]
    apply Nat.succ_le_succ
    apply stepsToOne_le_of_iterate_eq_one
    have h1 := iterate_stepsToOne_eq_one h
    rw [hm, Function.iterate_succ_apply] at h1
    exact h1

/-- Inserting the digit `1` anywhere into the decimal digits of a positive integer preserves
membership in the variant happy-number sequence. -/
theorem isVariantHappy_insert_one {L₁ L₂ : List ℕ}
    (h₁ : ∀ d ∈ L₁, d < 10) (h₂ : ∀ d ∈ L₂, d < 10)
    (hpos : 0 < Nat.ofDigits 10 (L₁ ++ L₂)) :
    IsVariantHappy (Nat.ofDigits 10 (L₁ ++ 1 :: L₂)) ↔
      IsVariantHappy (Nat.ofDigits 10 (L₁ ++ L₂)) := by
  have hpos' : 0 < Nat.ofDigits 10 (L₁ ++ 1 :: L₂) := by
    rw [Nat.ofDigits_append, Nat.ofDigits_cons]
    have : 0 < 1 + 10 * Nat.ofDigits 10 L₂ := by omega
    positivity
  have hstep : variantStep (Nat.ofDigits 10 (L₁ ++ 1 :: L₂)) =
      variantStep (Nat.ofDigits 10 (L₁ ++ L₂)) := by
    rw [variantStep_def, variantStep_def, nonzeroDigitProd_insert_one h₁ h₂]
  rw [← isVariantHappy_variantStep_iff hpos', ← isVariantHappy_variantStep_iff hpos, hstep]

/-- Inserting the digit `0` anywhere into the decimal digits of a positive integer preserves
membership in the variant happy-number sequence. -/
theorem isVariantHappy_insert_zero {L₁ L₂ : List ℕ}
    (h₁ : ∀ d ∈ L₁, d < 10) (h₂ : ∀ d ∈ L₂, d < 10)
    (hpos : 0 < Nat.ofDigits 10 (L₁ ++ L₂)) :
    IsVariantHappy (Nat.ofDigits 10 (L₁ ++ 0 :: L₂)) ↔
      IsVariantHappy (Nat.ofDigits 10 (L₁ ++ L₂)) := by
  have hpos' : 0 < Nat.ofDigits 10 (L₁ ++ 0 :: L₂) := by
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero,
      ofDigits_eq_zero_iff_forall_zero (by omega : 0 < 10)] at h0
    have h0' : Nat.ofDigits 10 (L₁ ++ L₂) = 0 := by
      rw [ofDigits_eq_zero_iff_forall_zero (by omega : 0 < 10)]
      intro d hd
      apply h0 d
      rcases List.mem_append.mp hd with hd | hd
      · exact List.mem_append_left _ hd
      · exact List.mem_append_right _ (List.mem_cons_of_mem 0 hd)
    omega
  have hstep : variantStep (Nat.ofDigits 10 (L₁ ++ 0 :: L₂)) =
      variantStep (Nat.ofDigits 10 (L₁ ++ L₂)) := by
    rw [variantStep_def, variantStep_def, nonzeroDigitProd_insert_zero h₁ h₂]
  rw [← isVariantHappy_variantStep_iff hpos', ← isVariantHappy_variantStep_iff hpos, hstep]

/-- Permuting the decimal digits of a positive integer preserves membership in the variant
happy-number sequence. -/
theorem isVariantHappy_perm_digits {L₁ L₂ : List ℕ} (hperm : L₁.Perm L₂)
    (h₁ : ∀ d ∈ L₁, d < 10) (hpos : 0 < Nat.ofDigits 10 L₁) :
    IsVariantHappy (Nat.ofDigits 10 L₁) ↔ IsVariantHappy (Nat.ofDigits 10 L₂) := by
  have hpos' : 0 < Nat.ofDigits 10 L₂ := by
    by_contra h0
    simp only [Nat.not_lt, Nat.le_zero,
      ofDigits_eq_zero_iff_forall_zero (by omega : 0 < 10)] at h0
    have h0' : Nat.ofDigits 10 L₁ = 0 := by
      rw [ofDigits_eq_zero_iff_forall_zero (by omega : 0 < 10)]
      intro d hd
      exact h0 d (hperm.mem_iff.mp hd)
    omega
  have hstep : variantStep (Nat.ofDigits 10 L₁) = variantStep (Nat.ofDigits 10 L₂) := by
    rw [variantStep_def, variantStep_def, nonzeroDigitProd_perm hperm h₁]
  rw [← isVariantHappy_variantStep_iff hpos, ← isVariantHappy_variantStep_iff hpos', hstep]

/-- Every power of `10` satisfies `variantStep (10 ^ k) = 1`. -/
theorem variantStep_ten_pow (k : ℕ) : variantStep (10 ^ k) = 1 := by
  have hdig : Nat.digits 10 (10 ^ k) = List.replicate k 0 ++ [1] := by
    have h1 : (10 : ℕ) ^ k = 10 ^ k * 1 := by ring
    rw [h1, Nat.digits_base_pow_mul (by omega) Nat.one_pos]
    simp
  rw [variantStep_def, nonzeroDigitProd_def, hdig]
  simp

/-- Every power `10 ^ k` belongs to the variant happy-number sequence. -/
theorem isVariantHappy_ten_pow (k : ℕ) : IsVariantHappy (10 ^ k) :=
  ⟨Nat.pow_pos (by omega), 1, variantStep_ten_pow k⟩

/-- Every positive power `10 ^ k` (`0 < k`) reaches `1` in `1` step under `variantStep`. -/
theorem stepsToOne_ten_pow {k : ℕ} (hk : 0 < k) : stepsToOne 2 (10 ^ k) = 1 := by
  have hne : (10 : ℕ) ^ k ≠ 1 := by
    have : 10 ≤ 10 ^ k := Nat.le_self_pow (Nat.ne_of_gt hk) 10
    omega
  have hvh : IsPowVariantHappy 2 (10 ^ k) := isVariantHappy_ten_pow k
  rw [stepsToOne_powVariantStep hvh hne, powVariantStep_two, variantStep_ten_pow, stepsToOne_one]

/-- The variant happy-number sequence `S₂` is infinite (containing all powers `10 ^ k`). -/
theorem infinite_variantSeqSet_two : (variantSeqSet 2).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 10 ^ k)
  · intro a b hab
    exact Nat.pow_right_injective (by omega : 1 < 10) hab
  · intro k
    exact isVariantHappy_ten_pow k

/-! ### Bounded-Fuel Verification & Introductory Examples -/

/-- Soundness of the bounded-fuel check `reachesOneWithin`: `true` witnesses an iterate reaching
`1` in at most `fuel` steps. -/
theorem exists_iterate_eq_one_of_reachesOneWithin {e fuel n : ℕ}
    (h : reachesOneWithin e fuel n = true) : ∃ s ≤ fuel, (powVariantStep e)^[s] n = 1 := by
  induction fuel generalizing n with
  | zero =>
    simp only [reachesOneWithin, decide_eq_true_eq] at h
    exact ⟨0, Nat.le_refl 0, h⟩
  | succ fuel ih =>
    simp only [reachesOneWithin, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | hrec
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨s, hsle, hs⟩ := ih hrec
      refine ⟨s + 1, Nat.succ_le_succ hsle, ?_⟩
      rw [Function.iterate_succ_apply]
      exact hs

/-- If `0 < n` and `reachesOneWithin e fuel n = true`, then `n ∈ S_e`. -/
theorem isPowVariantHappy_of_reachesOneWithin {e fuel n : ℕ} (hn : 0 < n)
    (h : reachesOneWithin e fuel n = true) : IsPowVariantHappy e n := by
  obtain ⟨s, _, hs⟩ := exists_iterate_eq_one_of_reachesOneWithin h
  exact ⟨hn, s, hs⟩

/-- A trajectory entering a cycle of period `p > 0` at step `m` without reaching `1` strictly
before `m + p` never belongs to `S_e`. -/
theorem not_isPowVariantHappy_of_periodic {e n m p : ℕ} (hp : 0 < p)
    (hper : (powVariantStep e)^[m + p] n = (powVariantStep e)^[m] n)
    (hno : ∀ j < m + p, (powVariantStep e)^[j] n ≠ 1) : ¬ IsPowVariantHappy e n := by
  have hmod : ∀ k : ℕ, (powVariantStep e)^[m + k] n = (powVariantStep e)^[m + k % p] n := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hlt : k < p
      · rw [Nat.mod_eq_of_lt hlt]
      · have hge : p ≤ k := Nat.not_lt.mp hlt
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
        have h1 : m + (p + r) = r + (m + p) := by omega
        have h2 : m + r = r + m := by omega
        rw [h1, Function.iterate_add_apply, hper, ← Function.iterate_add_apply, ← h2]
        rw [Nat.add_mod_left]
        exact ih r (by omega)
  rintro ⟨_, s, hs⟩
  by_cases hsm : s < m + p
  · exact hno s hsm hs
  · have hge : m + p ≤ s := Nat.not_lt.mp hsm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hrew : m + p + k = m + (p + k) := by omega
    rw [hrew, hmod] at hs
    exact hno (m + (p + k) % p) (by have := Nat.mod_lt (p + k) hp; omega) hs

/-- `7` reaches `1` in `5` classical happy-number steps (`7 → 49 → 97 → 130 → 10 → 1`). -/
theorem happyStep_seven_trajectory :
    happyStep 7 = 49 ∧ happyStep 49 = 97 ∧ happyStep 97 = 130 ∧
      happyStep 130 = 10 ∧ happyStep 10 = 1 := by
  decide

/-- `7` is a classical happy number (`A007770`). -/
theorem isHappyNumber_seven : IsHappyNumber 7 :=
  ⟨5, by decide⟩

/-- `375` reaches `1` in `3` variant steps (`375 → 11025 → 100 → 1`). -/
theorem variantStep_375_trajectory :
    variantStep 375 = 11025 ∧ variantStep 11025 = 100 ∧ variantStep 100 = 1 := by
  decide

/-- `375` is a variant happy number (`A351327`). -/
theorem isVariantHappy_375 : IsVariantHappy 375 :=
  ⟨by omega, 3, by decide⟩

/-- Characterization of `stepsToOne e n = s` via hitting `1` at `s` and avoiding `1` before `s`. -/
theorem stepsToOne_eq_of_forall_ne {e n s : ℕ} (hs : (powVariantStep e)^[s] n = 1)
    (hne : ∀ t < s, (powVariantStep e)^[t] n ≠ 1) : stepsToOne e n = s := by
  classical
  have hex : ∃ t : ℕ, (powVariantStep e)^[t] n = 1 := ⟨s, hs⟩
  apply Nat.le_antisymm (stepsToOne_le_of_iterate_eq_one hs)
  by_contra hlt
  simp only [Nat.not_le] at hlt
  have hspec : (powVariantStep e)^[stepsToOne e n] n = 1 := by
    simp only [stepsToOne_def, hex, ↓reduceDIte]
    exact Nat.find_spec hex
  exact hne (stepsToOne e n) hlt hspec

/-- `375` reaches `1` in exactly `3` steps under `variantStep`. -/
theorem stepsToOne_375 : stepsToOne 2 375 = 3 := by
  apply stepsToOne_eq_of_forall_ne (by decide)
  intro t ht
  interval_cases t <;> decide

/-- `4` enters a cycle of length `5` starting at `324`
(`4 → 16 → 36 → 324 → 576 → 44100 → 256 → 3600 → 324`). -/
theorem variantStep_four_trajectory :
    variantStep 4 = 16 ∧ variantStep 16 = 36 ∧ variantStep 36 = 324 ∧
      variantStep 324 = 576 ∧ variantStep 576 = 44100 ∧ variantStep 44100 = 256 ∧
      variantStep 256 = 3600 ∧ variantStep 3600 = 324 := by
  decide

/-- `4` is not a variant happy number. -/
theorem not_isVariantHappy_four : ¬ IsVariantHappy 4 := by
  apply not_isPowVariantHappy_of_periodic (m := 3) (p := 5) (by omega) (by decide)
  intro j hj
  interval_cases j <;> decide

end Papers.arxiv_2203_03381
