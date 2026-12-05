module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Alnour Altoum, Mariam
   Zaarour, "Integer Representations of Classical Weyl Groups", arXiv:2211.00427,
   https://arxiv.org/abs/2211.00427. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00427.EvenSignedPerm
public import Papers.arxiv_2211_00427.NumberSystem

import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Domain Counterexamples for $D_n$-Type Representations

This module formalizes the worked numerical examples in $D_{12}$ and the domain-sharpness
counterexamples on genuine `SignedPerm.typeDSubgroup` carriers for Hasan Arslan, Alnour Altoum,
and Mariam Zaarour, "Integer Representations of Classical Weyl Groups" (`arXiv:2211.00427`).

## Main declarations

- `example25Digits`, `example25_eval`, `example25_divAlgPos`: worked $D_{12}$-type base
  representation `(3 : 15 : 6 : 9 : 8 : 5 : 4 : 5 : 7 : 2 : 3)_{D_{12}} = 151100130419` and
  verification via `divAlgPos`.
- `example32_subexceedant_val1`, `example32_oddDigitCount`, `example32TruePerm`,
  `example32_natToTypeD`, `example32_truePerm_signedVal`, `example32PaperPerm`,
  `example32_paperPerm_signedVal`, `example32_ne_paperPerm`, `example32_paperPerm_typeDToNat`:
  worked $D_{12}$ permutation computation for `x = 151100130419` together with verification of the
  sign discrepancy in the printed example (`151100130419` vs `149335082079`).
- `example34Digits`, `example34_eval`, `example34Perm`, `example34_signedVal`,
  `example34_subexceedant_val1`, `example34_natToTypeD`, `example34_typeDToNat`: bidirectional
  $D_{12}$ example for `455941042762 = (11 : 3 : 8 : 0 : 3 : 9 : 9 : 1 : 0 : 2 : 2)_{D_{12}}`.
- `no_bijection_pos_lt_typeD`, `no_bijection_pos_typeD`, `natToTypeD_zero_finTwo_signedVal`,
  `variableTypeDMap_not_surjective`: domain counterexamples showing that positive integers do not
  biject with `SignedPerm.typeDSubgroup n` (at fixed rank $n$, `0` is required; across
  variable ranks $n \ge 2$, `[2, 1] ∈ D_2` corresponds to `x = 0` and lies outside the image of
  positive integers).

## Source correspondence

Corresponds to the worked examples and bijection statements in Sections 2 and 3 of
`main.tex` (`arXiv:2211.00427`):

- Section 2, Example 2.5: `example25Digits`, `example25_eval`, `example25_divAlgPos`.
- Section 3, Example 3.4: `example32_subexceedant_val1`, `example32_oddDigitCount`,
  `example32TruePerm`, `example32_natToTypeD`, `example32_truePerm_signedVal`,
  `example32PaperPerm`, `example32_paperPerm_signedVal`, `example32_ne_paperPerm`,
  `example32_paperPerm_typeDToNat`.
- Section 3, Example 3.5: `example34Digits`, `example34_eval`, `example34Perm`,
  `example34_signedVal`, `example34_subexceedant_val1`, `example34_natToTypeD`,
  `example34_typeDToNat`.
- Section 3, Theorem 3.3 domain boundaries: `no_bijection_pos_lt_typeD`,
  `no_bijection_pos_typeD`, `natToTypeD_zero_finTwo_signedVal`, `variableTypeDMap_not_surjective`.

## Formalization notes

1. **Section 3, Example 3.4 (`arXiv:2211.00427`)**: For
   `x = 151100130419 = (3 : 15 : 6 : 9 : 8 : 5 : 4 : 5 : 7 : 2 : 3)_{D_{12}}`, the digits
   `(d_1, ..., d_11) = (3, 2, 7, 5, 4, 5, 8, 9, 6, 15, 3)` have `d_2 = 2` (even), `d_3 = 7` (odd),
   `d_9 = 6` (even), and `d_10 = 15` (odd). By the sign rule `s_i = (-1)^{d_{i-1}}` (`2 ≤ i ≤ 12`),
   the true signed permutation is `[-1, -11, 12, -10, -6, 7, -3, 9, -5, 4, -8, -2]`, whereas the
   printed window notation `[-1, -11, -12, 10, -6, 7, -3, 9, -5, -4, 8, -2]` inverts the parities
   at coordinates `3, 4, 10, 11` and corresponds under the inverse map to
   `149335082079 = (3 : 14 : 7 : 9 : 8 : 5 : 4 : 5 : 6 : 3 : 3)_{D_{12}}`.
2. **Section 3, Theorem 3.3 (`arXiv:2211.00427`)**: Stated as a one-to-one correspondence between
   positive integers and even-signed permutations. At fixed rank `n ≥ 1`, `|D_n| = 2^(n-1) n!`
   bijects with `{0, ..., 2^(n-1) n! - 1}` (including `0`) rather than `{1, ..., 2^(n-1) n! - 1}`
   or all positive integers. Across variable ranks `n ≥ 2` using leading-nonzero representations,
   the forward map `x ↦ α_x` is injective into `Σ k, D_{k+2}` but not surjective: the element
   `[2, 1] ∈ D_2` corresponds to `x = 0` (`d_1 = 0`) and has no positive-integer preimage.
-/

@[expose] public section

namespace Papers.arxiv_2211_00427

private lemma mem_typeDSubgroup_of_sign_even {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Fin n → Bool) (hs : Even (Finset.univ.filter fun k ↦ s k = true).card) :
    (⟨σ, s⟩ : SignedPerm n) ∈ SignedPerm.typeDSubgroup n := by
  rw [SignedPerm.mem_typeDSubgroup_iff, SignedPerm.negCount_def]
  exact hs

private lemma natToTypeD_eq_of_eval {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (2 ^ (n - 1) * n.factorial)) (d : TypeDDigits n)
    (heval : evalTypeDDigits d = x.1) :
    natToTypeD hn x = digitsToTypeD hn d := by
  have hfin : finEquivTypeDDigits n hn x = d := by
    rw [finEquivTypeDDigits_apply, ← heval]
    exact divAlgFixed_evalTypeDDigits n d
  exact congrArg (digitsToTypeD hn) hfin

/-! ### 1. Worked Example in $D_{12}$ for `151100130419` (Section 2) -/

section Example25

/-- The $11$-digit $D_{12}$-type digit tuple `(3 : 15 : 6 : 9 : 8 : 5 : 4 : 5 : 7 : 2 : 3)_{D_{12}}`
representing `151100130419` (ordered from `d_1 = 3` to `d_11 = 3`). -/
def example25Digits : TypeDDigits 12 :=
  TypeDDigits.ofNatFun ![3, 2, 7, 5, 4, 5, 8, 9, 6, 15, 3] (by decide)

/-- Evaluation of `example25Digits` equals `151100130419`. -/
theorem example25_eval : evalTypeDDigits example25Digits = 151100130419 := by
  decide

/-- Variable-length division algorithm `divAlgPos` applied to `151100130419` produces rank index
`10` (`n = 12`) and digit tuple `example25Digits`. -/
theorem example25_divAlgPos :
    divAlgPos 151100130419 (by omega) = ⟨10, ⟨example25Digits, by decide⟩⟩ := by
  simpa only [example25_eval] using
    divAlgPos_evalTypeDDigits ⟨10, ⟨example25Digits, by decide⟩⟩

end Example25

/-! ### 2. Worked Example 3.4 in $D_{12}$ and Sign-Assignment Counterexample (Section 3) -/

section Example34

/-- The $1$-based subexceedant function associated to `example25Digits` has values
`[1, 2, 2, 4, 3, 3, 3, 5, 5, 4, 8, 2]`. -/
theorem example32_subexceedant_val1 :
    ∀ k : Fin 12,
      (digitsToSubexceedant (by omega) example25Digits).val1 k =
        (![1, 2, 2, 4, 3, 3, 3, 5, 5, 4, 8, 2] : Fin 12 → ℕ) k := by
  intro k
  fin_cases k <;> decide

/-- The odd-digit count of `example25Digits` is `7`. -/
theorem example32_oddDigitCount : oddDigitCount example25Digits = 7 := by
  decide

/-- The true even-signed permutation in `SignedPerm.typeDSubgroup 12` corresponding to
`example25Digits`, with window notation `[-1, -11, 12, -10, -6, 7, -3, 9, -5, 4, -8, -2]`. -/
def example32TruePerm : SignedPerm.typeDSubgroup 12 :=
  ⟨⟨(digitsToSubexceedant (by omega) example25Digits).toPerm,
    ![true, true, false, true, true, false, true, false, true, false, true, true]⟩, by
    exact mem_typeDSubgroup_of_sign_even _ _ (by decide)⟩

/-- Forward map `natToTypeD` on `151100130419` produces `example32TruePerm`. -/
theorem example32_natToTypeD :
    natToTypeD (by omega) ⟨151100130419, by decide⟩ = example32TruePerm := by
  rw [natToTypeD_eq_of_eval (by omega) ⟨151100130419, by decide⟩ example25Digits example25_eval]
  refine Subtype.ext (SignedPerm.ext rfl (funext fun k ↦ ?_))
  fin_cases k <;> decide

/-- Signed integer window notation of `natToTypeD (by omega) ⟨151100130419, by decide⟩` is
`[-1, -11, 12, -10, -6, 7, -3, 9, -5, 4, -8, -2]`. -/
theorem example32_truePerm_signedVal :
    ∀ k : Fin 12,
      (natToTypeD (by omega) ⟨151100130419, by decide⟩).1.signedVal k =
        (![-1, -11, 12, -10, -6, 7, -3, 9, -5, 4, -8, -2] : Fin 12 → ℤ) k := by
  rw [example32_natToTypeD]
  intro k
  simp only [SignedPerm.signedVal_def, example32TruePerm]
  rw [Subexceedant.toPerm_eq_list_foldl]
  fin_cases k <;> decide

/-- The even-signed permutation in `SignedPerm.typeDSubgroup 12` with printed window notation
`[-1, -11, -12, 10, -6, 7, -3, 9, -5, -4, 8, -2]` (8 negative entries). -/
def example32PaperPerm : SignedPerm.typeDSubgroup 12 :=
  ⟨⟨(digitsToSubexceedant (by omega) example25Digits).toPerm,
    ![true, true, true, false, true, false, true, false, true, true, false, true]⟩, by
    exact mem_typeDSubgroup_of_sign_even _ _ (by decide)⟩

/-- Signed integer window notation of `example32PaperPerm` is
`[-1, -11, -12, 10, -6, 7, -3, 9, -5, -4, 8, -2]`. -/
theorem example32_paperPerm_signedVal :
    ∀ k : Fin 12,
      example32PaperPerm.1.signedVal k =
        (![-1, -11, -12, 10, -6, 7, -3, 9, -5, -4, 8, -2] : Fin 12 → ℤ) k := by
  intro k
  simp only [SignedPerm.signedVal_def, example32PaperPerm]
  rw [Subexceedant.toPerm_eq_list_foldl]
  fin_cases k <;> decide

/-- Counterexample: the image of `151100130419` under `natToTypeD` differs from
`example32PaperPerm`. -/
theorem example32_ne_paperPerm :
    natToTypeD (by omega) ⟨151100130419, by decide⟩ ≠ example32PaperPerm := by
  intro h
  have h2 := congrArg (fun π : SignedPerm.typeDSubgroup 12 ↦ π.1.signedVal 2) h
  rw [example32_truePerm_signedVal 2, example32_paperPerm_signedVal 2] at h2
  exact absurd h2 (by decide)

private def example32PaperDigits : TypeDDigits 12 :=
  TypeDDigits.ofNatFun ![3, 3, 6, 5, 4, 5, 8, 9, 7, 14, 3] (by decide)

private lemma example32PaperDigits_eval :
    evalTypeDDigits example32PaperDigits = 149335082079 := by
  decide

private lemma example32PaperDigits_subexceedant :
    digitsToSubexceedant (by omega) example32PaperDigits =
      digitsToSubexceedant (by omega) example25Digits := by
  funext k
  fin_cases k <;> decide

/-- Inverse evaluation: `example32PaperPerm` corresponds to `149335082079`
(`(3 : 14 : 7 : 9 : 8 : 5 : 4 : 5 : 6 : 3 : 3)_{D_{12}}`). -/
theorem example32_paperPerm_typeDToNat :
    (typeDToNat (by omega) example32PaperPerm).1 = 149335082079 := by
  have hnat : natToTypeD (by omega) ⟨149335082079, by decide⟩ = example32PaperPerm := by
    rw [natToTypeD_eq_of_eval (by omega) ⟨149335082079, by decide⟩
      example32PaperDigits example32PaperDigits_eval]
    refine Subtype.ext (SignedPerm.ext ?_ (funext fun k ↦ ?_))
    · change (digitsToSubexceedant (by omega) example32PaperDigits).toPerm =
        (digitsToSubexceedant (by omega) example25Digits).toPerm
      rw [example32PaperDigits_subexceedant]
    · fin_cases k <;> decide
  have hsymm :
      typeDToNat (by omega) example32PaperPerm = ⟨149335082079, by decide⟩ :=
    (typeDIntEquiv 12 (by omega)).symm_apply_eq.mpr hnat.symm
  exact congrArg Fin.val hsymm

end Example34

/-! ### 3. Worked Bidirectional Example 3.5 in $D_{12}$ for `455941042762` (Section 3) -/

section Example35

/-- The $11$-digit $D_{12}$-type digit tuple
`(11 : 3 : 8 : 0 : 3 : 9 : 9 : 1 : 0 : 2 : 2)_{D_{12}}` representing `455941042762` (ordered from
`d_1 = 2` to `d_11 = 11`). -/
def example34Digits : TypeDDigits 12 :=
  TypeDDigits.ofNatFun ![2, 2, 0, 1, 9, 9, 3, 0, 8, 3, 11] (by decide)

/-- Evaluation of `example34Digits` equals `455941042762`. -/
theorem example34_eval : evalTypeDDigits example34Digits = 455941042762 := by
  decide

/-- The even-signed permutation `π ∈ SignedPerm.typeDSubgroup 12` with window notation
`[4, 3, 8, 12, -9, -7, -10, -11, 1, 5, -2, -6]`. -/
def example34Perm : SignedPerm.typeDSubgroup 12 :=
  ⟨⟨(digitsToSubexceedant (by omega) example34Digits).toPerm,
    ![false, false, false, false, true, true, true, true, false, false, true, true]⟩, by
    exact mem_typeDSubgroup_of_sign_even _ _ (by decide)⟩

/-- Signed integer window notation of `example34Perm` is
`[4, 3, 8, 12, -9, -7, -10, -11, 1, 5, -2, -6]`. -/
theorem example34_signedVal :
    ∀ k : Fin 12,
      example34Perm.1.signedVal k =
        (![4, 3, 8, 12, -9, -7, -10, -11, 1, 5, -2, -6] : Fin 12 → ℤ) k := by
  intro k
  simp only [SignedPerm.signedVal_def, example34Perm]
  rw [Subexceedant.toPerm_eq_list_foldl]
  fin_cases k <;> decide

/-- The $1$-based subexceedant function recovered from `example34Perm.1.perm` is
`[1, 2, 2, 1, 1, 5, 5, 2, 1, 5, 2, 6]`. -/
theorem example34_subexceedant_val1 :
    ∀ k : Fin 12,
      (Subexceedant.ofPerm example34Perm.1.perm).val1 k =
        (![1, 2, 2, 1, 1, 5, 5, 2, 1, 5, 2, 6] : Fin 12 → ℕ) k := by
  rw [show example34Perm.1.perm = (digitsToSubexceedant (by omega) example34Digits).toPerm from rfl,
    Subexceedant.ofPerm_toPerm]
  intro k
  fin_cases k <;> decide

/-- Forward map `natToTypeD` sends `455941042762` to `example34Perm`. -/
theorem example34_natToTypeD :
    natToTypeD (by omega) ⟨455941042762, by decide⟩ = example34Perm := by
  rw [natToTypeD_eq_of_eval (by omega) ⟨455941042762, by decide⟩ example34Digits example34_eval]
  refine Subtype.ext (SignedPerm.ext rfl (funext fun k ↦ ?_))
  fin_cases k <;> decide

/-- Inverse map `typeDToNat` sends `example34Perm` to `455941042762`. -/
theorem example34_typeDToNat :
    (typeDToNat (by omega) example34Perm).1 = 455941042762 := by
  have hsymm :
      typeDToNat (by omega) example34Perm = ⟨455941042762, by decide⟩ :=
    (typeDIntEquiv 12 (by omega)).symm_apply_eq.mpr example34_natToTypeD.symm
  exact congrArg Fin.val hsymm

end Example35

/-! ### 4. Domain Counterexamples on Genuine `SignedPerm.typeDSubgroup` Carriers -/

section DomainCounterexamples

/-- Fixed-rank cardinality obstruction: for every `1 ≤ n`, there is no bijection between the
positive integers `{x : ℕ // 1 ≤ x ∧ x < 2 ^ (n - 1) * n!}` (cardinality `2 ^ (n - 1) * n! - 1`)
and `SignedPerm.typeDSubgroup n` (cardinality `2 ^ (n - 1) * n!`). -/
theorem no_bijection_pos_lt_typeD (n : ℕ) (hn : 1 ≤ n) :
    IsEmpty ({x : ℕ // 1 ≤ x ∧ x < 2 ^ (n - 1) * n.factorial} ≃ SignedPerm.typeDSubgroup n) := by
  refine ⟨fun e ↦ ?_⟩
  let N := 2 ^ (n - 1) * n.factorial
  have hN : 1 ≤ N := Nat.mul_pos (by positivity) (Nat.factorial_pos n)
  let eFin : Fin (N - 1) ≃ {x : ℕ // 1 ≤ x ∧ x < N} :=
    { toFun := fun i ↦ ⟨i.1 + 1, by omega, by omega⟩
      invFun := fun x ↦ ⟨x.1 - 1, by omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      right_inv := fun x ↦ Subtype.ext (by dsimp only; omega) }
  have hcard := Fintype.card_congr (eFin.trans e)
  rw [Fintype.card_fin, card_typeDSubgroup_eq n hn] at hcard
  omega

/-- Infinite-vs-finite obstruction: for every `n : ℕ`, there is no bijection between all positive
integers `{x : ℕ // 1 ≤ x}` and `SignedPerm.typeDSubgroup n`. -/
theorem no_bijection_pos_typeD (n : ℕ) :
    IsEmpty ({x : ℕ // 1 ≤ x} ≃ SignedPerm.typeDSubgroup n) := by
  refine ⟨fun e ↦ ?_⟩
  let M := Fintype.card (SignedPerm.typeDSubgroup n)
  let f : Fin (M + 1) → {x : ℕ // 1 ≤ x} := fun i ↦ ⟨i.1 + 1, by omega⟩
  have hf : Function.Injective f := fun i j h ↦
    Fin.ext (by simpa [f] using congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp hf)
  rw [Fintype.card_fin] at hcard
  omega

private lemma digitsToTypeD_divAlgFixed_zero_eq :
    digitsToTypeD (by omega) (divAlgFixed 2 0) =
      (⟨⟨Equiv.swap 0 1, fun _ ↦ false⟩, by decide⟩ : SignedPerm.typeDSubgroup 2) := by
  refine Subtype.ext (SignedPerm.ext (Equiv.Perm.ext fun i ↦ ?_) (funext fun i ↦ ?_))
  · change (digitsToSubexceedant (by omega) (divAlgFixed 2 0)).toPerm i = Equiv.swap 0 1 i
    rw [Subexceedant.toPerm_eq_list_foldl]
    fin_cases i <;> decide
  · change digitsSign (by omega) (divAlgFixed 2 0) i = false
    fin_cases i <;> decide

/-- At rank `n = 2`, the element `0` maps under `natToTypeD` to the even-signed permutation
`[2, 1] ∈ SignedPerm.typeDSubgroup 2`. -/
theorem natToTypeD_zero_finTwo_signedVal :
    ∀ k : Fin 2,
      (natToTypeD (by omega)
        (⟨0, by decide⟩ : Fin (2 ^ (2 - 1) * Nat.factorial 2))).1.signedVal k =
        (![2, 1] : Fin 2 → ℤ) k := by
  have h :
      natToTypeD (by omega) (⟨0, by decide⟩ : Fin (2 ^ (2 - 1) * Nat.factorial 2)) =
        ⟨⟨Equiv.swap 0 1, fun _ ↦ false⟩, by decide⟩ :=
    digitsToTypeD_divAlgFixed_zero_eq
  rw [h]
  intro k
  fin_cases k <;> decide

private lemma not_digitsToTypeD_eq_of_leading_zero :
    ∀ {k₁ k₂ : ℕ} (d₁ : LeadingNonzeroTypeDDigits k₁) (d₂ : TypeDDigits (k₂ + 2)),
      (d₂ ⟨k₂, Nat.lt_succ_self k₂⟩).val = 0 →
      (⟨k₁, digitsToTypeD (by omega) d₁.1⟩ : Σ m : ℕ, SignedPerm.typeDSubgroup (m + 2)) ≠
        ⟨k₂, digitsToTypeD (by omega) d₂⟩
  | k₁, _, d₁, d₂, hz, h => by
    obtain ⟨rfl, hπ⟩ := Sigma.mk.inj_iff.mp h
    have hd : d₁.1 = d₂ := (digitsEquivTypeD (k₁ + 2) (by omega)).injective (eq_of_heq hπ)
    exact d₁.2 (by rw [hd, hz])

/-- Non-surjectivity of `variableTypeDMap`: the even-signed permutation
`[2, 1] = ⟨Equiv.swap 0 1, fun _ ↦ false⟩ ∈ SignedPerm.typeDSubgroup 2` corresponds to `x = 0` and
has no positive-integer preimage under `variableTypeDMap`. -/
theorem variableTypeDMap_not_surjective : ¬ Function.Surjective variableTypeDMap := by
  intro hsurj
  obtain ⟨x, hx⟩ :=
    hsurj ⟨0, ⟨⟨Equiv.swap 0 1, fun _ ↦ false⟩, by decide⟩⟩
  have hz : (divAlgFixed 2 0 ⟨0, Nat.lt_succ_self 0⟩).val = 0 := by decide
  have hx' :
      (⟨(posNatEquivLeadingNonzeroTypeDDigits x).1,
        digitsToTypeD (by omega) (posNatEquivLeadingNonzeroTypeDDigits x).2.1⟩ :
          Σ m : ℕ, SignedPerm.typeDSubgroup (m + 2)) =
        ⟨0, digitsToTypeD (by omega) (divAlgFixed 2 0)⟩ :=
    hx.trans (congrArg (Sigma.mk 0) digitsToTypeD_divAlgFixed_zero_eq.symm)
  exact not_digitsToTypeD_eq_of_leading_zero
    (posNatEquivLeadingNonzeroTypeDDigits x).2 (divAlgFixed 2 0) hz hx'

end DomainCounterexamples

end Papers.arxiv_2211_00427
