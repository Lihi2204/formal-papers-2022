module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Intertwining of
   Complementary Thue-Morse Factors", arXiv:2203.02917 (v1), https://arxiv.org/abs/2203.02917.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02917.Defs

/-!
# First-Order Walnut Formulas and Logical Pattern Characterizations

Complete formalization of the seventeen first-order logic predicates defined in Section 2 of
Jeffrey Shallit, *Intertwining of Complementary Thue-Morse Factors* (`arXiv:2203.02917v1`) and
their exact equivalences with the infinite intertwining sequences `(AB)^ω`, `(BA)^ω`, and
`(ABBA)^ω` (together with soundness of `(BAAB)^ω` for `baabpat`).

## Main declarations

- `Papers.«arxiv-2203.02917».feq`, `Papers.«arxiv-2203.02917».feqc`,
  `Papers.«arxiv-2203.02917».either`, `Papers.«arxiv-2203.02917».consec`,
  `Papers.«arxiv-2203.02917».ab`, `Papers.«arxiv-2203.02917».first`,
  `Papers.«arxiv-2203.02917».afirst`, `Papers.«arxiv-2203.02917».abpat`,
  `Papers.«arxiv-2203.02917».bapat`: first-order predicates for `(AB)^ω` and `(BA)^ω`.
- `Papers.«arxiv-2203.02917».firstc`, `Papers.«arxiv-2203.02917».abfirst`,
  `Papers.«arxiv-2203.02917».abb`, `Papers.«arxiv-2203.02917».bba`,
  `Papers.«arxiv-2203.02917».baa`, `Papers.«arxiv-2203.02917».aab`,
  `Papers.«arxiv-2203.02917».abbapat`, `Papers.«arxiv-2203.02917».baabpat`: first-order predicates
  for `(ABBA)^ω` and `(BAAB)^ω`.
- `Papers.«arxiv-2203.02917».abpat_iff_intertwiningSeq_eq_patAB`,
  `Papers.«arxiv-2203.02917».bapat_iff_intertwiningSeq_eq_patBA`,
  `Papers.«arxiv-2203.02917».abbapat_iff_intertwiningSeq_eq_patABBA`,
  `Papers.«arxiv-2203.02917».baabpat_of_intertwiningSeq_eq_patBAAB`: logical characterizations by
  induction on consecutive occurrences.

## Source correspondence

- `int-arxiv.tex`, lines 189–277 (`(AB)^ω` and `(BA)^ω` formulas):
  `feq`, `feqc`, `either`, `consec`, `ab`, `first`, `afirst`, `abpat`, `bapat`,
  `abpat_iff_intertwiningSeq_eq_patAB`, `bapat_iff_intertwiningSeq_eq_patBA`.
- `int-arxiv.tex`, lines 279–310 (`(ABBA)^ω` and `(BAAB)^ω`
  formulas and consecutive-triple induction): `firstc`, `abfirst`, `abb`, `bba`, `baa`, `aab`,
  `abbapat`, `baabpat`, `abbapat_iff_intertwiningSeq_eq_patABBA`,
  `baabpat_of_intertwiningSeq_eq_patBAAB`.
-/

public section

namespace Papers.arxiv_2203_02917

open InfiniteWord TauCeti

/-! ### 1. First-Order Logic Predicates over `(ℕ, +, thueMorse)` -/

/-- First-order predicate `feq(i, j, n)`: `t[i..i+n-1] = t[j..j+n-1]`. -/
def feq (i j n : ℕ) : Prop :=
  ∀ k < n, thueMorse (i + k) = thueMorse (j + k)

theorem feq_def (i j n : ℕ) :
    feq i j n = ∀ k < n, thueMorse (i + k) = thueMorse (j + k) := by rfl

/-- First-order predicate `feqc(i, j, n)`: `t[i..i+n-1]` is the bitwise complement of
`t[j..j+n-1]`. -/
def feqc (i j n : ℕ) : Prop :=
  ∀ k < n, thueMorse (i + k) ≠ thueMorse (j + k)

theorem feqc_def (i j n : ℕ) :
    feqc i j n = ∀ k < n, thueMorse (i + k) ≠ thueMorse (j + k) := by rfl

/-- First-order predicate `either(i, j, n)`: `t[j..j+n-1]` equals `t[i..i+n-1]` or its
complement. -/
def either (i j n : ℕ) : Prop :=
  feq i j n ∨ feqc i j n

theorem either_def (i j n : ℕ) : either i j n = (feq i j n ∨ feqc i j n) := by rfl

/-- First-order predicate `consec(i, j, k, n)`: `j < k` are consecutive starting positions of
`t[i..i+n-1]` or its complement. -/
def consec (i j k n : ℕ) : Prop :=
  j < k ∧ either i j n ∧ either i k n ∧ ∀ l, j < l ∧ l < k → ¬ either i l n

theorem consec_def (i j k n : ℕ) :
    consec i j k n =
      (j < k ∧ either i j n ∧ either i k n ∧ ∀ l, j < l ∧ l < k → ¬ either i l n) := by rfl

/-- First-order predicate `ab(i, j, k, n)`: `t[j..j+n-1] = x` and `t[k..k+n-1] = x.bitCompl` for
`x = t[i..i+n-1]`. -/
def ab (i j k n : ℕ) : Prop :=
  feq i j n ∧ feqc i k n

theorem ab_def (i j k n : ℕ) : ab i j k n = (feq i j n ∧ feqc i k n) := by rfl

/-- First-order predicate `first(i, j, n)`: `j` is the first occurrence position of
`t[i..i+n-1]`. -/
def first (i j n : ℕ) : Prop :=
  feq i j n ∧ ∀ k < j, ¬ feq i k n

theorem first_def (i j n : ℕ) :
    first i j n = (feq i j n ∧ ∀ k < j, ¬ feq i k n) := by rfl

/-- First-order predicate `afirst(i, n)`: the first occurrence of `t[i..i+n-1]` precedes every
occurrence of its complement. -/
def afirst (i n : ℕ) : Prop :=
  ∀ j k, first i j n ∧ feqc i k n → j < k

theorem afirst_def (i n : ℕ) :
    afirst i n = ∀ j k, first i j n ∧ feqc i k n → j < k := by rfl

/-- First-order predicate `abpat(i, n)` characterizing `I(t[i..i+n-1]) = (AB)^ω`. -/
def abpat (i n : ℕ) : Prop :=
  0 < n ∧ afirst i n ∧ ∀ j k, consec i j k n → ab i j k n ∨ ab i k j n

theorem abpat_def (i n : ℕ) :
    abpat i n = (0 < n ∧ afirst i n ∧ ∀ j k, consec i j k n → ab i j k n ∨ ab i k j n) := by rfl

/-- First-order predicate `bapat(i, n)` characterizing `I(t[i..i+n-1]) = (BA)^ω`. -/
def bapat (i n : ℕ) : Prop :=
  0 < n ∧ ¬ afirst i n ∧ ∀ j k, consec i j k n → ab i j k n ∨ ab i k j n

theorem bapat_def (i n : ℕ) :
    bapat i n =
      (0 < n ∧ ¬ afirst i n ∧ ∀ j k, consec i j k n → ab i j k n ∨ ab i k j n) := by rfl

/-- First-order predicate `firstc(i, j, n)`: `j` is the first occurrence position of the complement
of `t[i..i+n-1]`. -/
def firstc (i j n : ℕ) : Prop :=
  feqc i j n ∧ ∀ k < j, ¬ feqc i k n

theorem firstc_def (i j n : ℕ) :
    firstc i j n = (feqc i j n ∧ ∀ k < j, ¬ feqc i k n) := by rfl

/-- First-order predicate `abfirst(i, n)`: the first two occurrences of `t[i..i+n-1]` or its
complement form the pattern `AB`. -/
def abfirst (i n : ℕ) : Prop :=
  ∀ j k, first i j n ∧ firstc i k n → j < k ∧ ∀ l, j < l ∧ l < k → ¬ either i l n

theorem abfirst_def (i n : ℕ) :
    abfirst i n =
      ∀ j k, first i j n ∧ firstc i k n → j < k ∧ ∀ l, j < l ∧ l < k → ¬ either i l n := by rfl

/-- First-order predicate `abb(i, j, k, l, n)`: positions `j, k, l` carry `x, x.bitCompl,
x.bitCompl`. -/
def abb (i j k l n : ℕ) : Prop :=
  feq i j n ∧ feqc i k n ∧ feqc i l n

theorem abb_def (i j k l n : ℕ) :
    abb i j k l n = (feq i j n ∧ feqc i k n ∧ feqc i l n) := by rfl

/-- First-order predicate `bba(i, j, k, l, n)`: positions `j, k, l` carry `x.bitCompl, x.bitCompl,
x`. -/
def bba (i j k l n : ℕ) : Prop :=
  feqc i j n ∧ feqc i k n ∧ feq i l n

theorem bba_def (i j k l n : ℕ) :
    bba i j k l n = (feqc i j n ∧ feqc i k n ∧ feq i l n) := by rfl

/-- First-order predicate `baa(i, j, k, l, n)`: positions `j, k, l` carry `x.bitCompl, x, x`. -/
def baa (i j k l n : ℕ) : Prop :=
  feqc i j n ∧ feq i k n ∧ feq i l n

theorem baa_def (i j k l n : ℕ) :
    baa i j k l n = (feqc i j n ∧ feq i k n ∧ feq i l n) := by rfl

/-- First-order predicate `aab(i, j, k, l, n)`: positions `j, k, l` carry `x, x, x.bitCompl`. -/
def aab (i j k l n : ℕ) : Prop :=
  feq i j n ∧ feq i k n ∧ feqc i l n

theorem aab_def (i j k l n : ℕ) :
    aab i j k l n = (feq i j n ∧ feq i k n ∧ feqc i l n) := by rfl

/-- First-order predicate `abbapat(i, n)` characterizing `I(t[i..i+n-1]) = (ABBA)^ω`. -/
def abbapat (i n : ℕ) : Prop :=
  0 < n ∧ abfirst i n ∧
    ∀ j k l, consec i j k n ∧ consec j k l n →
      abb i j k l n ∨ bba i j k l n ∨ baa i j k l n ∨ aab i j k l n

theorem abbapat_def (i n : ℕ) :
    abbapat i n =
      (0 < n ∧ abfirst i n ∧
        ∀ j k l, consec i j k n ∧ consec j k l n →
          abb i j k l n ∨ bba i j k l n ∨ baa i j k l n ∨ aab i j k l n) := by rfl

/-- First-order predicate `baabpat(i, n)` from Section 2 for `(BAAB)^ω`. -/
def baabpat (i n : ℕ) : Prop :=
  0 < n ∧ ¬ abfirst i n ∧
    ∀ j k l, consec i j k n ∧ consec j k l n →
      baa i j k l n ∨ aab i j k l n ∨ abb i j k l n ∨ bba i j k l n

theorem baabpat_def (i n : ℕ) :
    baabpat i n =
      (0 < n ∧ ¬ abfirst i n ∧
        ∀ j k l, consec i j k n ∧ consec j k l n →
          baa i j k l n ∨ aab i j k l n ∨ abb i j k l n ∨ bba i j k l n) := by rfl

/-! ### 2. Slice Bridges and Inductive Pattern Characterizations -/

theorem feq_iff_infSlice_eq (i j n : ℕ) :
    feq i j n ↔ InfiniteWord.infSlice thueMorse j n = InfiniteWord.infSlice thueMorse i n := by
  rw [feq_def]
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
    rw [length_infSlice] at hk₁
    rw [getElem_infSlice, getElem_infSlice, h k hk₁]
  · intro h k hk
    have h1 := congrArg (fun l ↦ l[k]?) h
    rw [List.getElem?_eq_getElem (by simpa using hk),
      List.getElem?_eq_getElem (by simpa using hk),
      getElem_infSlice, getElem_infSlice] at h1
    exact (Option.some.inj h1).symm

theorem feqc_iff_infSlice_eq_bitCompl (i j n : ℕ) :
    feqc i j n ↔
      InfiniteWord.infSlice thueMorse j n = (InfiniteWord.infSlice thueMorse i n).bitCompl := by
  rw [feqc_def, infSlice_bitCompl]
  constructor
  · intro h
    refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
    rw [length_infSlice] at hk₁
    rw [getElem_infSlice, getElem_infSlice]
    have hne := h k hk₁
    cases h1 : thueMorse (i + k) <;> cases h2 : thueMorse (j + k) <;> simp_all
  · intro h k hk
    have h1 := congrArg (fun l ↦ l[k]?) h
    rw [List.getElem?_eq_getElem (by simpa using hk),
      List.getElem?_eq_getElem (by simpa using hk),
      getElem_infSlice, getElem_infSlice] at h1
    have heq := Option.some.inj h1
    cases h2 : thueMorse (i + k) <;> cases h3 : thueMorse (j + k) <;> simp_all

theorem either_iff_isOccOrCompl (i j n : ℕ) :
    either i j n ↔ isOccOrCompl (InfiniteWord.infSlice thueMorse i n) j := by
  rw [either_def, feq_iff_infSlice_eq, feqc_iff_infSlice_eq_bitCompl, isOccOrCompl_iff,
    length_infSlice]

theorem either_congr_left {i j l n : ℕ} (hij : either i j n) :
    either j l n ↔ either i l n := by
  rw [either_iff_isOccOrCompl, either_iff_isOccOrCompl]
  have hij' := (either_iff_isOccOrCompl i j n).1 hij
  rw [isOccOrCompl_iff, length_infSlice] at hij'
  rcases hij' with h | h
  · rw [h]
  · rw [h, isOccOrCompl_bitCompl]

theorem consec_iff_exists_occPos (i j k n : ℕ) :
    consec i j k n ↔
      ∃ m : ℕ, occPos (InfiniteWord.infSlice thueMorse i n) m = j ∧
        occPos (InfiniteWord.infSlice thueMorse i n) (m + 1) = k := by
  have hx : InfiniteWord.infSlice thueMorse i n ∈ oneSidedWordFactors thueMorse :=
    ⟨i, by simp⟩
  simp only [consec_def, either_iff_isOccOrCompl, and_imp]
  exact consec_occPos_iff hx

private lemma exists_first_of_pos (i n : ℕ) : ∃ j : ℕ, first i j n := by
  have hex : ∃ j, feq i j n := ⟨i, by rw [feq_def]; intro _ _; rfl⟩
  classical
  exact ⟨Nat.find hex, by rw [first_def]; exact ⟨Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩⟩

private lemma exists_firstc_of_pos (i n : ℕ) : ∃ k : ℕ, firstc i k n := by
  have hex : ∃ k, feqc i k n :=
    ⟨2 ^ (i + n) + i, (feqc_iff_infSlice_eq_bitCompl i _ n).2
      (infSlice_thueMorse_two_pow_add (Nat.lt_two_pow_self (n := i + n)).le)⟩
  classical
  exact ⟨Nat.find hex,
    by rw [firstc_def]; exact ⟨Nat.find_spec hex, fun l hl ↦ Nat.find_min hex hl⟩⟩

private lemma first_unique {i j₁ j₂ n : ℕ} (h₁ : first i j₁ n) (h₂ : first i j₂ n) :
    j₁ = j₂ := by
  rw [first_def] at h₁ h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact h₂.2 j₁ h h₁.1
  · exact h₁.2 j₂ h h₂.1

private lemma firstc_unique {i k₁ k₂ n : ℕ} (h₁ : firstc i k₁ n) (h₂ : firstc i k₂ n) :
    k₁ = k₂ := by
  rw [firstc_def] at h₁ h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact h₂.2 k₁ h h₁.1
  · exact h₁.2 k₂ h h₂.1

theorem afirst_iff_intertwiningSeq_zero_eq_A {i n : ℕ} (hn : 0 < n) :
    afirst i n ↔ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) 0 = .A := by
  let x := InfiniteWord.infSlice thueMorse i n
  change afirst i n ↔ intertwiningSeq x 0 = .A
  have hx : x ∈ oneSidedWordFactors thueMorse := ⟨i, by simp [x]⟩
  have hne : x ≠ [] := List.length_pos_iff.1 (by simpa [x] using hn)
  obtain ⟨j₀, hj₀⟩ := exists_first_of_pos i n
  obtain ⟨k₀, hk₀⟩ := exists_firstc_of_pos i n
  have hj₀' := hj₀; rw [first_def] at hj₀'
  have hk₀' := hk₀; rw [firstc_def] at hk₀'
  have hj₀_ne_k₀ : j₀ ≠ k₀ := by
    intro heq
    have hA : InfiniteWord.infSlice thueMorse j₀ x.length = x := by
      simpa [x] using (feq_iff_infSlice_eq i j₀ n).1 hj₀'.1
    have hB : InfiniteWord.infSlice thueMorse j₀ x.length = x.bitCompl := by
      rw [heq]; simpa [x] using (feqc_iff_infSlice_eq_bitCompl i k₀ n).1 hk₀'.1
    exact infSlice_ne_bitCompl hne hA hB
  constructor
  · intro haf
    rw [afirst_def] at haf
    have hjk : j₀ < k₀ := haf j₀ k₀ ⟨hj₀, hk₀'.1⟩
    have h0 : occPos x 0 = j₀ := by
      rw [occPos_zero_eq_iff hx]
      simp only [isOccOrCompl_iff]
      refine ⟨Or.inl (by simpa [x] using (feq_iff_infSlice_eq i j₀ n).1 hj₀'.1),
        fun l hl hlc ↦ ?_⟩
      rcases hlc with hlA | hlB
      · exact hj₀'.2 l hl ((feq_iff_infSlice_eq i l n).2 (by simpa [x] using hlA))
      · exact hk₀'.2 l (hl.trans hjk)
          ((feqc_iff_infSlice_eq_bitCompl i l n).2 (by simpa [x] using hlB))
    rw [intertwiningSeq_eq_A_iff, h0]
    simpa [x] using (feq_iff_infSlice_eq i j₀ n).1 hj₀'.1
  · intro hA0
    rw [afirst_def]
    rintro j k ⟨hj, hk⟩
    have hjj₀ : j = j₀ := first_unique hj hj₀
    rw [hjj₀]
    have hk₀_le : k₀ ≤ k := by
      by_contra hlt; push Not at hlt; exact hk₀'.2 k hlt hk
    suffices j₀ < k₀ by omega
    by_contra hge; push Not at hge
    have hk₀_lt : k₀ < j₀ := lt_of_le_of_ne hge hj₀_ne_k₀.symm
    have h0 : occPos x 0 = k₀ := by
      rw [occPos_zero_eq_iff hx]
      simp only [isOccOrCompl_iff]
      refine ⟨Or.inr (by simpa [x] using (feqc_iff_infSlice_eq_bitCompl i k₀ n).1 hk₀'.1),
        fun l hl hlc ↦ ?_⟩
      rcases hlc with hlA | hlB
      · exact hj₀'.2 l (hl.trans hk₀_lt)
          ((feq_iff_infSlice_eq i l n).2 (by simpa [x] using hlA))
      · exact hk₀'.2 l hl ((feqc_iff_infSlice_eq_bitCompl i l n).2 (by simpa [x] using hlB))
    have hB : InfiniteWord.infSlice thueMorse (occPos x 0) x.length = x.bitCompl := by
      rw [h0]; simpa [x] using (feqc_iff_infSlice_eq_bitCompl i k₀ n).1 hk₀'.1
    exact infSlice_ne_bitCompl hne ((intertwiningSeq_eq_A_iff x 0).1 hA0) hB

theorem abfirst_iff_first_two_AB {i n : ℕ} (hn : 0 < n) :
    abfirst i n ↔
      intertwiningSeq (InfiniteWord.infSlice thueMorse i n) 0 = .A ∧
        intertwiningSeq (InfiniteWord.infSlice thueMorse i n) 1 = .B := by
  let x := InfiniteWord.infSlice thueMorse i n
  change abfirst i n ↔ intertwiningSeq x 0 = .A ∧ intertwiningSeq x 1 = .B
  have hx : x ∈ oneSidedWordFactors thueMorse := ⟨i, by simp [x]⟩
  have hne : x ≠ [] := List.length_pos_iff.1 (by simpa [x] using hn)
  obtain ⟨j₀, hj₀⟩ := exists_first_of_pos i n
  obtain ⟨k₀, hk₀⟩ := exists_firstc_of_pos i n
  have hj₀' := hj₀; rw [first_def] at hj₀'
  have hk₀' := hk₀; rw [firstc_def] at hk₀'
  constructor
  · intro habf
    rw [abfirst_def] at habf
    obtain ⟨hjk, hmid⟩ := habf j₀ k₀ ⟨hj₀, hk₀⟩
    have h0 : occPos x 0 = j₀ := by
      rw [occPos_zero_eq_iff hx]
      simp only [isOccOrCompl_iff]
      refine ⟨Or.inl (by simpa [x] using (feq_iff_infSlice_eq i j₀ n).1 hj₀'.1),
        fun l hl hlc ↦ ?_⟩
      rcases hlc with hlA | hlB
      · exact hj₀'.2 l hl ((feq_iff_infSlice_eq i l n).2 (by simpa [x] using hlA))
      · exact hk₀'.2 l (hl.trans hjk)
          ((feqc_iff_infSlice_eq_bitCompl i l n).2 (by simpa [x] using hlB))
    have hcon : consec i j₀ k₀ n := by
      rw [consec_def, either_def, either_def]
      exact ⟨hjk, Or.inl hj₀'.1, Or.inr hk₀'.1, hmid⟩
    obtain ⟨m, hm0, hm1⟩ := (consec_iff_exists_occPos i j₀ k₀ n).1 hcon
    have hm : m = 0 := (occPos_strictMono hx).injective (hm0.trans h0.symm)
    have h1 : occPos x 1 = k₀ := by simpa [hm] using hm1
    refine ⟨(intertwiningSeq_eq_A_iff x 0).2 ?_, (intertwiningSeq_eq_B_iff hx hne 1).2 ?_⟩
    · rw [h0]; simpa [x] using (feq_iff_infSlice_eq i j₀ n).1 hj₀'.1
    · rw [h1]; simpa [x] using (feqc_iff_infSlice_eq_bitCompl i k₀ n).1 hk₀'.1
  · rintro ⟨hA0, hB1⟩
    rw [abfirst_def]
    rintro j k ⟨hj, hk⟩
    have hjj₀ : j = j₀ := first_unique hj hj₀
    have hkk₀ : k = k₀ := firstc_unique hk hk₀
    rw [hjj₀, hkk₀]
    have h0_eq : j₀ = occPos x 0 := by
      apply first_unique hj₀
      rw [first_def]
      refine ⟨(feq_iff_infSlice_eq i (occPos x 0) n).2
        (by simpa [x] using (intertwiningSeq_eq_A_iff x 0).1 hA0), fun l hl hlA ↦ ?_⟩
      have hmem : isOccOrCompl x l :=
        isOccOrCompl_iff.2 (Or.inl (by simpa [x] using (feq_iff_infSlice_eq i l n).1 hlA))
      exact ((occPos_zero_eq_iff hx).1 rfl).2 l hl hmem
    have h1_eq : k₀ = occPos x 1 := by
      apply firstc_unique hk₀
      rw [firstc_def]
      refine ⟨(feqc_iff_infSlice_eq_bitCompl i (occPos x 1) n).2
        (by simpa [x] using (intertwiningSeq_eq_B_iff hx hne 1).1 hB1), fun l hl hlB ↦ ?_⟩
      have hmem : isOccOrCompl x l :=
        isOccOrCompl_iff.2 (Or.inr
          (by simpa [x] using (feqc_iff_infSlice_eq_bitCompl i l n).1 hlB))
      obtain ⟨m, rfl⟩ := exists_occPos_eq hmem
      have hm_lt : m < 1 := (occPos_strictMono hx).lt_iff_lt.1 hl
      have hm0 : m = 0 := by omega
      subst hm0
      exact infSlice_ne_bitCompl hne ((intertwiningSeq_eq_A_iff x 0).1 hA0)
        (by simpa [x] using (feqc_iff_infSlice_eq_bitCompl i (occPos x 0) n).1 hlB)
    rw [h0_eq, h1_eq]
    have hcon := (consec_iff_exists_occPos i (occPos x 0) (occPos x 1) n).2 ⟨0, rfl, rfl⟩
    rw [consec_def] at hcon
    exact ⟨hcon.1, hcon.2.2.2⟩

/-- Exact logical equivalence between the first-order formula `abpat(i, n)` and
`I(t[i..i+n-1]) = (AB)^ω`. -/
theorem abpat_iff_intertwiningSeq_eq_patAB (i n : ℕ) :
    abpat i n ↔ 0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = patAB := by
  by_cases hn : 0 < n
  · let x := InfiniteWord.infSlice thueMorse i n
    have hx : x ∈ oneSidedWordFactors thueMorse := ⟨i, by simp [x]⟩
    have hne : x ≠ [] := List.length_pos_iff.1 (by simpa [x] using hn)
    rw [abpat_def, afirst_iff_intertwiningSeq_zero_eq_A hn]
    change (0 < n ∧ intertwiningSeq x 0 = .A ∧
      ∀ j k, consec i j k n → ab i j k n ∨ ab i k j n) ↔ 0 < n ∧ intertwiningSeq x = patAB
    constructor
    · rintro ⟨_, h0, halt⟩
      refine ⟨hn, funext fun m ↦ ?_⟩
      induction m with
      | zero => exact h0.trans (by simp [patAB_apply])
      | succ m ih =>
        have hcon : consec i (occPos x m) (occPos x (m + 1)) n :=
          (consec_iff_exists_occPos i _ _ n).2 ⟨m, rfl, rfl⟩
        have hab := halt _ _ hcon
        rw [ab_def, ab_def] at hab
        rcases hab with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hmA : intertwiningSeq x m = .A :=
            (intertwiningSeq_eq_A_iff x m).2 (by simpa [x] using (feq_iff_infSlice_eq _ _ n).1 hA)
          have hm1B : intertwiningSeq x (m + 1) = .B :=
            (intertwiningSeq_eq_B_iff hx hne (m + 1)).2
              (by simpa [x] using (feqc_iff_infSlice_eq_bitCompl _ _ n).1 hB)
          rw [hmA] at ih
          have hev : m % 2 = 0 := by
            by_contra hodd; simp [patAB_apply, hodd] at ih
          have hodd1 : (m + 1) % 2 ≠ 0 := by omega
          simp [hm1B, patAB_apply, hodd1]
        · have hmB : intertwiningSeq x m = .B :=
            (intertwiningSeq_eq_B_iff hx hne m).2
              (by simpa [x] using (feqc_iff_infSlice_eq_bitCompl _ _ n).1 hB)
          have hm1A : intertwiningSeq x (m + 1) = .A :=
            (intertwiningSeq_eq_A_iff x (m + 1)).2
              (by simpa [x] using (feq_iff_infSlice_eq _ _ n).1 hA)
          rw [hmB] at ih
          have hodd : m % 2 ≠ 0 := by
            intro hev; simp [patAB_apply, hev] at ih
          have hev1 : (m + 1) % 2 = 0 := by omega
          simp [hm1A, patAB_apply, hev1]
    · rintro ⟨_, hseq⟩
      refine ⟨hn, (congrFun hseq 0).trans (by simp [patAB_apply]), fun j k hcon ↦ ?_⟩
      rw [ab_def, ab_def]
      obtain ⟨m, rfl, rfl⟩ := (consec_iff_exists_occPos i j k n).1 hcon
      have hm := congrFun hseq m
      have hm1 := congrFun hseq (m + 1)
      by_cases hev : m % 2 = 0
      · have hodd1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [patAB_apply, hev, ↓reduceIte] at hm
        simp only [patAB_apply, hodd1, ↓reduceIte] at hm1
        exact Or.inl ⟨(feq_iff_infSlice_eq i _ n).2
            (by simpa [x] using (intertwiningSeq_eq_A_iff x m).1 hm),
          (feqc_iff_infSlice_eq_bitCompl i _ n).2
            (by simpa [x] using (intertwiningSeq_eq_B_iff hx hne (m + 1)).1 hm1)⟩
      · have hev1 : (m + 1) % 2 = 0 := by omega
        simp only [patAB_apply, hev, ↓reduceIte] at hm
        simp only [patAB_apply, hev1, ↓reduceIte] at hm1
        exact Or.inr ⟨(feq_iff_infSlice_eq i _ n).2
            (by simpa [x] using (intertwiningSeq_eq_A_iff x (m + 1)).1 hm1),
          (feqc_iff_infSlice_eq_bitCompl i _ n).2
            (by simpa [x] using (intertwiningSeq_eq_B_iff hx hne m).1 hm)⟩
  · simp [abpat_def, hn]

/-- Exact logical equivalence between the first-order formula `bapat(i, n)` and
`I(t[i..i+n-1]) = (BA)^ω`. -/
theorem bapat_iff_intertwiningSeq_eq_patBA (i n : ℕ) :
    bapat i n ↔ 0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = patBA := by
  by_cases hn : 0 < n
  · let x := InfiniteWord.infSlice thueMorse i n
    have hx : x ∈ oneSidedWordFactors thueMorse := ⟨i, by simp [x]⟩
    have hne : x ≠ [] := List.length_pos_iff.1 (by simpa [x] using hn)
    rw [bapat_def, afirst_iff_intertwiningSeq_zero_eq_A hn]
    change (0 < n ∧ ¬ intertwiningSeq x 0 = .A ∧
      ∀ j k, consec i j k n → ab i j k n ∨ ab i k j n) ↔ 0 < n ∧ intertwiningSeq x = patBA
    have hnotA_iff_B : ¬ intertwiningSeq x 0 = .A ↔ intertwiningSeq x 0 = .B := by
      cases intertwiningSeq x 0 <;> decide
    rw [hnotA_iff_B]
    constructor
    · rintro ⟨_, h0, halt⟩
      refine ⟨hn, funext fun m ↦ ?_⟩
      induction m with
      | zero => exact h0.trans (by simp [patBA_apply])
      | succ m ih =>
        have hcon : consec i (occPos x m) (occPos x (m + 1)) n :=
          (consec_iff_exists_occPos i _ _ n).2 ⟨m, rfl, rfl⟩
        have hab := halt _ _ hcon
        rw [ab_def, ab_def] at hab
        rcases hab with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hmA : intertwiningSeq x m = .A :=
            (intertwiningSeq_eq_A_iff x m).2 (by simpa [x] using (feq_iff_infSlice_eq _ _ n).1 hA)
          have hm1B : intertwiningSeq x (m + 1) = .B :=
            (intertwiningSeq_eq_B_iff hx hne (m + 1)).2
              (by simpa [x] using (feqc_iff_infSlice_eq_bitCompl _ _ n).1 hB)
          rw [hmA] at ih
          have hodd : m % 2 ≠ 0 := by
            intro hev; simp [patBA_apply, hev] at ih
          have hev1 : (m + 1) % 2 = 0 := by omega
          simp [hm1B, patBA_apply, hev1]
        · have hmB : intertwiningSeq x m = .B :=
            (intertwiningSeq_eq_B_iff hx hne m).2
              (by simpa [x] using (feqc_iff_infSlice_eq_bitCompl _ _ n).1 hB)
          have hm1A : intertwiningSeq x (m + 1) = .A :=
            (intertwiningSeq_eq_A_iff x (m + 1)).2
              (by simpa [x] using (feq_iff_infSlice_eq _ _ n).1 hA)
          rw [hmB] at ih
          have hev : m % 2 = 0 := by
            by_contra hodd; simp [patBA_apply, hodd] at ih
          have hodd1 : (m + 1) % 2 ≠ 0 := by omega
          simp [hm1A, patBA_apply, hodd1]
    · rintro ⟨_, hseq⟩
      refine ⟨hn, (congrFun hseq 0).trans (by simp [patBA_apply]), fun j k hcon ↦ ?_⟩
      rw [ab_def, ab_def]
      obtain ⟨m, rfl, rfl⟩ := (consec_iff_exists_occPos i j k n).1 hcon
      have hm := congrFun hseq m
      have hm1 := congrFun hseq (m + 1)
      by_cases hev : m % 2 = 0
      · have hodd1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [patBA_apply, hev, ↓reduceIte] at hm
        simp only [patBA_apply, hodd1, ↓reduceIte] at hm1
        exact Or.inr ⟨(feq_iff_infSlice_eq i _ n).2
            (by simpa [x] using (intertwiningSeq_eq_A_iff x (m + 1)).1 hm1),
          (feqc_iff_infSlice_eq_bitCompl i _ n).2
            (by simpa [x] using (intertwiningSeq_eq_B_iff hx hne m).1 hm)⟩
      · have hev1 : (m + 1) % 2 = 0 := by omega
        simp only [patBA_apply, hev, ↓reduceIte] at hm
        simp only [patBA_apply, hev1, ↓reduceIte] at hm1
        exact Or.inl ⟨(feq_iff_infSlice_eq i _ n).2
            (by simpa [x] using (intertwiningSeq_eq_A_iff x m).1 hm),
          (feqc_iff_infSlice_eq_bitCompl i _ n).2
            (by simpa [x] using (intertwiningSeq_eq_B_iff hx hne (m + 1)).1 hm1)⟩
  · simp [bapat_def, hn]

private lemma seq_eq_patABBA_of_triples {s : ℕ → IntertwiningLetter}
    (h0 : s 0 = .A) (h1 : s 1 = .B)
    (htrip : ∀ m : ℕ, (s m, s (m + 1), s (m + 2)) ∈
      ({(.A, .B, .B), (.B, .B, .A), (.B, .A, .A), (.A, .A, .B)} :
        Set (IntertwiningLetter × IntertwiningLetter × IntertwiningLetter))) :
    s = patABBA := by
  have hpair : ∀ m : ℕ, s m = patABBA m ∧ s (m + 1) = patABBA (m + 1) := by
    intro m
    induction m with
    | zero => simp [h0, h1]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have ht := htrip m
      rw [ih.1, ih.2] at ht
      have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · have h1m : (m + 1) % 4 = 1 := by omega
        have h2m : (m + 2) % 4 = 2 := by omega
        cases hs : s (m + 2) <;> simp [patABBA_apply, hm, h1m, h2m, hs] at ht ⊢
      · have h1m : (m + 1) % 4 = 2 := by omega
        have h2m : (m + 2) % 4 = 3 := by omega
        cases hs : s (m + 2) <;> simp [patABBA_apply, hm, h1m, h2m, hs] at ht ⊢
      · have h1m : (m + 1) % 4 = 3 := by omega
        have h2m : (m + 2) % 4 = 0 := by omega
        cases hs : s (m + 2) <;> simp [patABBA_apply, hm, h1m, h2m, hs] at ht ⊢
      · have h1m : (m + 1) % 4 = 0 := by omega
        have h2m : (m + 2) % 4 = 1 := by omega
        cases hs : s (m + 2) <;> simp [patABBA_apply, hm, h1m, h2m, hs] at ht ⊢
  funext m
  exact (hpair m).1

/-- Exact logical equivalence between the first-order formula `abbapat(i, n)` and
`I(t[i..i+n-1]) = (ABBA)^ω`, formalizing the consecutive-triple induction of Section 2. -/
theorem abbapat_iff_intertwiningSeq_eq_patABBA (i n : ℕ) :
    abbapat i n ↔ 0 < n ∧ intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = patABBA := by
  by_cases hn : 0 < n
  · let x := InfiniteWord.infSlice thueMorse i n
    have hx : x ∈ oneSidedWordFactors thueMorse := ⟨i, by simp [x]⟩
    have hne : x ≠ [] := List.length_pos_iff.1 (by simpa [x] using hn)
    rw [abbapat_def, abfirst_iff_first_two_AB hn]
    change (0 < n ∧ (intertwiningSeq x 0 = .A ∧ intertwiningSeq x 1 = .B) ∧
      ∀ j k l, consec i j k n ∧ consec j k l n →
        abb i j k l n ∨ bba i j k l n ∨ baa i j k l n ∨ aab i j k l n) ↔
      0 < n ∧ intertwiningSeq x = patABBA
    have hcon_equiv : ∀ j k l, consec i j k n ∧ consec j k l n ↔
        consec i j k n ∧ consec i k l n := fun j k l ↦ by
      simp only [consec_def]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
      · refine ⟨h2.1, (either_congr_left h1.2.1).1 h2.2.1,
          (either_congr_left h1.2.1).1 h2.2.2.1, fun r hr hre ↦
            h2.2.2.2 r hr ((either_congr_left h1.2.1).2 hre)⟩
      · refine ⟨h2.1, (either_congr_left h1.2.1).2 h2.2.1,
          (either_congr_left h1.2.1).2 h2.2.2.1, fun r hr hre ↦
            h2.2.2.2 r hr ((either_congr_left h1.2.1).1 hre)⟩
    constructor
    · rintro ⟨_, ⟨h0, h1⟩, htrip⟩
      refine ⟨hn, seq_eq_patABBA_of_triples h0 h1 fun m ↦ ?_⟩
      have hc1 : consec i (occPos x m) (occPos x (m + 1)) n :=
        (consec_iff_exists_occPos i _ _ n).2 ⟨m, rfl, rfl⟩
      have hc2 : consec i (occPos x (m + 1)) (occPos x (m + 2)) n :=
        (consec_iff_exists_occPos i _ _ n).2 ⟨m + 1, rfl, rfl⟩
      have htr := htrip (occPos x m) (occPos x (m + 1)) (occPos x (m + 2))
        ((hcon_equiv _ _ _).2 ⟨hc1, hc2⟩)
      rw [abb_def, bba_def, baa_def, aab_def] at htr
      have toA : ∀ r, feq i (occPos x r) n → intertwiningSeq x r = .A := fun r hr ↦
        (intertwiningSeq_eq_A_iff x r).2 (by simpa [x] using (feq_iff_infSlice_eq i _ n).1 hr)
      have toB : ∀ r, feqc i (occPos x r) n → intertwiningSeq x r = .B := fun r hr ↦
        (intertwiningSeq_eq_B_iff hx hne r).2
          (by simpa [x] using (feqc_iff_infSlice_eq_bitCompl i _ n).1 hr)
      rcases htr with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · simp [toA m ha, toB (m + 1) hb, toB (m + 2) hc]
      · simp [toB m ha, toB (m + 1) hb, toA (m + 2) hc]
      · simp [toB m ha, toA (m + 1) hb, toA (m + 2) hc]
      · simp [toA m ha, toA (m + 1) hb, toB (m + 2) hc]
    · rintro ⟨_, hseq⟩
      refine ⟨hn, ⟨(congrFun hseq 0).trans (by simp [patABBA_apply]),
        (congrFun hseq 1).trans (by simp [patABBA_apply])⟩, fun j k l hcon ↦ ?_⟩
      rw [abb_def, bba_def, baa_def, aab_def]
      obtain ⟨hc1, hc2⟩ := (hcon_equiv j k l).1 hcon
      obtain ⟨m, rfl, hmk⟩ := (consec_iff_exists_occPos i j k n).1 hc1
      obtain ⟨m', hm'k, rfl⟩ := (consec_iff_exists_occPos i k l n).1 hc2
      have hmm' : m' = m + 1 := (occPos_strictMono hx).injective (hm'k.trans hmk.symm)
      subst hmm'
      subst hmk
      have fromA : ∀ r, intertwiningSeq x r = .A → feq i (occPos x r) n := fun r hr ↦
        (feq_iff_infSlice_eq i _ n).2 (by simpa [x] using (intertwiningSeq_eq_A_iff x r).1 hr)
      have fromB : ∀ r, intertwiningSeq x r = .B → feqc i (occPos x r) n := fun r hr ↦
        (feqc_iff_infSlice_eq_bitCompl i _ n).2
          (by simpa [x] using (intertwiningSeq_eq_B_iff hx hne r).1 hr)
      have s0 := congrFun hseq m
      have s1 := congrFun hseq (m + 1)
      have s2 := congrFun hseq (m + 2)
      have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · have h1m : (m + 1) % 4 = 1 := by omega
        have h2m : (m + 2) % 4 = 2 := by omega
        simp only [patABBA_apply, hm, h1m, h2m] at s0 s1 s2
        exact Or.inl ⟨fromA m (by simpa using s0), fromB (m + 1) (by simpa using s1),
          fromB (m + 2) (by simpa using s2)⟩
      · have h1m : (m + 1) % 4 = 2 := by omega
        have h2m : (m + 2) % 4 = 3 := by omega
        simp only [patABBA_apply, hm, h1m, h2m] at s0 s1 s2
        exact Or.inr (Or.inl ⟨fromB m (by simpa using s0), fromB (m + 1) (by simpa using s1),
          fromA (m + 2) (by simpa using s2)⟩)
      · have h1m : (m + 1) % 4 = 3 := by omega
        have h2m : (m + 2) % 4 = 0 := by omega
        simp only [patABBA_apply, hm, h1m, h2m] at s0 s1 s2
        exact Or.inr (Or.inr (Or.inl ⟨fromB m (by simpa using s0),
          fromA (m + 1) (by simpa using s1), fromA (m + 2) (by simpa using s2)⟩))
      · have h1m : (m + 1) % 4 = 0 := by omega
        have h2m : (m + 2) % 4 = 1 := by omega
        simp only [patABBA_apply, hm, h1m, h2m] at s0 s1 s2
        exact Or.inr (Or.inr (Or.inr ⟨fromA m (by simpa using s0),
          fromA (m + 1) (by simpa using s1), fromB (m + 2) (by simpa using s2)⟩))
  · simp [abbapat_def, hn]

/-- Soundness of `(BAAB)^ω` for the first-order formula `baabpat(i, n)`. -/
theorem baabpat_of_intertwiningSeq_eq_patBAAB {i n : ℕ} (hn : 0 < n)
    (hseq : intertwiningSeq (InfiniteWord.infSlice thueMorse i n) = patBAAB) :
    baabpat i n := by
  let x := InfiniteWord.infSlice thueMorse i n
  have hx : x ∈ oneSidedWordFactors thueMorse := ⟨i, by simp [x]⟩
  have hne : x ≠ [] := List.length_pos_iff.1 (by simpa [x] using hn)
  rw [baabpat_def, abfirst_iff_first_two_AB hn]
  refine ⟨hn, ?_, fun j k l ⟨hc1, hc2⟩ ↦ ?_⟩
  · rintro ⟨h0, _⟩
    have h0' : intertwiningSeq x 0 = .A := h0
    have := congrFun hseq 0
    change intertwiningSeq x 0 = patBAAB 0 at this
    rw [h0'] at this
    simp [patBAAB_apply] at this
  · rw [baa_def, aab_def, abb_def, bba_def]
    have hc1' := hc1; rw [consec_def] at hc1'
    have hc2'' := hc2; rw [consec_def] at hc2''
    have hc2' : consec i k l n := by
      rw [consec_def]
      exact ⟨hc2''.1, (either_congr_left hc1'.2.1).1 hc2''.2.1,
        (either_congr_left hc1'.2.1).1 hc2''.2.2.1, fun r hr hre ↦
          hc2''.2.2.2 r hr ((either_congr_left hc1'.2.1).2 hre)⟩
    obtain ⟨m, rfl, hmk⟩ := (consec_iff_exists_occPos i j k n).1 hc1
    obtain ⟨m', hm'k, rfl⟩ := (consec_iff_exists_occPos i k l n).1 hc2'
    have hmm' : m' = m + 1 := (occPos_strictMono hx).injective (hm'k.trans hmk.symm)
    subst hmm'; subst hmk
    have fromA : ∀ r, intertwiningSeq x r = .A → feq i (occPos x r) n := fun r hr ↦
      (feq_iff_infSlice_eq i _ n).2 (by simpa [x] using (intertwiningSeq_eq_A_iff x r).1 hr)
    have fromB : ∀ r, intertwiningSeq x r = .B → feqc i (occPos x r) n := fun r hr ↦
      (feqc_iff_infSlice_eq_bitCompl i _ n).2
        (by simpa [x] using (intertwiningSeq_eq_B_iff hx hne r).1 hr)
    have s0 : intertwiningSeq x m = patBAAB m := congrFun hseq m
    have s1 : intertwiningSeq x (m + 1) = patBAAB (m + 1) := congrFun hseq (m + 1)
    have s2 : intertwiningSeq x (m + 2) = patBAAB (m + 2) := congrFun hseq (m + 2)
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · have h1m : (m + 1) % 4 = 1 := by omega
      have h2m : (m + 2) % 4 = 2 := by omega
      simp only [patBAAB_apply, hm, h1m, h2m] at s0 s1 s2
      exact Or.inl ⟨fromB m (by simpa using s0), fromA (m + 1) (by simpa using s1),
        fromA (m + 2) (by simpa using s2)⟩
    · have h1m : (m + 1) % 4 = 2 := by omega
      have h2m : (m + 2) % 4 = 3 := by omega
      simp only [patBAAB_apply, hm, h1m, h2m] at s0 s1 s2
      exact Or.inr (Or.inl ⟨fromA m (by simpa using s0), fromA (m + 1) (by simpa using s1),
        fromB (m + 2) (by simpa using s2)⟩)
    · have h1m : (m + 1) % 4 = 3 := by omega
      have h2m : (m + 2) % 4 = 0 := by omega
      simp only [patBAAB_apply, hm, h1m, h2m] at s0 s1 s2
      exact Or.inr (Or.inr (Or.inl ⟨fromA m (by simpa using s0),
        fromB (m + 1) (by simpa using s1), fromB (m + 2) (by simpa using s2)⟩))
    · have h1m : (m + 1) % 4 = 0 := by omega
      have h2m : (m + 2) % 4 = 1 := by omega
      simp only [patBAAB_apply, hm, h1m, h2m] at s0 s1 s2
      exact Or.inr (Or.inr (Or.inr ⟨fromB m (by simpa using s0),
        fromB (m + 1) (by simpa using s1), fromA (m + 2) (by simpa using s2)⟩))

end Papers.arxiv_2203_02917
