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

public import Papers.arxiv_2203_02917.FirstOrder

/-!
# Base Cases of Complementary Thue-Morse Factor Intertwining

Intertwining sequences for all Thue-Morse factors of lengths `1`, `2`, and `3`, establishing the
base cases of Section 1 and Section 2 of Jeffrey Shallit, *Intertwining of Complementary
Thue-Morse Factors* (`arXiv:2203.02917v1`).

At length `1`, `I(0) = thueMorseAB` and `I(1) = thueMorseBA`. At length `2`, we prove Spiegelhofer's
strict alternation for `01`/`10` (`I(01) = (AB)^ω`, `I(10) = (BA)^ω`) and Bernhardt's strict
alternation for `11`/`00` (`I(11) = (AB)^ω`, `I(00) = (BA)^ω`). At length `3`, we determine `I(x)`
for all six length-`3` Thue-Morse factors (`011`, `100`, `110`, `001`, `101`, `010`) and prove the
Section 2 witness conjunction `alloccur`.

## Main declarations

- `Papers.«arxiv-2203.02917».occPos_singleton_bool`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_zero_singleton`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_one_singleton`: singleton occurrence positions and
  intertwining sequences `I(0)` and `I(1)`.
- `Papers.«arxiv-2203.02917».abpat_zero_two`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_01`, `Papers.«arxiv-2203.02917».intertwiningSeq_10`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_11`, `Papers.«arxiv-2203.02917».intertwiningSeq_00`:
  strict alternation for all length-`2` Thue-Morse factors.
- `Papers.«arxiv-2203.02917».intertwiningSeq_011`, `Papers.«arxiv-2203.02917».intertwiningSeq_100`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_110`, `Papers.«arxiv-2203.02917».intertwiningSeq_001`,
  `Papers.«arxiv-2203.02917».intertwiningSeq_101`, `Papers.«arxiv-2203.02917».intertwiningSeq_010`,
  `Papers.«arxiv-2203.02917».alloccur`: intertwining sequences for all length-`3` Thue-Morse factors
  and the Walnut `alloccur` conjunction.

## Source correspondence

- `int-arxiv.tex`, lines 113–125 (Bernhardt `11`/`00` and
  Spiegelhofer `01`/`10` strict alternation): `intertwiningSeq_11`, `intertwiningSeq_00`,
  `intertwiningSeq_01`, `intertwiningSeq_10`.
- `int-arxiv.tex`, lines 176, 311–323 (length-`1` base cases and
  `alloccur`): `intertwiningSeq_zero_singleton`, `intertwiningSeq_one_singleton`, `alloccur`.
-/

public section

namespace Papers.arxiv_2203_02917

open InfiniteWord TauCeti

/-! ### 1. Length-`1` Factors and Small Slice Helpers -/

/-- Every non-negative integer `m` is the `m`-th combined occurrence position of `[b]` and `[!b]`
in `thueMorse`. -/
theorem occPos_singleton_bool (b : Bool) (m : ℕ) : occPos [b] m = m := by
  have hx : [b] ∈ oneSidedWordFactors thueMorse := by
    cases b
    · exact ⟨0, by simp [thueMorse_zero]⟩
    · exact ⟨1, by simp [thueMorse_one]⟩
  have hall : ∀ j, isOccOrCompl [b] j := fun j ↦ by
    rw [isOccOrCompl_iff]
    cases b <;> cases h : thueMorse j <;> simp [List.bitCompl_cons, List.bitCompl_nil, h]
  induction m with
  | zero => rw [occPos_zero_eq_iff hx]; exact ⟨hall 0, fun k hk _ ↦ by omega⟩
  | succ m ih =>
    obtain ⟨r, hr0, hr1⟩ := (consec_occPos_iff hx).1
      ⟨by omega, hall m, hall (m + 1), fun _ h1 h2 _ ↦ by omega⟩
    have hrm : r = m := (occPos_strictMono hx).injective (hr0.trans ih.symm)
    simpa [hrm] using hr1

/-- For `x = [false]` (`0`), the intertwining sequence is `thueMorseAB` (`ABBABAABBAABABBA...`). -/
theorem intertwiningSeq_zero_singleton : intertwiningSeq [false] = thueMorseAB := by
  funext m; rw [intertwiningSeq_def, occPos_singleton_bool, thueMorseAB_apply]
  cases h : thueMorse m <;> simp [h]

/-- For `x = [true]` (`1`), the intertwining sequence is `thueMorseBA` (`BAABABBAABBABAAB...`). -/
theorem intertwiningSeq_one_singleton : intertwiningSeq [true] = thueMorseBA := by
  funext m; rw [intertwiningSeq_def, occPos_singleton_bool, thueMorseBA_apply]
  cases h : thueMorse m <;> simp [h]

/-- Values of `thueMorse` on `0 .. 7` (`01101001`). -/
theorem thueMorse_small_vals :
    thueMorse 0 = false ∧ thueMorse 1 = true ∧ thueMorse 2 = true ∧ thueMorse 3 = false ∧
      thueMorse 4 = true ∧ thueMorse 5 = false ∧ thueMorse 6 = false ∧ thueMorse 7 = true := by
  have h2 : thueMorse 2 = true := by simpa using thueMorse_two_pow 1
  have h3 : thueMorse 3 = false := by simpa [thueMorse_one] using thueMorse_two_mul_add_one 1
  have h4 : thueMorse 4 = true := by simpa using thueMorse_two_pow 2
  have h5 : thueMorse 5 = false := by simpa [h2] using thueMorse_two_mul_add_one 2
  have h6 : thueMorse 6 = false := by simpa [h3] using thueMorse_two_mul 3
  have h7 : thueMorse 7 = true := by simpa [h3] using thueMorse_two_mul_add_one 3
  exact ⟨thueMorse_zero, thueMorse_one, h2, h3, h4, h5, h6, h7⟩

/-- Explicit two-letter expansion of `infSlice thueMorse j 2`. -/
theorem infSlice_two_eq_pair (j : ℕ) :
    InfiniteWord.infSlice thueMorse j 2 = [thueMorse j, thueMorse (j + 1)] := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  rw [length_infSlice] at hk; interval_cases k <;> simp

/-- Explicit three-letter expansion of `infSlice thueMorse j 3`. -/
theorem infSlice_three_eq_triple (j : ℕ) :
    InfiniteWord.infSlice thueMorse j 3 =
      [thueMorse j, thueMorse (j + 1), thueMorse (j + 2)] := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  rw [length_infSlice] at hk; interval_cases k <;> simp

/-! ### 2. Length-`2` and Length-`3` Factors and `alloccur` -/

private lemma thueMorse_const_on_gap {j k : ℕ} (hjk : j < k)
    (hmid : ∀ l, j < l ∧ l < k → ¬ either 0 l 2) :
    thueMorse (j + 1) = thueMorse k := by
  obtain ⟨h0, h1, _, _, _, _, _, _⟩ := thueMorse_small_vals
  obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - (j + 1), by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : thueMorse (j + 1 + d) = thueMorse (j + 1 + d + 1) := by
      have hnot := hmid (j + 1 + d) ⟨by omega, by omega⟩
      rw [either_def, feq_iff_infSlice_eq, feqc_iff_infSlice_eq_bitCompl,
        infSlice_two_eq_pair, infSlice_two_eq_pair] at hnot
      simp only [Nat.zero_add, h0, h1, List.bitCompl_cons, List.bitCompl_nil] at hnot
      cases h_a : thueMorse (j + 1 + d) <;> cases h_b : thueMorse (j + 1 + d + 1) <;> simp_all
    by_cases hd0 : d = 0
    · subst hd0; simpa using hstep
    · exact (ih (by omega) fun l hl ↦ hmid l ⟨hl.1, by omega⟩).trans hstep

/-- The first-order formula `abpat(0, 2)` holds for `t[0..1] = 01`. -/
theorem abpat_zero_two : abpat 0 2 := by
  obtain ⟨h0, h1, _, _, _, _, _, _⟩ := thueMorse_small_vals
  rw [abpat_def]
  refine ⟨by omega, ?_, ?_⟩
  · rw [afirst_def]
    rintro j k ⟨hj, hk⟩
    rw [first_def] at hj
    have hj0 : j = 0 := by
      by_contra hne; exact hj.2 0 (Nat.pos_of_ne_zero hne) (by rw [feq_def]; intro _ _; rfl)
    subst hj0
    by_contra hle; push Not at hle
    have hk0 : k = 0 := by omega
    subst hk0; rw [feqc_def] at hk; exact hk 0 (by omega) rfl
  · intro j k hcon
    rw [consec_def] at hcon
    obtain ⟨hjk, hej, hek, hmid⟩ := hcon
    have hconst := thueMorse_const_on_gap hjk hmid
    rw [ab_def, ab_def]; rw [either_def] at hej hek
    rcases hej with hfj | hfcj
    · refine Or.inl ⟨hfj, ?_⟩
      rcases hek with hfk | hfck
      · exfalso
        have hj1 : thueMorse (j + 1) = true := by
          have := (feq_def 0 j 2 ▸ hfj) 1 (by omega); simpa [h1] using this.symm
        have hk0 : thueMorse k = false := by
          have := (feq_def 0 k 2 ▸ hfk) 0 (by omega); simpa [h0] using this.symm
        rw [hj1, hk0] at hconst; exact Bool.noConfusion hconst
      · exact hfck
    · refine Or.inr ⟨?_, hfcj⟩
      rcases hek with hfk | hfck
      · exact hfk
      · exfalso
        have hj1 : thueMorse (j + 1) = false := by
          have := (feqc_def 0 j 2 ▸ hfcj) 1 (by omega)
          cases h : thueMorse (j + 1) <;> simp_all
        have hk0 : thueMorse k = true := by
          have := (feqc_def 0 k 2 ▸ hfck) 0 (by omega)
          cases h : thueMorse (k + 0) <;> simp_all
        rw [hj1, hk0] at hconst; exact Bool.noConfusion hconst

/-- Spiegelhofer's alternation for `01`: `I(01) = (AB)^ω`. -/
theorem intertwiningSeq_01 : intertwiningSeq [false, true] = patAB := by
  obtain ⟨h0, h1, _, _, _, _, _, _⟩ := thueMorse_small_vals
  have hsl : InfiniteWord.infSlice thueMorse 0 2 = [false, true] := by
    rw [infSlice_two_eq_pair]; simp [h0, h1]
  simpa [hsl] using ((abpat_iff_intertwiningSeq_eq_patAB 0 2).1 abpat_zero_two).2

/-- Spiegelhofer's alternation for `10`: `I(10) = (BA)^ω`. -/
theorem intertwiningSeq_10 : intertwiningSeq [true, false] = patBA := by
  obtain ⟨h0, h1, _, _, _, _, _, _⟩ := thueMorse_small_vals
  have hx : [false, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨0, by simp [infSlice_two_eq_pair, h0, h1]⟩
  have hc : ([false, true] : List Bool).bitCompl = [true, false] := by decide
  funext m; rw [← hc, intertwiningSeq_bitCompl hx (by decide), intertwiningSeq_01, swap_patAB]

/-- Bernhardt's strict alternation for `11`: `I(11) = (AB)^ω`. -/
theorem intertwiningSeq_11 : intertwiningSeq [true, true] = patAB := by
  obtain ⟨h0, h1, h2, _, _, _, _, _⟩ := thueMorse_small_vals
  have hx : [true, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨1, by simp [infSlice_two_eq_pair, h1, h2]⟩
  have hy : [false, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨0, by simp [infSlice_two_eq_pair, h0, h1]⟩
  rw [← intertwiningSeq_01]
  refine intertwiningSeq_eq_of_strictMono_map (φ := fun q ↦ 2 * q + 1) hx hy
    (fun a b hab ↦ by dsimp; omega) (fun j ↦ ?_) (fun j ↦ ?_) (fun k hk ↦ ?_)
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, infSlice_two_eq_pair,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega, thueMorse_two_mul_add_one, thueMorse_two_mul]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, infSlice_two_eq_pair,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega, thueMorse_two_mul_add_one, thueMorse_two_mul,
      List.bitCompl_cons, List.bitCompl_nil]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  · rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · exfalso
      simp only [isOccOrCompl_iff, List.length_cons, List.length_nil, Nat.reduceAdd,
        infSlice_two_eq_pair, thueMorse_two_mul, thueMorse_two_mul_add_one,
        List.bitCompl_cons, List.bitCompl_nil] at hk
      cases thueMorse q <;> simp at hk
    · exact ⟨q, rfl⟩

/-- Bernhardt's strict alternation for `00`: `I(00) = (BA)^ω`. -/
theorem intertwiningSeq_00 : intertwiningSeq [false, false] = patBA := by
  obtain ⟨_, h1, h2, _, _, _, _, _⟩ := thueMorse_small_vals
  have hx : [true, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨1, by simp [infSlice_two_eq_pair, h1, h2]⟩
  have hc : ([true, true] : List Bool).bitCompl = [false, false] := by decide
  funext m; rw [← hc, intertwiningSeq_bitCompl hx (by decide), intertwiningSeq_11, swap_patAB]

/-- Intertwining sequence of the length-`3` factor `011`: `I(011) = (AB)^ω`. -/
theorem intertwiningSeq_011 : intertwiningSeq [false, true, true] = patAB := by
  obtain ⟨h0, h1, h2, _, _, _, _, _⟩ := thueMorse_small_vals
  have hx : [false, true, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨0, by simp [infSlice_three_eq_triple, h0, h1, h2]⟩
  have hy : [false, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨0, by simp [infSlice_two_eq_pair, h0, h1]⟩
  rw [← intertwiningSeq_01]
  refine intertwiningSeq_eq_of_strictMono_map (φ := fun q ↦ 2 * q) hx hy
    (fun a b hab ↦ by dsimp; omega) (fun j ↦ ?_) (fun j ↦ ?_) (fun k hk ↦ ?_)
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, infSlice_three_eq_triple,
      infSlice_two_eq_pair, show 2 * j + 2 = 2 * (j + 1) by omega, thueMorse_two_mul,
      thueMorse_two_mul_add_one]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, infSlice_three_eq_triple,
      infSlice_two_eq_pair, show 2 * j + 2 = 2 * (j + 1) by omega, thueMorse_two_mul,
      thueMorse_two_mul_add_one, List.bitCompl_cons, List.bitCompl_nil]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  · rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · exact ⟨q, rfl⟩
    · exfalso
      simp only [isOccOrCompl_iff, List.length_cons, List.length_nil, Nat.reduceAdd,
        infSlice_three_eq_triple, show 2 * q + 1 + 1 = 2 * (q + 1) by omega,
        show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by omega, thueMorse_two_mul,
        thueMorse_two_mul_add_one, List.bitCompl_cons, List.bitCompl_nil] at hk
      cases thueMorse q <;> cases thueMorse (q + 1) <;> simp at hk

/-- Intertwining sequence of the length-`3` factor `100`: `I(100) = (BA)^ω`. -/
theorem intertwiningSeq_100 : intertwiningSeq [true, false, false] = patBA := by
  obtain ⟨h0, h1, h2, _, _, _, _, _⟩ := thueMorse_small_vals
  have hx : [false, true, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨0, by simp [infSlice_three_eq_triple, h0, h1, h2]⟩
  have hc : ([false, true, true] : List Bool).bitCompl = [true, false, false] := by decide
  funext m; rw [← hc, intertwiningSeq_bitCompl hx (by decide), intertwiningSeq_011, swap_patAB]

/-- Intertwining sequence of the length-`3` factor `110`: `I(110) = (AB)^ω`. -/
theorem intertwiningSeq_110 : intertwiningSeq [true, true, false] = patAB := by
  obtain ⟨h0, h1, h2, h3, _, _, _, _⟩ := thueMorse_small_vals
  have hx : [true, true, false] ∈ oneSidedWordFactors thueMorse :=
    ⟨1, by simp [infSlice_three_eq_triple, h1, h2, h3]⟩
  have hy : [false, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨0, by simp [infSlice_two_eq_pair, h0, h1]⟩
  rw [← intertwiningSeq_01]
  refine intertwiningSeq_eq_of_strictMono_map (φ := fun q ↦ 2 * q + 1) hx hy
    (fun a b hab ↦ by dsimp; omega) (fun j ↦ ?_) (fun j ↦ ?_) (fun k hk ↦ ?_)
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, infSlice_three_eq_triple,
      infSlice_two_eq_pair, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
      show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, thueMorse_two_mul, thueMorse_two_mul_add_one]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, infSlice_three_eq_triple,
      infSlice_two_eq_pair, show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
      show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, thueMorse_two_mul, thueMorse_two_mul_add_one,
      List.bitCompl_cons, List.bitCompl_nil]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  · rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · exfalso
      simp only [isOccOrCompl_iff, List.length_cons, List.length_nil, Nat.reduceAdd,
        infSlice_three_eq_triple, thueMorse_two_mul, thueMorse_two_mul_add_one,
        List.bitCompl_cons, List.bitCompl_nil] at hk
      cases hq : thueMorse q <;> simp_all
    · exact ⟨q, rfl⟩

/-- Intertwining sequence of the length-`3` factor `001`: `I(001) = (BA)^ω`. -/
theorem intertwiningSeq_001 : intertwiningSeq [false, false, true] = patBA := by
  obtain ⟨_, h1, h2, h3, _, _, _, _⟩ := thueMorse_small_vals
  have hx : [true, true, false] ∈ oneSidedWordFactors thueMorse :=
    ⟨1, by simp [infSlice_three_eq_triple, h1, h2, h3]⟩
  have hc : ([true, true, false] : List Bool).bitCompl = [false, false, true] := by decide
  funext m; rw [← hc, intertwiningSeq_bitCompl hx (by decide), intertwiningSeq_110, swap_patAB]

/-- Intertwining sequence of the length-`3` factor `101`: `I(101) = (ABBA)^ω`. -/
theorem intertwiningSeq_101 : intertwiningSeq [true, false, true] = patABBA := by
  obtain ⟨_, h1, h2, h3, h4, _, _, _⟩ := thueMorse_small_vals
  have hx : [true, false, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨2, by simp [infSlice_three_eq_triple, h2, h3, h4]⟩
  have hy : [true, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨1, by simp [infSlice_two_eq_pair, h1, h2]⟩
  have hevA : ∀ j, InfiniteWord.infSlice thueMorse (2 * j) 3 = [true, false, true] ↔
      InfiniteWord.infSlice thueMorse j 2 = [true, true] := fun j ↦ by
    simp only [infSlice_three_eq_triple, infSlice_two_eq_pair,
      show 2 * j + 2 = 2 * (j + 1) by omega, thueMorse_two_mul, thueMorse_two_mul_add_one]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  have hevB : ∀ j, InfiniteWord.infSlice thueMorse (2 * j) 3 = [false, true, false] ↔
      InfiniteWord.infSlice thueMorse j 2 = [false, false] := fun j ↦ by
    simp only [infSlice_three_eq_triple, infSlice_two_eq_pair,
      show 2 * j + 2 = 2 * (j + 1) by omega, thueMorse_two_mul, thueMorse_two_mul_add_one]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  have hodA : ∀ j, InfiniteWord.infSlice thueMorse (2 * j + 1) 3 = [true, false, true] ↔
      InfiniteWord.infSlice thueMorse j 2 = [false, false] := fun j ↦ by
    simp only [infSlice_three_eq_triple, infSlice_two_eq_pair,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega,
      thueMorse_two_mul, thueMorse_two_mul_add_one]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  have hodB : ∀ j, InfiniteWord.infSlice thueMorse (2 * j + 1) 3 = [false, true, false] ↔
      InfiniteWord.infSlice thueMorse j 2 = [true, true] := fun j ↦ by
    simp only [infSlice_three_eq_triple, infSlice_two_eq_pair,
      show 2 * j + 1 + 1 = 2 * (j + 1) by omega, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega,
      thueMorse_two_mul, thueMorse_two_mul_add_one]
    cases thueMorse j <;> cases thueMorse (j + 1) <;> simp
  have hpair := occPos_pair_of_two_mul_iff hx hy
    (fun j ↦ by
      simp only [isOccOrCompl_iff, List.length_cons, List.length_nil, Nat.reduceAdd,
        List.bitCompl_cons, List.bitCompl_nil, Bool.not_true, Bool.not_false, hevA j, hevB j])
    (fun j ↦ by
      simp only [isOccOrCompl_iff, List.length_cons, List.length_nil, Nat.reduceAdd,
        List.bitCompl_cons, List.bitCompl_nil, Bool.not_true, Bool.not_false, hodA j, hodB j,
        or_comm])
  funext k
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hp := (hpair m).1
    have hy_seq := congrFun intertwiningSeq_11 m
    rw [intertwiningSeq_def, hp]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hevA]
    rw [intertwiningSeq_def] at hy_seq
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hy_seq
    have hm2 : (2 * m) % 4 = 0 ↔ m % 2 = 0 := by omega
    have hm3 : (2 * m) % 4 ≠ 3 := by omega
    by_cases hm : m % 2 = 0
    · simp only [patAB_apply, hm, ↓reduceIte] at hy_seq
      simp [patABBA_apply, hm2.2 hm, hy_seq]
    · simp only [patAB_apply, hm, ↓reduceIte] at hy_seq
      have hne0 : (2 * m) % 4 ≠ 0 := fun h0 ↦ hm (hm2.1 h0)
      simp [patABBA_apply, hne0, hm3, hy_seq]
  · have hp := (hpair m).2
    have hy_seq := congrFun intertwiningSeq_11 m
    rw [intertwiningSeq_def, hp]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hodA]
    by_cases hm : m % 2 = 0
    · simp only [patAB_apply, hm, ↓reduceIte] at hy_seq
      have h11 : InfiniteWord.infSlice thueMorse (occPos [true, true] m) 2 = [true, true] := by
        simpa using (intertwiningSeq_eq_A_iff [true, true] m).1 hy_seq
      have hne00 : InfiniteWord.infSlice thueMorse (occPos [true, true] m) 2 ≠ [false, false] := by
        rw [h11]; decide
      have hmod1 : (2 * m + 1) % 4 = 1 := by omega
      simp [hne00, patABBA_apply, hmod1]
    · simp only [patAB_apply, hm, ↓reduceIte] at hy_seq
      have h00 : InfiniteWord.infSlice thueMorse (occPos [true, true] m) 2 = [false, false] := by
        simpa [List.bitCompl_cons, List.bitCompl_nil] using
          (intertwiningSeq_eq_B_iff hy (by decide) m).1 hy_seq
      have hmod3 : (2 * m + 1) % 4 = 3 := by omega
      simp [h00, patABBA_apply, hmod3]

/-- Intertwining sequence of the length-`3` factor `010`: `I(010) = (BAAB)^ω`. -/
theorem intertwiningSeq_010 : intertwiningSeq [false, true, false] = patBAAB := by
  obtain ⟨_, _, h2, h3, h4, _, _, _⟩ := thueMorse_small_vals
  have hx : [true, false, true] ∈ oneSidedWordFactors thueMorse :=
    ⟨2, by simp [infSlice_three_eq_triple, h2, h3, h4]⟩
  have hc : ([true, false, true] : List Bool).bitCompl = [false, true, false] := by decide
  funext m; rw [← hc, intertwiningSeq_bitCompl hx (by decide), intertwiningSeq_101, swap_patABBA]

/-- The Section 2 witness conjunction `alloccur`: `I(t[1..2]) = (AB)^ω`, `I(t[5..6]) = (BA)^ω`,
`I(t[2..4]) = (ABBA)^ω`, and `I(t[3..5]) = (BAAB)^ω`. -/
theorem alloccur : abpat 1 2 ∧ bapat 5 2 ∧ abbapat 2 3 ∧ baabpat 3 3 := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, _⟩ := thueMorse_small_vals
  have s12 : InfiniteWord.infSlice thueMorse 1 2 = [true, true] := by
    rw [infSlice_two_eq_pair]; simp [h1, h2]
  have s52 : InfiniteWord.infSlice thueMorse 5 2 = [false, false] := by
    rw [infSlice_two_eq_pair]; simp [h5, h6]
  have s23 : InfiniteWord.infSlice thueMorse 2 3 = [true, false, true] := by
    rw [infSlice_three_eq_triple]; simp [h2, h3, h4]
  have s33 : InfiniteWord.infSlice thueMorse 3 3 = [false, true, false] := by
    rw [infSlice_three_eq_triple]; simp [h3, h4, h5]
  refine ⟨(abpat_iff_intertwiningSeq_eq_patAB 1 2).2 ⟨by omega, by rw [s12, intertwiningSeq_11]⟩,
    (bapat_iff_intertwiningSeq_eq_patBA 5 2).2 ⟨by omega, by rw [s52, intertwiningSeq_00]⟩,
    (abbapat_iff_intertwiningSeq_eq_patABBA 2 3).2 ⟨by omega, by rw [s23, intertwiningSeq_101]⟩,
    baabpat_of_intertwiningSeq_eq_patBAAB (by omega) (by rw [s33, intertwiningSeq_010])⟩

end Papers.arxiv_2203_02917
