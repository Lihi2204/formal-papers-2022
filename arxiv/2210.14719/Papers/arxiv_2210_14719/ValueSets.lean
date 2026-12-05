module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "The appearance function for
   paper-folding words", arXiv:2210.14719 (v1, 2022-10-22), https://arxiv.org/abs/2210.14719.
   Original paper copyright (c) 2022 Rob Burns, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2210_14719.MainTheorem
public import Papers.arxiv_2210_14719.SmallLengths

/-!
# Small-Length Value Sets, Complete Schaeffer Maximum, and Threshold Sharpness

This module completes Section 4 and `\eqref{sfmax}` of Rob Burns, *The appearance function for
paper-folding words* (`arXiv:2210.14719v1`, dated `2022-10-22`):

1. **Exact realized value sets for `1 ≤ n ≤ 6`**:
   - $S_f(1) \in \{2, 3\}$, $A_f(1) \in \{2, 3\}$;
   - $S_f(2) \in \{4, 5, 6\}$, $A_f(2) \in \{5, 6, 7\}$;
   - $S_f(3) \in \{14, 16, 22, 24\}$, $A_f(3) \in \{16, 18, 24, 26\}$;
   - $S_f(4) \in \{14, 16, 22, 24\}$, $A_f(4) \in \{17, 19, 25, 27\}$;
   - $S_f(5) \in \{28, 32, 44, 48\}$, $A_f(5) \in \{32, 36, 48, 52\}$;
   - $S_f(6) \in \{31, 32, 47, 48\}$, $A_f(6) \in \{36, 37, 52, 53\}$.
2. **Complete Schaeffer maximum (`\eqref{sfmax}`) and threshold sharpness**:
   - $\max_f S_f(n) = 6 \phi(n)$ for every $n \ge 3$, while $S_f(n) < 6 \phi(n)$ for all $f$
     when $n \in \{1, 2\}$.
   - Sharpness of the $n \ge 7$ threshold for $\min_f S_f(n) = 4 \phi(n)$: for every
     $1 \le n \le 6$, some $f$ satisfies $S_f(n) < 4 \phi(n)$.
3. **Section 4 search bound and erratum witness**: explicit counterexample showing $S_f(7) = 32
   \ne 48$ (disproving the unconditional claim $S_f(7) = 48$ in Section 4) together with the
   repaired uniform bound $S_f(n) \le 48$ for all $n \le 7$.

## Main declarations

* `Papers.«arxiv-2210.14719».pfStartApp_one_set`, `Papers.«arxiv-2210.14719».pfApp_one_set`,
  `Papers.«arxiv-2210.14719».pfStartApp_two_set`, `Papers.«arxiv-2210.14719».pfApp_two_set`,
  `Papers.«arxiv-2210.14719».pfStartApp_three_set`, `Papers.«arxiv-2210.14719».pfApp_three_set`,
  `Papers.«arxiv-2210.14719».pfStartApp_four_set`, `Papers.«arxiv-2210.14719».pfApp_four_set`,
  `Papers.«arxiv-2210.14719».pfStartApp_five_set`, `Papers.«arxiv-2210.14719».pfApp_five_set`,
  `Papers.«arxiv-2210.14719».pfStartApp_six_set`, `Papers.«arxiv-2210.14719».pfApp_six_set`.
* `Papers.«arxiv-2210.14719».isGreatest_pfStartApp_of_three_le`,
  `Papers.«arxiv-2210.14719».pfStartApp_lt_six_mul_pfPhi_of_one_or_two`,
  `Papers.«arxiv-2210.14719».exists_pfStartApp_lt_four_mul_pfPhi_of_le_six`.
* `Papers.«arxiv-2210.14719».pfStartApp_seven_counterexample`,
  `Papers.«arxiv-2210.14719».pfStartApp_le_forty_eight_of_le_seven`.

## Source correspondence

* Section 2 (`\label{sfmax}` complete for `n ≥ 3` and sharpness for `n ∈ {1, 2}`):
  `Papers.«arxiv-2210.14719».isGreatest_pfStartApp_of_three_le`,
  `Papers.«arxiv-2210.14719».pfStartApp_lt_six_mul_pfPhi_of_one_or_two`.
* Section 2 (`\label{sfmin}` threshold sharpness for `1 ≤ n ≤ 6`):
  `Papers.«arxiv-2210.14719».exists_pfStartApp_lt_four_mul_pfPhi_of_le_six`.
* Section 4 (realized value sets for `1 ≤ n ≤ 6`):
  `Papers.«arxiv-2210.14719».pfStartApp_one_set` through
  `Papers.«arxiv-2210.14719».pfApp_six_set`.
* Section 4 (search bound `k < 50`):
  `Papers.«arxiv-2210.14719».pfStartApp_seven_counterexample`,
  `Papers.«arxiv-2210.14719».pfStartApp_le_forty_eight_of_le_seven`.

## Formalization notes

Section 4 states unconditionally that $S_f(7) = 48$ for each $f$ when justifying the search bound
$k < 50$. In fact, `Papers.«arxiv-2210.14719».pfStartApp_seven_counterexample` proves that
$S_f(7) = 32 \ne 48$ when $f_4 \ne f_5$, while
`Papers.«arxiv-2210.14719».pfStartApp_le_forty_eight_of_le_seven` establishes the repaired uniform
bound $S_f(n) \le 48 < 50$ for all $n \le 7$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_14719

/-! ### 1. Exact Value Sets for `1 ≤ n ≤ 6` (Section 4) -/

section SmallValueSets

private lemma pfPhi_one : pfPhi 1 = 1 := by rw [pfPhi_def]; decide
private lemma pfPhi_two : pfPhi 2 = 2 := by rw [pfPhi_def]; decide
private lemma pfPhi_three : pfPhi 3 = 4 := by rw [pfPhi_def]; decide
private lemma pfPhi_four : pfPhi 4 = 4 := by rw [pfPhi_def]; decide
private lemma pfPhi_five : pfPhi 5 = 8 := by rw [pfPhi_def]; decide
private lemma pfPhi_six : pfPhi 6 = 8 := by rw [pfPhi_def]; decide

private def toggle1 (a b : ℕ) : ℕ → ℤ := fun s ↦ if s = a ∨ s = b then -1 else 1

private lemma toggle1_mem (a b s : ℕ) : toggle1 a b s = 1 ∨ toggle1 a b s = -1 := by
  simp only [toggle1]
  split_ifs <;> simp

private lemma set_eq_two {g : (ℕ → ℤ) → ℕ} {a b : ℕ}
    (hmem : ∀ f, (∀ s, f s = 1 ∨ f s = -1) → g f = a ∨ g f = b)
    (ha : ∃ f, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = a)
    (hb : ∃ f, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = b) :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = m} = {a, b} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨f, hf, hm⟩ ↦ hm ▸ hmem f hf, ?_⟩
  rintro (rfl | rfl) <;> assumption

private lemma set_eq_three {g : (ℕ → ℤ) → ℕ} {a b c : ℕ}
    (hmem : ∀ f, (∀ s, f s = 1 ∨ f s = -1) → g f = a ∨ g f = b ∨ g f = c)
    (ha : ∃ f, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = a)
    (hb : ∃ f, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = b)
    (hc : ∃ f, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = c) :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = m} = {a, b, c} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨f, hf, hm⟩ ↦ hm ▸ hmem f hf, ?_⟩
  rintro (rfl | rfl | rfl) <;> assumption

private lemma set_eq_four {g : (ℕ → ℤ) → ℕ} {a b c d : ℕ}
    (hmem : ∀ f, (∀ s, f s = 1 ∨ f s = -1) → g f = a ∨ g f = b ∨ g f = c ∨ g f = d)
    (ha : ∃ f, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = a)
    (hb : ∃ f, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = b)
    (hc : ∃ f, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = c)
    (hd : ∃ f, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = d) :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ g f = m} = {a, b, c, d} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨f, hf, hm⟩ ↦ hm ▸ hmem f hf, ?_⟩
  rintro (rfl | rfl | rfl | rfl) <;> assumption

/-- Exact value set of `S_f(1)` over all folding sequences `f` is `{2, 3}`. -/
theorem pfStartApp_one_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f 1 = m} = {2, 3} :=
  set_eq_two
    (fun f hf ↦ by rw [pfStartApp_one hf]; split_ifs <;> simp)
    ⟨toggle1 0 0, toggle1_mem 0 0, by rw [pfStartApp_one (toggle1_mem 0 0)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfStartApp_one (fun _ ↦ Or.inl rfl)]; simp⟩

/-- Exact value set of `A_f(1)` over all folding sequences `f` is `{2, 3}`. -/
theorem pfApp_one_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfApp f 1 = m} = {2, 3} :=
  set_eq_two
    (fun f hf ↦ by rw [pfApp_one hf]; split_ifs <;> simp)
    ⟨toggle1 0 0, toggle1_mem 0 0, by rw [pfApp_one (toggle1_mem 0 0)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfApp_one (fun _ ↦ Or.inl rfl)]; simp⟩

/-- Exact value set of `S_f(2)` over all folding sequences `f` is `{4, 5, 6}`. -/
theorem pfStartApp_two_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f 2 = m} = {4, 5, 6} :=
  set_eq_three
    (fun f hf ↦ by rw [pfStartApp_two hf]; split_ifs <;> simp)
    ⟨toggle1 2 2, toggle1_mem 2 2, by rw [pfStartApp_two (toggle1_mem 2 2)]; simp [toggle1]⟩
    ⟨toggle1 0 0, toggle1_mem 0 0, by rw [pfStartApp_two (toggle1_mem 0 0)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfStartApp_two (fun _ ↦ Or.inl rfl)]; simp⟩

/-- Exact value set of `A_f(2)` over all folding sequences `f` is `{5, 6, 7}`. -/
theorem pfApp_two_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfApp f 2 = m} = {5, 6, 7} :=
  set_eq_three
    (fun f hf ↦ by rw [pfApp_two hf]; split_ifs <;> simp)
    ⟨toggle1 2 2, toggle1_mem 2 2, by rw [pfApp_two (toggle1_mem 2 2)]; simp [toggle1]⟩
    ⟨toggle1 0 0, toggle1_mem 0 0, by rw [pfApp_two (toggle1_mem 0 0)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfApp_two (fun _ ↦ Or.inl rfl)]; simp⟩

/-- Exact value set of `S_f(3)` over all folding sequences `f` is `{14, 16, 22, 24}`. -/
theorem pfStartApp_three_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f 3 = m} =
      {14, 16, 22, 24} :=
  set_eq_four
    (fun f hf ↦ by rw [pfStartApp_three hf]; split_ifs <;> simp)
    ⟨toggle1 4 4, toggle1_mem 4 4, by rw [pfStartApp_three (toggle1_mem 4 4)]; simp [toggle1]⟩
    ⟨toggle1 1 4, toggle1_mem 1 4, by rw [pfStartApp_three (toggle1_mem 1 4)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfStartApp_three (fun _ ↦ Or.inl rfl)]; simp⟩
    ⟨toggle1 1 1, toggle1_mem 1 1, by rw [pfStartApp_three (toggle1_mem 1 1)]; simp [toggle1]⟩

/-- Exact value set of `A_f(3)` over all folding sequences `f` is `{16, 18, 24, 26}`. -/
theorem pfApp_three_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfApp f 3 = m} =
      {16, 18, 24, 26} :=
  set_eq_four
    (fun f hf ↦ by rw [pfApp_three hf]; split_ifs <;> simp)
    ⟨toggle1 4 4, toggle1_mem 4 4, by rw [pfApp_three (toggle1_mem 4 4)]; simp [toggle1]⟩
    ⟨toggle1 1 4, toggle1_mem 1 4, by rw [pfApp_three (toggle1_mem 1 4)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfApp_three (fun _ ↦ Or.inl rfl)]; simp⟩
    ⟨toggle1 1 1, toggle1_mem 1 1, by rw [pfApp_three (toggle1_mem 1 1)]; simp [toggle1]⟩

/-- Exact value set of `S_f(4)` over all folding sequences `f` is `{14, 16, 22, 24}`. -/
theorem pfStartApp_four_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f 4 = m} =
      {14, 16, 22, 24} :=
  set_eq_four
    (fun f hf ↦ by rw [pfStartApp_four hf]; split_ifs <;> simp)
    ⟨toggle1 4 4, toggle1_mem 4 4, by rw [pfStartApp_four (toggle1_mem 4 4)]; simp [toggle1]⟩
    ⟨toggle1 1 4, toggle1_mem 1 4, by rw [pfStartApp_four (toggle1_mem 1 4)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfStartApp_four (fun _ ↦ Or.inl rfl)]; simp⟩
    ⟨toggle1 1 1, toggle1_mem 1 1, by rw [pfStartApp_four (toggle1_mem 1 1)]; simp [toggle1]⟩

/-- Exact value set of `A_f(4)` over all folding sequences `f` is `{17, 19, 25, 27}`. -/
theorem pfApp_four_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfApp f 4 = m} =
      {17, 19, 25, 27} :=
  set_eq_four
    (fun f hf ↦ by rw [pfApp_four hf]; split_ifs <;> simp)
    ⟨toggle1 4 4, toggle1_mem 4 4, by rw [pfApp_four (toggle1_mem 4 4)]; simp [toggle1]⟩
    ⟨toggle1 1 4, toggle1_mem 1 4, by rw [pfApp_four (toggle1_mem 1 4)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfApp_four (fun _ ↦ Or.inl rfl)]; simp⟩
    ⟨toggle1 1 1, toggle1_mem 1 1, by rw [pfApp_four (toggle1_mem 1 1)]; simp [toggle1]⟩

/-- Exact value set of `S_f(5)` over all folding sequences `f` is `{28, 32, 44, 48}`. -/
theorem pfStartApp_five_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f 5 = m} =
      {28, 32, 44, 48} :=
  set_eq_four
    (fun f hf ↦ by rw [pfStartApp_five hf]; split_ifs <;> simp)
    ⟨toggle1 2 5, toggle1_mem 2 5, by rw [pfStartApp_five (toggle1_mem 2 5)]; simp [toggle1]⟩
    ⟨toggle1 5 5, toggle1_mem 5 5, by rw [pfStartApp_five (toggle1_mem 5 5)]; simp [toggle1]⟩
    ⟨toggle1 2 2, toggle1_mem 2 2, by rw [pfStartApp_five (toggle1_mem 2 2)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfStartApp_five (fun _ ↦ Or.inl rfl)]; simp⟩

/-- Exact value set of `A_f(5)` over all folding sequences `f` is `{32, 36, 48, 52}`. -/
theorem pfApp_five_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfApp f 5 = m} =
      {32, 36, 48, 52} :=
  set_eq_four
    (fun f hf ↦ by rw [pfApp_five hf]; split_ifs <;> simp)
    ⟨toggle1 2 5, toggle1_mem 2 5, by rw [pfApp_five (toggle1_mem 2 5)]; simp [toggle1]⟩
    ⟨toggle1 5 5, toggle1_mem 5 5, by rw [pfApp_five (toggle1_mem 5 5)]; simp [toggle1]⟩
    ⟨toggle1 2 2, toggle1_mem 2 2, by rw [pfApp_five (toggle1_mem 2 2)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfApp_five (fun _ ↦ Or.inl rfl)]; simp⟩

/-- Exact value set of `S_f(6)` over all folding sequences `f` is `{31, 32, 47, 48}`. -/
theorem pfStartApp_six_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f 6 = m} =
      {31, 32, 47, 48} :=
  set_eq_four
    (fun f hf ↦ by rw [pfStartApp_six hf]; split_ifs <;> simp)
    ⟨toggle1 2 5, toggle1_mem 2 5, by rw [pfStartApp_six (toggle1_mem 2 5)]; simp [toggle1]⟩
    ⟨toggle1 5 5, toggle1_mem 5 5, by rw [pfStartApp_six (toggle1_mem 5 5)]; simp [toggle1]⟩
    ⟨toggle1 2 2, toggle1_mem 2 2, by rw [pfStartApp_six (toggle1_mem 2 2)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfStartApp_six (fun _ ↦ Or.inl rfl)]; simp⟩

/-- Exact value set of `A_f(6)` over all folding sequences `f` is `{36, 37, 52, 53}`. -/
theorem pfApp_six_set :
    {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfApp f 6 = m} =
      {36, 37, 52, 53} :=
  set_eq_four
    (fun f hf ↦ by rw [pfApp_six hf]; split_ifs <;> simp)
    ⟨toggle1 2 5, toggle1_mem 2 5, by rw [pfApp_six (toggle1_mem 2 5)]; simp [toggle1]⟩
    ⟨toggle1 5 5, toggle1_mem 5 5, by rw [pfApp_six (toggle1_mem 5 5)]; simp [toggle1]⟩
    ⟨toggle1 2 2, toggle1_mem 2 2, by rw [pfApp_six (toggle1_mem 2 2)]; simp [toggle1]⟩
    ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by rw [pfApp_six (fun _ ↦ Or.inl rfl)]; simp⟩

end SmallValueSets

/-! ### 2. Complete Schaeffer Maximum (`n ≥ 3`), Sharpness, and Section 4 Erratum Witness -/

section BoundsAndSharpness

/-- Maximum start-appearance for all `n ≥ 3`: `max_f S_f(n) = 6 * pfPhi n`. -/
theorem isGreatest_pfStartApp_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f n = m}
      (6 * pfPhi n) := by
  have hle : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n := by omega
  rcases hle with rfl | rfl | rfl | rfl | hn7
  · refine ⟨⟨toggle1 1 1, toggle1_mem 1 1, ?_⟩, ?_⟩
    · rw [pfStartApp_three (toggle1_mem 1 1), pfPhi_three]
      simp [toggle1]
    · rintro _ ⟨f, hf, rfl⟩
      exact pfStartApp_le_six_mul_pfPhi hf (by decide)
  · refine ⟨⟨toggle1 1 1, toggle1_mem 1 1, ?_⟩, ?_⟩
    · rw [pfStartApp_four (toggle1_mem 1 1), pfPhi_four]
      simp [toggle1]
    · rintro _ ⟨f, hf, rfl⟩
      exact pfStartApp_le_six_mul_pfPhi hf (by decide)
  · refine ⟨⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩, ?_⟩
    · rw [pfStartApp_five (fun _ ↦ Or.inl rfl), pfPhi_five]
      simp
    · rintro _ ⟨f, hf, rfl⟩
      exact pfStartApp_le_six_mul_pfPhi hf (by decide)
  · refine ⟨⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩, ?_⟩
    · rw [pfStartApp_six (fun _ ↦ Or.inl rfl), pfPhi_six]
      simp
    · rintro _ ⟨f, hf, rfl⟩
      exact pfStartApp_le_six_mul_pfPhi hf (by decide)
  · exact isGreatest_pfStartApp_of_seven_le hn7

/-- Sharpness of the `n ≥ 3` threshold for the `6 * pfPhi n` maximum: for `n = 1` and `n = 2`,
`S_f(n) < 6 * pfPhi n` for every folding sequence `f`. -/
theorem pfStartApp_lt_six_mul_pfPhi_of_one_or_two {n : ℕ} (hn : n = 1 ∨ n = 2)
    {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) : pfStartApp f n < 6 * pfPhi n := by
  rcases hn with rfl | rfl
  · rw [pfStartApp_one hf, pfPhi_one]
    split_ifs <;> omega
  · rw [pfStartApp_two hf, pfPhi_two]
    split_ifs <;> omega

/-- Sharpness of the `n ≥ 7` threshold for the `4 * pfPhi n` minimum: for every `1 ≤ n ≤ 6`,
there exists a folding sequence `f` with `S_f(n) < 4 * pfPhi n`. -/
theorem exists_pfStartApp_lt_four_mul_pfPhi_of_le_six {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) :
    ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f n < 4 * pfPhi n := by
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨toggle1 0 0, toggle1_mem 0 0, ?_⟩
    rw [pfStartApp_one (toggle1_mem 0 0), pfPhi_one]
    simp [toggle1]
  · refine ⟨toggle1 1 1, toggle1_mem 1 1, ?_⟩
    rw [pfStartApp_two (toggle1_mem 1 1), pfPhi_two]
    simp [toggle1]
  · refine ⟨toggle1 4 4, toggle1_mem 4 4, ?_⟩
    rw [pfStartApp_three (toggle1_mem 4 4), pfPhi_three]
    simp [toggle1]
  · refine ⟨toggle1 4 4, toggle1_mem 4 4, ?_⟩
    rw [pfStartApp_four (toggle1_mem 4 4), pfPhi_four]
    simp [toggle1]
  · refine ⟨toggle1 2 5, toggle1_mem 2 5, ?_⟩
    rw [pfStartApp_five (toggle1_mem 2 5), pfPhi_five]
    simp [toggle1]
  · refine ⟨toggle1 2 5, toggle1_mem 2 5, ?_⟩
    rw [pfStartApp_six (toggle1_mem 2 5), pfPhi_six]
    simp [toggle1]

/-- Explicit counterexample disproving `S_f(7) = 48` for all `f`: taking `f 5 = -1` and `f s = 1`
for `s ≠ 5` yields `S_f(7) = 32 ≠ 48`. -/
theorem pfStartApp_seven_counterexample :
    ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f 7 = 32 ∧ pfStartApp f 7 ≠ 48 := by
  refine ⟨toggle1 5 5, toggle1_mem 5 5, ?_⟩
  rw [pfStartApp_seven (toggle1_mem 5 5)]
  simp [toggle1]

/-- Uniform small-length bound: `S_f(n) ≤ 48` for all `n ≤ 7` and every folding sequence `f`. -/
theorem pfStartApp_le_forty_eight_of_le_seven {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    {n : ℕ} (hn : n ≤ 7) : pfStartApp f n ≤ 48 :=
  (pfStartApp_mono hf hn).trans (pfStartApp_seven_le_forty_eight hf)

end BoundsAndSharpness

end Papers.arxiv_2210_14719
